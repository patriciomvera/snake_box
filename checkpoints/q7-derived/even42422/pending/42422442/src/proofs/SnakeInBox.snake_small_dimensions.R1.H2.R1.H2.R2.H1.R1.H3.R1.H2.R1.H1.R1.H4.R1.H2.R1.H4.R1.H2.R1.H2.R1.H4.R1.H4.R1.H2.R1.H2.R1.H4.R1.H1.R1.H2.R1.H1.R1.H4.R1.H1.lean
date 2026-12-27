import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s41359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358887647) (lf 1130534362850115672) (lf 57349)) (node (lf 1908921) (lf 131948912074768) (lf 9076770976141740277840) (lf 1908921)) (node (lf 47833655336967) (lf 86867055984656) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986815079) (lf 8265042163909842763828) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205138888510980100) (lf 3490065) (lf 8707836055084459556872) (lf 9740205138888510980100)) (node (lf 1581229) (lf 878307490923020316) (lf 1581229) (lf 1581229)) (node (lf 15973728398) (lf 136350985551916) (lf 15973728398) (lf 15973728398)) (node (lf 16980484325) (lf 8855446079352376918102) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013723795) (lf 3227973) (lf 972858889278636052) (lf 12013723795)) (node (lf 135801968418967) (lf 107214061338670) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287332425) (lf 138554572243056) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528305913909) (lf 140754333843470) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14966579351) (lf 3539313) (lf 7969876236634862157862) (lf 14966579351)) (node (lf 8389107757) (lf 131948912214083) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 9372080983420424912926) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440295481) (lf 1130533259983028262) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1597575) (lf 141304358904033) (lf 1108015258960576620) (lf 1597575)) (node (lf 24741897609229) (lf 11544059948) (lf 1153051262549065832) (lf 24741897609229)) (node (lf 57729259986953) (lf 109956800512016) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 8855337975369133785142) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559947) (lf 3440927) (lf 6789149493632830849036) (lf 15944059559947)) (node (lf 31339638579237) (lf 783713201077731358) (lf 31339638579237) (lf 31339638579237)) (node (lf 16175079633) (lf 109963242962996) (lf 16175079633) (lf 16175079633)) (node (lf 16175194287) (lf 698136016694919176) (lf 16175194287) (lf 16175194287))) (node (node (lf 98966046916740) (lf 3293521) (lf 7969876227838769135638) (lf 98966046916740)) (node (lf 11511308769138242404404) (lf 1008905279020490804) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1007709) (lf 7896026204447548293148) (lf 1007709) (lf 1007709)) (node (lf 1135043461982863588) (lf 1130537656821645332) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 303139) (lf 3391869) (lf 7969930289725995352120) (lf 303139)) (node (lf 8523358271) (lf 1117010368419266646) (lf 8523358271) (lf 8523358271)) (node (lf 9445746397716005191888) (lf 900814489111822380) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 136905775456473) (lf 1130537659237564472) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 4630683653) (lf 9482770506746634698944) (lf 675614715594063880) (lf 4630683653)) (node (lf 15906218125) (lf 13423108168) (lf 15906218125) (lf 15906218125)) (node (lf 128107668906181) (lf 100066027552796) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 1008911876090396736) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 774704907278172292) (lf 3375405) (lf 1153002877996924942) (lf 774704907278172292)) (node (lf 134702859493557) (lf 1135014319085289502) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400632900) (lf 139650191573046) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171728) (lf 1130531058946473992) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118209782210711) (lf 3440987) (lf 1153049058022850582) (lf 118209782210711)) (node (lf 499755) (lf 1135014320695902262) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 8264925058224903012382) (lf 1810525) (lf 1810525)) (node (lf 69826975162423) (lf 1130538756467507222) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 15369412773) (lf 123156241842243) (lf 972885277557702724) (lf 15369412773)) (node (lf 9371810785588483047582) (lf 1117024659922944112) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892547) (lf 8264952088618760306734) (lf 1892547) (lf 1892547)) (node (lf 9445854497302006923448) (lf 1130531062973005892) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 882780298453483528) (lf 4764803079)) (node (lf 11745419407) (lf 16643981379) (lf 11745419407) (lf 11745419407)) (node (lf 15906611397) (lf 10603888670) (lf 15906611397) (lf 15906611397)) (node (lf 68727060930605) (lf 9298167929425630068808) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222791) (lf 3277113) (lf 1071934784022298638) (lf 11745222791)) (node (lf 65424767508503) (lf 963864884029186092) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 14362001492) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248952553) (lf 1130531059214909452) (lf 17248952553) (lf 17248952553))) (node (node (lf 10478020865789331144716) (lf 3342691) (lf 140748494782500) (lf 10478020865789331144716)) (node (lf 2056383) (lf 1135014321366990912) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 1008893184392724510) (lf 6510338079) (lf 6510338079)) (node (lf 135805995245751) (lf 1062939682415673380) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15503646887) (lf 98966985670672) (lf 1044949469739221062) (lf 15503646887)) (node (lf 581699) (lf 11677319184) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 9298122879135705120814) (lf 7852564549) (lf 7852564549)) (node (lf 141304224653501) (lf 138005084799046) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 548871) (lf 9445881521099734106334) (lf 140754334449752) (lf 548871)) (node (lf 3154485291) (lf 138549404860432) (lf 9076861048134287851600) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 819750793317302288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 9371846808334429126708) (lf 7449927751) (lf 7449927751))) (node (node (lf 1188989885118226436) (lf 3277077) (lf 1153040260990173192) (lf 1188989885118226436)) (node (lf 131954281660588) (lf 963877533110681628) (lf 131954281660588) (lf 131954281660588)) (node (lf 62127843385361) (lf 100067235512366) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 9150666042126304673878) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 3211591) (lf 9076861015148939018260) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1080959579020197934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900403601495457864) (lf 139654889193596) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 112434676557187077582389332) (lf 747682760227078164) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 8191210140077751713934) (lf 3162487) (lf 1153035864956862502) (lf 8191210140077751713934)) (node (lf 12953559197) (lf 138549404860500) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401323098192) (lf 9371729710346070769708) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528305946681) (lf 140748629696550) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1335443) (lf 141304224751841) (lf 140754334629998) (lf 1335443)) (node (lf 11068532865973856059428) (lf 11678277678) (lf 9076897092324469669996) (lf 11068532865973856059428)) (node (lf 57730333745221) (lf 131948912214032) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 1008906378532257846) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740957921293) (lf 3178789) (lf 1044912086343794700) (lf 24740957921293)) (node (lf 64325255864357) (lf 864777994370547742) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438002440724053245970) (lf 131953475846196) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114718439) (lf 1130504670667014152) (lf 17114718439) (lf 17114718439))) (node (node (lf 30238650327059) (lf 3424597) (lf 1044917583901933590) (lf 30238650327059)) (node (lf 106115288719541) (lf 1135014320561684532) (lf 106115288719541) (lf 106115288719541)) (node (lf 778267) (lf 1134992876326518812) (lf 778267) (lf 778267)) (node (lf 1135041812513980596) (lf 738675561106538518) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1351843) (lf 3506557) (lf 8781623057767711047736) (lf 1351843)) (node (lf 4228243487) (lf 1144031961552699459) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 1080958476085788716) (lf 827427) (lf 827427)) (node (lf 141303956283609) (lf 140749837656120) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 7674584199774221926408) (lf 11074084997)) (node (lf 1433647) (lf 688195) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 117658213859356) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063176) (lf 1144019866924777536) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 25840603766799) (lf 3359023) (lf 1153003977508569102) (lf 25840603766799)) (node (lf 134702322458773) (lf 783720904101576748) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 123158187999296) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 1130537656016338952) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 963870386419851410) (lf 3375457) (lf 1153055655092715542) (lf 963870386419851410)) (node (lf 516123) (lf 105558753960000) (lf 516123) (lf 516123)) (node (lf 8389369941) (lf 8264952079822667284510) (lf 8389369941) (lf 8389369941)) (node (lf 113038991888536552793096246) (lf 140754333909014) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 125906229436549) (lf 1597456) (lf 8560226106682844512324) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 1135039055815114819) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 9371765740242601426990) (lf 1925283) (lf 1925283)) (node (lf 1040507) (lf 1130538759554515012) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764917767) (lf 3260681) (lf 9002893888271801679880) (lf 4764917767)) (node (lf 16040452239) (lf 16913031292) (lf 16040452239) (lf 16040452239)) (node (lf 120960239304844) (lf 136350046027806) (lf 120960239304844) (lf 120960239304844)) (node (lf 139104396091627) (lf 9372081006510169096264) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361898509) (lf 3506491) (lf 1153040261392826382) (lf 44531361898509)) (node (lf 65425170161703) (lf 1080958479508570156) (lf 65425170161703) (lf 65425170161703)) (node (lf 999917878962176150) (lf 16912449620) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986913395) (lf 1130538755796418572) (lf 7986913395) (lf 7986913395))) (node (node (lf 12684861589) (lf 3260777) (lf 8781587017975575740452) (lf 12684861589)) (node (lf 1400987) (lf 963880284506996808) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 8855401012569777553438) (lf 15101321431) (lf 15101321431)) (node (lf 135805189939383) (lf 1130538757407031332) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8486322024707295297670) (lf 109955994902544) (lf 1044953867785797702) (lf 8486322024707295297670)) (node (lf 1728707) (lf 13422362640) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 9298167915131978907694) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513900345000124) (lf 17180876870) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 1130537662458789992) (lf 1106053)) (node (lf 11745468587) (lf 139646432993296) (lf 9076843038133824847960) (lf 11745468587)) (node (lf 48933166964805) (lf 864790088797028368) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 8855446060660679245876) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3375389) (lf 1153055654153191432) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 1116978477548462108) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712329) (lf 117659421818926) (lf 1712329) (lf 1712329)) (node (lf 69826438324271) (lf 9298240000213807661152) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801187861) (lf 3375433) (lf 7969732112650693017622) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 1144009973803499566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930377) (lf 8264925057125391384604) (lf 136904298930377) (lf 136904298930377)) (node (lf 112434676557187076642734132) (lf 1130511268542185492) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 15101075613) (lf 3309943) (lf 1153055656166457382) (lf 15101075613)) (node (lf 16980091061) (lf 139651063988308) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474265) (lf 9297969755648862617644) (lf 141302345474265) (lf 141302345474265)) (node (lf 13872496543862660726840) (lf 1130517868027969592) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 872488965) (lf 141304224555201) (lf 140754334695542) (lf 872488965)) (node (lf 11611234469) (lf 12080144436) (lf 11611234469) (lf 11611234469)) (node (lf 48933703852041) (lf 1117024657037197328) (lf 48933703852041) (lf 48933703852041)) (node (lf 136905372803303) (lf 8855446061760190873654) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652997285959254020) (lf 3309861) (lf 8560262104693537964044) (lf 9887652997285959254020)) (node (lf 93091568025198314593337364) (lf 107212987596830) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089988771729391762) (lf 105565330604086) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9372026984762366017710) (lf 137997836664840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10256632915856606773254) (lf 3359063) (lf 1107967979624644630) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 107214598209590) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056413) (lf 9371954881531346681884) (lf 2056413) (lf 2056413)) (node (lf 66528440377431) (lf 1130504671606538262) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1351717) (lf 3408255) (lf 9003074058645175894072) (lf 1351717)) (node (lf 12953575583) (lf 1080987068958376032) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 9371909854331165917228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956185305) (lf 138001863196740) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 13221601413) (lf 3260675) (lf 747672309632122888) (lf 13221601413)) (node (lf 61026049777679) (lf 14362894422) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 138548935098396) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960235) (lf 9298276011418640646208) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961376916589078724614) (lf 3277107) (lf 747675608167006222) (lf 9961376916589078724614)) (node (lf 9002839869819446395028) (lf 819749701120606252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65427317907527) (lf 139650862661696) (lf 65427317907527) (lf 65427317907527)) (node (lf 141303419363537) (lf 140746616168456) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 237595) (lf 3490145) (lf 7674674287159932289060) (lf 237595)) (node (lf 1564861) (lf 1008911876090257472) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 864777995511398430) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672231) (lf 1130504672546062372) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10847144912193109418018) (lf 86865915133968) (lf 8560262135479863541828) (lf 10847144912193109418018)) (node (lf 1581247) (lf 1135043458626453624) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 8265042160611307880494) (lf 1876069) (lf 1876069)) (node (lf 2056427) (lf 138002668585030) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208302727) (lf 3195149) (lf 972852292208869384) (lf 11208302727)) (node (lf 131404458745999) (lf 734173611149213724) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472298741900) (lf 98967589650476) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 139104127639725) (lf 1080987063388209236) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023080250851340) (lf 3408193) (lf 1153052356020912142) (lf 1225023080250851340)) (node (lf 93696104730988573316399126) (lf 1144008871808360492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951382) (lf 136353804124246) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880275) (lf 1130494775464869902) (lf 16577880275) (lf 16577880275))) (node (node (lf 14832607389) (lf 3211631) (lf 9076770951952484466724) (lf 14832607389)) (node (lf 4362575925) (lf 1135017070347386952) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 8855446048566051340318) (lf 1827031) (lf 1827031)) (node (lf 9150697582724241866934) (lf 1130504672680280102) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1368201) (lf 10939432976) (lf 1108013059601662022) (lf 1368201)) (node (lf 11953940559313576148996) (lf 16107044880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 8264961099116549947444) (lf 15906676933) (lf 15906676933)) (node (lf 14093884496544902529118) (lf 1130531063778312272) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1597573) (lf 141304359002305) (lf 1099008061853302892) (lf 1597573)) (node (lf 15772016811) (lf 13087506460) (lf 1153052360986968152) (lf 15772016811)) (node (lf 57729796874311) (lf 1144013269854748688) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 9150666023434607001652) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 3490077) (lf 7969669056758351577100) (lf 11476770955)) (node (lf 12282388627) (lf 1144003926019784732) (lf 12282388627) (lf 12282388627)) (node (lf 16174948553) (lf 138550143057966) (lf 16174948553) (lf 16174948553)) (node (lf 16175194347) (lf 9372081019704308629600) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626117) (lf 3293515) (lf 1153012774138593302) (lf 99516339626117)) (node (lf 66524279136309) (lf 900818892459933748) (lf 66524279136309) (lf 66524279136309)) (node (lf 136354006221000) (lf 7896017197248293535772) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104933028069) (lf 1130531059751780372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 123158188507292) (lf 3539321) (lf 936849882932101176) (lf 123158188507292)) (node (lf 1564735) (lf 1080981569252753494) (lf 1564735) (lf 1564735)) (node (lf 141302345441489) (lf 9297978762848117375020) (lf 141302345441489) (lf 141302345441489)) (node (lf 136905775554745) (lf 1062950677531951160) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1409392645) (lf 141303419248833) (lf 7674512142180183867400) (lf 1409392645)) (node (lf 130303739125901) (lf 13087719478) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135164195684672269221896) (lf 86871887822876) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145189) (lf 9150666024534118629430) (lf 16175145189) (lf 16175145189))) (node (node (lf 95118293049477) (lf 3227943) (lf 9003056020057410568204) (lf 95118293049477)) (node (lf 99517816152213) (lf 1008913529518686238) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 123157516910646) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 972862740790706184) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 3539287) (lf 1153035863883120662) (lf 118208171532435)) (node (lf 16711622837) (lf 1080963977066709046) (lf 16711622837) (lf 16711622837)) (node (lf 1826971) (lf 6715398556030482104350) (lf 1826971) (lf 1826971)) (node (lf 66528440148023) (lf 1130531059885998102) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10773348927598900822020) (lf 3539327) (lf 1153052358839484472) (lf 10773348927598900822020)) (node (lf 17114325175) (lf 1135030264486920288) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 9371954890327439704108) (lf 1876163) (lf 1876163)) (node (lf 9445854497302812360920) (lf 972885282054144068) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1105927) (lf 3449251) (lf 828737102924939272) (lf 1105927)) (node (lf 11142328850567594852366) (lf 16107462768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832771269) (lf 98966650126366) (lf 14832771269) (lf 14832771269)) (node (lf 1941613) (lf 1135017065582329928) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 3359031) (lf 936826793187917838) (lf 10671480971)) (node (lf 31339772796967) (lf 900827139401121836) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 131954818023496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177961) (lf 1130494775330652172) (lf 16175177961) (lf 16175177961))) (node (node (lf 1269907) (lf 3195235) (lf 936838887815823396) (lf 1269907)) (node (lf 2056381) (lf 1116998271643877440) (lf 2056381) (lf 2056381)) (node (lf 16980353181) (lf 7896107270340352737310) (lf 16980353181) (lf 16980353181)) (node (lf 136905775440055) (lf 936838892849070116) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12282355879) (lf 107213926793232) (lf 1153049061109858372) (lf 12282355879)) (node (lf 17248559289) (lf 1144052856904466556) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 1008901980485746734) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675216444) (lf 138004279394374) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 747680011046158471) (lf 3244303) (lf 7969930263337716285448) (lf 747680011046158471)) (node (lf 16174669997) (lf 783715955829489692) (lf 16174669997) (lf 16174669997)) (node (lf 15973728464) (lf 11543412780) (lf 15973728464) (lf 15973728464)) (node (lf 132507057823917) (lf 1135039055815114836) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3422724115) (lf 3522881) (lf 882786895523250196) (lf 3422724115)) (node (lf 135802102669479) (lf 864786796906020910) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 136354475212896) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007157) (lf 1130517865209397262) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 3375473) (lf 8707691956389057855526) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 123156241842260) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 9150666011339979096094) (lf 1826975) (lf 1826975)) (node (lf 66528440393833) (lf 1130517866820010022) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1351817) (lf 117660831105040) (lf 140753863868486) (lf 1351817)) (node (lf 125907571875973) (lf 783712100156669968) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 9150449850652492824628) (lf 15369543845) (lf 15369543845)) (node (lf 115457101795695841518534718) (lf 140751448268880) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 155653) (lf 141304358887615) (lf 1130537661385048152) (lf 155653)) (node (lf 1908873) (lf 131954482479120) (lf 1153040265822011472) (lf 1908873)) (node (lf 12027736550504451858498) (lf 1134993975837704208) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274567) (lf 8855337974269622157364) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205138888510980100) (lf 3522833) (lf 8781623031379431981064) (lf 9740205138888510980100)) (node (lf 1974445) (lf 900827138327379996) (lf 1974445) (lf 1974445)) (node (lf 1712209) (lf 138550008840236) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 9150593984532266614870) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 3293509) (lf 140747421040660) (lf 14161207443)) (node (lf 105015642742935) (lf 963865983540813870) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 139654083887216) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329300565) (lf 698140415546802196) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12819095695) (lf 3178869) (lf 936839987327451174) (lf 12819095695)) (node (lf 8389107741) (lf 131954482479188) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348696) (lf 7379481350381815316524) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440164409) (lf 1130534359494672422) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1204363) (lf 141304358904001) (lf 1130538762238869612) (lf 1204363)) (node (lf 59926403964965) (lf 11543273516) (lf 1153055660595642472) (lf 59926403964965)) (node (lf 48933703852101) (lf 963880277192015888) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642313) (lf 9150485880549023481910) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 24740152582155) (lf 3473695) (lf 1153012773467504652) (lf 24740152582155)) (node (lf 29140480991253) (lf 878297595452440606) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353737) (lf 12080283700) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 1130485978969063432) (lf 17114718443) (lf 17114718443))) (node (node (lf 810733704834072708) (lf 3342675) (lf 1153029266813255702) (lf 810733704834072708)) (node (lf 1405189058262908980) (lf 1008913530995081268) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 761883) (lf 9298059818845317169180) (lf 761883) (lf 761883)) (node (lf 9298276040563618513076) (lf 1130538756333289492) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 319523) (lf 3416479) (lf 8560226100085774745656) (lf 319523)) (node (lf 4228309039) (lf 1135024764781297750) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 8855337969871575646252) (lf 843877) (lf 843877)) (node (lf 136905775456441) (lf 1107986673805738040) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630814725) (lf 9482770504547611443392) (lf 1153003977105915912) (lf 4630814725)) (node (lf 130304812884133) (lf 13422362691) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502109321) (lf 105563585773596) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712081641) (lf 1080969471202066496) (lf 16712081641) (lf 16712081641))) (node (node (lf 1171471) (lf 3391789) (lf 675618014128947214) (lf 1171471)) (node (lf 101716973625493) (lf 1144003926154002462) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 109964048269376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662138960) (lf 1062934733338279944) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118209782145159) (lf 3490139) (lf 9076861016248450646038) (lf 118209782145159)) (node (lf 499739) (lf 1144014371850010678) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 9150368773764572102686) (lf 6510321749) (lf 6510321749)) (node (lf 69826975031351) (lf 140747554906134) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15369281669) (lf 286736) (lf 1044942872669372484) (lf 15369281669)) (node (lf 1581121) (lf 1117024657037197379) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 7379517380278345973806) (lf 1892515) (lf 1892515)) (node (lf 9445854496202495295672) (lf 1062957274601717828) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 7674728314962298044424) (lf 2617368583)) (node (lf 16040452263) (lf 16644595832) (lf 16040452263) (lf 16040452263)) (node (lf 14832672909) (lf 117658348077086) (lf 14832672909) (lf 14832672909)) (node (lf 68726792429613) (lf 9298239987019668127816) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11745353871) (lf 3359035) (lf 1107963581578133518) (lf 11745353871)) (node (lf 30239992635415) (lf 1008900885470511148) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 15033172052) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175145169) (lf 1062934733606715404) (lf 16175145169) (lf 16175145169))) (node (node (lf 10478164998020038606868) (lf 3178857) (lf 7969930278730879074340) (lf 10478164998020038606868)) (node (lf 1466539) (lf 1144019869408149568) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 1134993975838146590) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323415) (lf 1130533259848810532) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15503515783) (lf 100066497314832) (lf 1071971067906097222) (lf 15503515783)) (node (lf 614467) (lf 12080021520) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 9371909855430677545006) (lf 7852564517) (lf 7852564517)) (node (lf 139104664527037) (lf 138005219033158) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 155659) (lf 9445881521099734106302) (lf 1062977065811017832) (lf 155659)) (node (lf 3020251147) (lf 138546787147792) (lf 1153051260938453072) (lf 3020251147)) (node (lf 12027736550504384708614) (lf 95663149137936) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 1008905279020630068) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004103) (lf 3162391) (lf 1153049057083326472) (lf 13490004103)) (node (lf 1466419) (lf 1008895937198424092) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 105564793733166) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574827) (lf 9298239994716249522262) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 29139004465171) (lf 3260743) (lf 1153055654958497812) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 1080959575597277230) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 7895918118056491204636) (lf 123709622509769) (lf 123709622509769)) (node (lf 112434676557187077582389300) (lf 1130494775867523092) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12953313437) (lf 3211639) (lf 1153040263003439142) (lf 12953313437)) (node (lf 16980123837) (lf 138551552344148) (lf 16980123837) (lf 16980123837)) (node (lf 15101321433) (lf 7379508371979579588652) (lf 15101321433) (lf 15101321433)) (node (lf 66527500640313) (lf 140754334040102) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597587) (lf 141304224751809) (lf 1130538762775740532) (lf 1597587)) (node (lf 11068532857727317475340) (lf 11677491246) (lf 1153056760375722092) (lf 11068532857727317475340)) (node (lf 48933166948361) (lf 136347495596048) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757368004680) (lf 8265105215404137693238) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 80999653353768227677749252) (lf 3195173) (lf 1107962482066505740) (lf 80999653353768227677749252)) (node (lf 64325255864341) (lf 900827138461597726) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 136351522422836) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 882790748243132424) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47830836371475) (lf 3473749) (lf 1062931982679851030) (lf 47830836371475)) (node (lf 12416639157) (lf 1144013272338382900) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608356753915930) (lf 9150548916650155622428) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135043461982748852) (lf 1130493676490096662) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1368227) (lf 3539325) (lf 9002983986652628320312) (lf 1368227)) (node (lf 8523341871) (lf 1144031966183538774) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 1135001672419541036) (lf 942183) (lf 942183)) (node (lf 141303956283577) (lf 140754334187576) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 7969732104954111623176) (lf 13221568645)) (node (lf 25841409253391) (lf 1597524) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 123155772080156) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 8265105220901695832128) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 3408175) (lf 738668408912248846) (lf 25840603750411)) (node (lf 6936804533563976614036) (lf 783720897659125804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 131954281152576) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194349) (lf 1130538755527983112) (lf 16175194349) (lf 16175194349))) (node (node (lf 963870385950048390) (lf 3408225) (lf 1153056754604359702) (lf 963870385950048390)) (node (lf 1007679) (lf 963875884313002048) (lf 1007679) (lf 1007679)) (node (lf 6241820701) (lf 8264961087021922041886) (lf 6241820701) (lf 6241820701)) (node (lf 140204444672243) (lf 747687708499165220) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8412526040113556504708) (lf 89620666875920) (lf 9002947964452679057476) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 1135039060579942512) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 7379562416274619760686) (lf 1990851) (lf 1990851)) (node (lf 2072827) (lf 140750642962500) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4765048839) (lf 3293449) (lf 9076680864566774104072) (lf 4765048839)) (node (lf 96218744414351) (lf 17046986878) (lf 96218744414351) (lf 96218744414351)) (node (lf 129756332327052) (lf 138549069316126) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175177963) (lf 1008923970718318676) (lf 16175177963) (lf 16175177963))) (node (node (lf 44531361898505) (lf 3522875) (lf 1153049057485979662) (lf 44531361898505)) (node (lf 65424633159703) (lf 1135001675037114412) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 17046683732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 140747891376140) (lf 16577896691) (lf 16577896691))) (node (node (lf 14832345237) (lf 3309929) (lf 9002947946860493013028) (lf 14832345237)) (node (lf 2056363) (lf 1080973874818842696) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 9150548917749667250206) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968363734) (lf 140748495478820) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1368229) (lf 109962102112272) (lf 1098997064119550022) (lf 1368229)) (node (lf 1613893) (lf 688144) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 9371954891426951331886) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513899808129212) (lf 17181925446) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1138821) (lf 141304359002361) (lf 1130538761970434152) (lf 1138821)) (node (lf 11611234443) (lf 139651063988240) (lf 1153049062452035672) (lf 11611234443)) (node (lf 57729259987013) (lf 900818886352863248) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 9150593965840568942644) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3391773) (lf 1153056753664835592) (lf 1006739467)) (node (lf 12282405043) (lf 1116999920441557020) (lf 12282405043) (lf 12282405043)) (node (lf 1843409) (lf 123156980039726) (lf 1843409) (lf 1843409)) (node (lf 69826438291503) (lf 9372026976508780085344) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182836931262867980292) (lf 3457353) (lf 9076536757075279380502) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 1144021519413788718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 9297942725255005323292) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104933028083) (lf 137998641971220) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12886196380) (lf 3342711) (lf 7674728341350577111096) (lf 12886196380)) (node (lf 12684992669) (lf 1008923975214694486) (lf 12684992669) (lf 12684992669)) (node (lf 15101305049) (lf 819749695819005996) (lf 15101305049) (lf 15101305049)) (node (lf 141303956300021) (lf 972878680487821339) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 1409359877) (lf 141303956250849) (lf 1152998479547695112) (lf 1409359877)) (node (lf 11611234445) (lf 13087703092) (lf 11611234445) (lf 11611234445)) (node (lf 57729796874249) (lf 1135039055815114768) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 9150593966940080570422) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293049483) (lf 3326245) (lf 9002983962463372509196) (lf 95118293049483)) (node (lf 93091568025198314593222676) (lf 963857187447791646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158341) (lf 109963377180726) (lf 64327135158341) (lf 64327135158341)) (node (lf 1974385) (lf 936833943771676680) (lf 1974385) (lf 1974385))) (node (node (lf 10256777031044682629126) (lf 3408215) (lf 140747555258390) (lf 10256777031044682629126)) (node (lf 16711622839) (lf 963870386754863158) (lf 16711622839) (lf 16711622839)) (node (lf 1810587) (lf 7379472335485979164702) (lf 1810587) (lf 1810587)) (node (lf 66528440377399) (lf 1130511268676403222) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 10773132750418740527108) (lf 3441023) (lf 9076861034940148318264) (lf 10773132750418740527108)) (node (lf 17114341567) (lf 1117015863829921888) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 8855446056262632734764) (lf 1892581) (lf 1892581)) (node (lf 141303956185273) (lf 936856485035114564) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 7969741112153366380552) (lf 11074183301)) (node (lf 11142112669538808283150) (lf 15033720928) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044953874296242312) (lf 139648446742556) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726059) (lf 9372081002112122585152) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448974183116652550) (lf 3326259) (lf 828740401459822606) (lf 9961448974183116652550)) (node (lf 9002857884217955877012) (lf 864785697394393132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 13422461000) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248952559) (lf 140754333794312) (lf 17248952559) (lf 17248952559))) (node (node (lf 253979) (lf 3514795) (lf 1153022670682914852) (lf 253979)) (node (lf 1548467) (lf 1008913531800387648) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 8855301933377975222302) (lf 15101304989) (lf 15101304989)) (node (lf 140204444672215) (lf 1130511269615927332) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10847144907794593103878) (lf 107212987154448) (lf 9002983993249698086980) (lf 10847144907794593103878)) (node (lf 1581245) (lf 1144050655733727352) (lf 1581245) (lf 1581245)) (node (lf 7315726437) (lf 8855337970971087274030) (lf 7315726437) (lf 7315726437)) (node (lf 2072701) (lf 118757658394694) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 3244301) (lf 1044909887320539144) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 878288799225069596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845521) (lf 100067101294636) (lf 16040845521) (lf 16040845521)) (node (lf 15906726061) (lf 1117015860944044116) (lf 15906726061) (lf 15906726061))) (node (node (lf 1225023080250851336) (lf 3440961) (lf 1153055654555844622) (lf 1225023080250851336)) (node (lf 135802102669491) (lf 1144021519279570988) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 138552827412566) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 1130504671069667342) (lf 16577880243) (lf 16577880243))) (node (node (lf 8117414155484147122316) (lf 3285391) (lf 1153040262869221412) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 1144024269602144328) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 9150593953745941037086) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957162926262) (lf 1130511269750145062) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1908903) (lf 5637693456) (lf 140753058463814) (lf 1908903)) (node (lf 97926681115941660810297348) (lf 16643981328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 9150404814656219037748) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544902529086) (lf 1062963871671484496) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1138823) (lf 141304358969585) (lf 1130537662727225452) (lf 1138823)) (node (lf 15771984011) (lf 10940039198) (lf 1153055659521900632) (lf 15771984011)) (node (lf 44535120453641) (lf 900819985864507408) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 9298276004821570879540) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3522845) (lf 9076473701182937939980) (lf 11476787339)) (node (lf 16308953267) (lf 1144021518205829148) (lf 16308953267) (lf 16308953267)) (node (lf 16175079633) (lf 139649654702126) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 138004682096667) (lf 16175194343) (lf 16175194343))) (node (node (lf 810733704834072708) (lf 3178833) (lf 828744799506333718) (lf 810733704834072708)) (node (lf 66524816023607) (lf 98966985932852) (lf 66524816023607) (lf 66524816023607)) (node (lf 1117015867454570696) (lf 8855247889082935050268) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104933028021) (lf 1062934734143586324) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15033958558) (lf 3187075) (lf 972878680487936056) (lf 15033958558)) (node (lf 4362592311) (lf 1080981565829988419) (lf 4362592311) (lf 4362592311)) (node (lf 15101272273) (lf 864785692092792876) (lf 15101272273) (lf 15101272273)) (node (lf 141303956300009) (lf 1130533261190987832) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 2483134469) (lf 9482770506747171700960) (lf 7969660047360073564168) (lf 2483134469)) (node (lf 11611185293) (lf 12886237248) (lf 11611185293) (lf 11611185293)) (node (lf 119311039013061) (lf 94568469331996) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835899593) (lf 9298276005921082507318) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10537246853) (lf 3260711) (lf 9076861010750892507148) (lf 10537246853)) (node (lf 134702322573477) (lf 1080950779504255006) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610133) (lf 131953610063926) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695761) (lf 972852294557827080) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145171) (lf 3277145) (lf 8560262110191096102934) (lf 118209782145171)) (node (lf 16711688377) (lf 1080963973643788342) (lf 16711688377) (lf 16711688377)) (node (lf 2056403) (lf 7379481342685233922078) (lf 2056403) (lf 2056403)) (node (lf 69826975260759) (lf 1062934734277804054) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12148121765) (lf 1335363) (lf 1153055657374416952) (lf 12148121765)) (node (lf 12819226783) (lf 1144037461594194016) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 9372062976718496792620) (lf 1876131) (lf 1876131)) (node (lf 9445854497302812360888) (lf 972885279906660420) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 7969822176946659196936) (lf 1006706695)) (node (lf 11745452199) (lf 16107044931) (lf 11745452199) (lf 11745452199)) (node (lf 15906513093) (lf 100066161770526) (lf 15906513093) (lf 15906513093)) (node (lf 68727060930667) (lf 9150548940839411433544) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 3424567) (lf 972855590743752718) (lf 11745222795)) (node (lf 34638441930791) (lf 94568939421740) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415315) (lf 136352864600136) (lf 135804250415315) (lf 135804250415315)) (node (lf 17248952557) (lf 1130504670935449612) (lf 17248952557) (lf 17248952557))) (node (node (lf 1269899) (lf 3228003) (lf 972867685371658276) (lf 1269899)) (node (lf 1564851) (lf 1116999922857476160) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 8265042151815214858270) (lf 1826911) (lf 1826911)) (node (lf 136905775308983) (lf 1130517866685792292) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11745419399) (lf 95668450738192) (lf 9076861041537218084932) (lf 11745419399)) (node (lf 2105537) (lf 10469212176) (lf 2105537) (lf 2105537)) (node (lf 7852630117) (lf 1135002771931168814) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050138345532) (lf 129752774836294) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1122313) (lf 3375377) (lf 8560226073697495678984) (lf 1122313)) (node (lf 1581231) (lf 878297595318222876) (lf 1581231) (lf 1581231)) (node (lf 14899871886) (lf 117659287601196) (lf 14899871886) (lf 14899871886)) (node (lf 16980517101) (lf 1144046255204073556) (lf 16980517101) (lf 16980517101))) (node (node (lf 10134659219) (lf 3547567) (lf 7674728321559367811092) (lf 10134659219)) (node (lf 135802102669463) (lf 878307492130979886) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 138553498501216) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329415221) (lf 1130531059349127182) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960982613777399822) (lf 3408241) (lf 8781478932684030279718) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 123151745450051) (lf 4094074909) (lf 4094074909)) (node (lf 17114587295) (lf 9298239963929923944478) (lf 17114587295) (lf 17114587295)) (node (lf 66528440393817) (lf 1130522264866586662) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1908901) (lf 123156241842192) (lf 140753998102598) (lf 1908901)) (node (lf 15369543813) (lf 900805692213133328) (lf 15369543813) (lf 15369543813)) (node (lf 9003074085041038983332) (lf 9298023803242437673012) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304358953199) (lf 140754334384208) (lf 141304358953199) (lf 141304358953199)))))) (node (node (node (node (node (lf 90119) (lf 140204310388959) (lf 1130538760896692312) (lf 90119)) (node (lf 1044936279761125512) (lf 136350381572112) (lf 9003056057440805912656) (lf 1044936279761125512)) (node (lf 12027664485213765386246) (lf 94563637493776) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274535) (lf 9150485879449511854132) (lf 7047274535) (lf 7047274535))) (node (node (lf 1188989884648439812) (lf 3178773) (lf 9002983960264349253640) (lf 1188989884648439812)) (node (lf 16174817453) (lf 85767544659996) (lf 16174817453) (lf 16174817453)) (node (lf 62128917192777) (lf 139649520484396) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484269) (lf 9298167937122211463254) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161436819) (lf 3342661) (lf 1153035863748902932) (lf 14161436819)) (node (lf 135802505322663) (lf 1008901984982138926) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865737) (lf 138555109113976) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727329300533) (lf 1130485979774369812) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14966579343) (lf 3195253) (lf 972868784883286054) (lf 14966579343)) (node (lf 12953559221) (lf 136350381572180) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 8264925065921484406828) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528306077785) (lf 1130537658029604902) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1335435) (lf 141304358772929) (lf 140754334613612) (lf 1335435)) (node (lf 59926403915789) (lf 13087637548) (lf 1153056760107286632) (lf 59926403915789)) (node (lf 57729796874309) (lf 1080973869248479248) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 9298059833138968330294) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 24740957888523) (lf 3490079) (lf 1153022669072302092) (lf 24740957888523)) (node (lf 64324987412517) (lf 819744752982736926) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 117659824472116) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 1130493675550572552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 98966516703364) (lf 3375445) (lf 936831191234428950) (lf 98966516703364)) (node (lf 1405189058732695606) (lf 1080971125033140276) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 778323) (lf 963856087936303132) (lf 778323) (lf 778323)) (node (lf 1135043461982863540) (lf 140747891441684) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 352291) (lf 3441021) (lf 9002947957855609290808) (lf 352291)) (node (lf 4228309023) (lf 1135024762163740739) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 9371846803936382615596) (lf 942181) (lf 942181)) (node (lf 136905775325369) (lf 1130538758749208632) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 9463472261) (lf 9482761497348356702400) (lf 7231862342004387381256) (lf 9463472261)) (node (lf 130304812884109) (lf 13423370312) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668971721) (lf 109961632350236) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145161) (lf 1116998268757901376) (lf 16175145161) (lf 16175145161))) (node (node (lf 17043571204107) (lf 3457325) (lf 7969669057857863204878) (lf 17043571204107)) (node (lf 134702591025301) (lf 1144001175226966046) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 12885590080) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792527921232) (lf 1130533257969762312) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 819742003734659206) (lf 3539291) (lf 1153051257046138902) (lf 819742003734659206)) (node (lf 1007677) (lf 900827140743299136) (lf 1007677) (lf 1007677)) (node (lf 8389402717) (lf 9297942726354516951070) (lf 8389402717) (lf 8389402717)) (node (lf 113039213253971786519593046) (lf 140747891458070) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 99517413499013) (lf 1335312) (lf 140750642266180) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 1117024662070427760) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 7896026214343152943150) (lf 1990891) (lf 1990891)) (node (lf 2056315) (lf 1130533261996294212) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764852231) (lf 3211529) (lf 7969876220142187741192) (lf 4764852231)) (node (lf 12819226767) (lf 16912769148) (lf 12819226767) (lf 12819226767)) (node (lf 15906414733) (lf 123155906297886) (lf 15906414733) (lf 15906414733)) (node (lf 13429788193594314408036) (lf 9372026963314640552008) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 783713206178758790) (lf 3391803) (lf 140747018387470) (lf 783713206178758790)) (node (lf 65424633258023) (lf 1008900880973979692) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068439) (lf 16107044948) (lf 135804653068439) (lf 135804653068439)) (node (lf 17248952529) (lf 1130533258238197772) (lf 17248952529) (lf 17248952529))) (node (node (lf 10478164998020038606860) (lf 3211625) (lf 8560226089090658467876) (lf 10478164998020038606860)) (node (lf 1466523) (lf 1144019866924638272) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 1144001175227105310) (lf 6376054815) (lf 6376054815)) (node (lf 140204310323383) (lf 1130534359360454692) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100617059360903) (lf 105564055535632) (lf 1107999865461932102) (lf 100617059360903)) (node (lf 680003) (lf 12214255632) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 8855446057362144362542) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345131228) (lf 17180442651) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 548883) (lf 9445881521099733975230) (lf 1130533264412213352) (lf 548883)) (node (lf 7181017131) (lf 138551552344080) (lf 1153055658985029712) (lf 7181017131)) (node (lf 1646665) (lf 1008901980485435408) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1116991671688134708) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004101) (lf 3277079) (lf 9076861008551869251592) (lf 13490004101)) (node (lf 3691421747) (lf 1080953531236483100) (lf 3691421747) (lf 3691421747)) (node (lf 1513271053890756680) (lf 109962840309806) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856929839) (lf 9372026971011221946454) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46731190509587) (lf 3293511) (lf 738672806958759958) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 1135002774548742190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930391) (lf 8264852999531353325596) (lf 136904298930391) (lf 136904298930391)) (node (lf 112434676557187077582258228) (lf 828747553519894548) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 15100797085) (lf 3252619) (lf 9076861025044543668262) (lf 15100797085)) (node (lf 12685058221) (lf 139648916504660) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 810742496564248620) (lf 15101321425) (lf 15101321425)) (node (lf 13872496543863466164312) (lf 1130511270958104632) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 7158066364012550996100) (lf 141304224686305) (lf 140753864188020) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 13087653934) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 138546787287056) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 8855401025763917086774) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9887580933094851559428) (lf 3227941) (lf 140746884169740) (lf 9887580933094851559428)) (node (lf 64324987297813) (lf 89620801552414) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 138550545711156) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 1130511267736879112) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836371463) (lf 3490133) (lf 1071939182068809750) (lf 47830836371463)) (node (lf 136901614297269) (lf 864791194952532022) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827037) (lf 9371909845535072895004) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 1130494776001740822) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 3359103) (lf 1153040264211398712) (lf 1400995)) (node (lf 8523341855) (lf 1080987066810892384) (lf 8523341855) (lf 8523341855)) (node (lf 843843) (lf 8855401020266358947884) (lf 843843) (lf 843843)) (node (lf 136905641238745) (lf 107756837699611) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 1153011673687425032) (lf 10000375941)) (node (lf 61026049810471) (lf 14362632278) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874766045380) (lf 131951865233436) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7315742795) (lf 8855446067257749012544) (lf 7315742795) (lf 7315742795))) (node (node (lf 25840603750407) (lf 3457327) (lf 7674584203072756809742) (lf 25840603750407)) (node (lf 9002857885867424759972) (lf 878297596391964716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 136352327729216) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419363561) (lf 140746615382024) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963870386419851398) (lf 3440993) (lf 6789149506826970382372) (lf 963870386419851398)) (node (lf 417835) (lf 963875879145463872) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 8855256897381701435422) (lf 8389369885) (lf 8389369885)) (node (lf 136905775538391) (lf 1130494776941264932) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1368103) (lf 107212852920336) (lf 9076734940747651481668) (lf 1368103)) (node (lf 175926223028280) (lf 1144046257687216240) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990819) (lf 900815588623450158) (lf 1990819) (lf 1990819)) (node (lf 2089211) (lf 140754334285892) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9597689991) (lf 3326217) (lf 1153029265873731592) (lf 9597689991)) (node (lf 131403384971407) (lf 17046683715) (lf 131403384971407) (lf 131403384971407)) (node (lf 129757137731724) (lf 139648580960286) (lf 129757137731724) (lf 129757137731724)) (node (lf 132507057873069) (lf 1080981565829988436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361882121) (lf 3350935) (lf 9076861011850404134926) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 1135014320024813612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108004270019068054) (lf 123159664394326) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443662547) (lf 140754333827084) (lf 16443662547) (lf 16443662547))) (node (node (lf 12684861581) (lf 3342697) (lf 9076734923155465437220) (lf 12684861581)) (node (lf 9224227824150015983770) (lf 1117002669690388552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 9298122870339612098590) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968363702) (lf 140754334023716) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15637733541) (lf 109955995164688) (lf 1108004263508508742) (lf 15637733541)) (node (lf 46734143692805) (lf 14362001424) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241445) (lf 9372080992216517935150) (lf 15638241445) (lf 15638241445)) (node (lf 9335178535360133824700) (lf 972891879123910736) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204357) (lf 141304359002353) (lf 140754334580840) (lf 1204357)) (node (lf 15772000427) (lf 10940022812) (lf 9076861052532334362712) (lf 15772000427)) (node (lf 40136939708425) (lf 1080962874132037648) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 9298167918430513791028) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 3440925) (lf 6789041407241773760524) (lf 2885804043)) (node (lf 12148170899) (lf 1134996726765027356) (lf 12148170899) (lf 12148170899)) (node (lf 1974481) (lf 131953073193006) (lf 1974481) (lf 1974481)) (node (lf 13503584177088541573222) (lf 9298276029010826690656) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10182981059645083369476) (lf 3162443) (lf 1153011674626949142) (lf 10182981059645083369476)) (node (lf 1515577) (lf 819754099167117364) (lf 1515577) (lf 1515577)) (node (lf 123159866687688) (lf 9371729701549977747484) (lf 123159866687688) (lf 123159866687688)) (node (lf 136905641320629) (lf 1130517865612050452) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15033680028) (lf 3424633) (lf 7969876246530466807864) (lf 15033680028)) (node (lf 16980091053) (lf 1008923970718318659) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 8264961094718503436332) (lf 15101305041) (lf 15101305041)) (node (lf 136905775554793) (lf 1130522266074546232) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2483101701) (lf 141303956250817) (lf 7231790284410349322248) (lf 2483101701)) (node (lf 15906218155) (lf 12215148598) (lf 15906218155) (lf 15906218155)) (node (lf 57730333745161) (lf 1144046255204073488) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016103) (lf 9298167919530025418806) (lf 16712016103) (lf 16712016103))) (node (node (lf 10537246859) (lf 3162407) (lf 9076770938758344933388) (lf 10537246859)) (node (lf 101716973740181) (lf 1008895937332641822) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133264076869) (lf 12214501430) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129856946281) (lf 1130517864806744072) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10256777044238822162438) (lf 3424599) (lf 7969930271034297679894) (lf 10256777044238822162438)) (node (lf 12953526453) (lf 1008906383028650038) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 8264916051025648255006) (lf 1827027) (lf 1827027)) (node (lf 69827109511255) (lf 137998776188950) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10773348927599370608674) (lf 3473791) (lf 1153051259327840312) (lf 10773348927599370608674)) (node (lf 12819292335) (lf 1117015865977405536) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 9150593961442522431532) (lf 1925349) (lf 1925349)) (node (lf 141303956054201) (lf 1130517868833275972) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 1153012773199069192) (lf 13221666949)) (node (lf 11142328850567594852390) (lf 15033172035) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044953874766045320) (lf 94568603549726) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040943787) (lf 963880277192114248) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879698046982) (lf 3391797) (lf 1153022669206519822) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 864785690951942188) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 117661166649416) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194321) (lf 698136016963354636) (lf 16175194321) (lf 16175194321))) (node (node (lf 1286299) (lf 3539297) (lf 7674728330355460833316) (lf 1286299)) (node (lf 1548459) (lf 1080969474624847936) (lf 1548459) (lf 1548459)) (node (lf 2072797) (lf 9298023791147809767454) (lf 2072797) (lf 2072797)) (node (lf 140204444672183) (lf 90170355925028) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10847144912192639614982) (lf 94568939094032) (lf 9076770969544670511172) (lf 10847144912192639614982)) (node (lf 1581241) (lf 1144050657881211000) (lf 1581241) (lf 1581241)) (node (lf 7852597349) (lf 9371846805035894243374) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675347548) (lf 138003205521478) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208351879) (lf 3162383) (lf 1098953083654291464) (lf 11208351879)) (node (lf 1433773) (lf 774708756574732316) (lf 1433773) (lf 1433773)) (node (lf 14966988943) (lf 105564659515436) (lf 14966988943) (lf 14966988943)) (node (lf 139104396091621) (lf 1135030259721961556) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1225023080250834952) (lf 3473729) (lf 7674584206371291693076) (lf 1225023080250834952)) (node (lf 135802505339063) (lf 819750800632234030) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 139652339056726) (lf 53332287348821) (lf 53332287348821)) (node (lf 16309182643) (lf 137998239318030) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302559) (lf 3309935) (lf 9076861023945032040484) (lf 1302559)) (node (lf 4362575901) (lf 117653516222531) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 9298167906335885885470) (lf 14967038111) (lf 14967038111)) (node (lf 9372058511608756486326) (lf 91269867552806) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12416508041) (lf 117658683621392) (lf 1108015258624950342) (lf 12416508041)) (node (lf 15369576645) (lf 16912449552) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 7379562419573154644020) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544902398014) (lf 1130534362313244752) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204359) (lf 141304358969569) (lf 1108015258624950299) (lf 1204359)) (node (lf 8633859947400709554314) (lf 10603749406) (lf 1153056759033544792) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 105558753935376) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 8265006136212335362102) (lf 16577781927) (lf 16577781927))) (node (node (lf 765696608578928779) (lf 3359007) (lf 1153003977374351372) (lf 765696608578928779)) (node (lf 8929043885775664726162) (lf 774708756708950046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 100067638165556) (lf 15101206729) (lf 15101206729)) (node (lf 17114734831) (lf 138005084799003) (lf 17114734831) (lf 17114734831))) (node (node (lf 85771907383428) (lf 3211601) (lf 1153022669743390742) (lf 85771907383428)) (node (lf 66524816023605) (lf 963869287243235380) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354476007624) (lf 9150395794262824747036) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905641205941) (lf 1130533258775068692) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15033958556) (lf 3219847) (lf 1098979471933358136) (lf 15033958556)) (node (lf 4362592303) (lf 1080981571400237142) (lf 4362592303) (lf 4362592303)) (node (lf 17248821465) (lf 8265006130714777223212) (lf 17248821465) (lf 17248821465)) (node (lf 141303956299993) (lf 1130534360702631992) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 4630618117) (lf 9482770506747171700928) (lf 1153002877594271752) (lf 4630618117)) (node (lf 15906218149) (lf 12885450816) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035269) (lf 95667980976156) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016101) (lf 8855337980866691924032) (lf 16712016101) (lf 16712016101))) (node (node (lf 11610988677) (lf 3309863) (lf 1153055654421626892) (lf 11610988677)) (node (lf 134702322573461) (lf 1116999920575774750) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327672045637) (lf 136351656640566) (lf 64327672045637) (lf 64327672045637)) (node (lf 13577312605488510992464) (lf 1130522262853320712) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100615985488007) (lf 3359067) (lf 1153040261929697302) (lf 100615985488007)) (node (lf 1116998273120780468) (lf 1116992774085738550) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1728667) (lf 783713202218582046) (lf 1728667) (lf 1728667)) (node (lf 69826975260727) (lf 1130533258909286422) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15369347237) (lf 13086916643) (lf 1153056756886061112) (lf 15369347237)) (node (lf 17114325167) (lf 1144037459110920259) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 9372080991117006307372) (lf 1925351) (lf 1925351)) (node (lf 9445854497302812229816) (lf 1130522266879852612) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 8560117987306438590472) (lf 1543577607)) (node (lf 11745452175) (lf 16107724912) (lf 11745452175) (lf 11745452175)) (node (lf 14027366541) (lf 105563719991326) (lf 14027366541) (lf 14027366541)) (node (lf 68726792478765) (lf 9298122893429356281928) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911367) (lf 3178809) (lf 1044913185855422478) (lf 96217938911367)) (node (lf 31339772698647) (lf 94563637682220) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 138551887888456) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175177937) (lf 137998105100300) (lf 16175177937) (lf 16175177937))) (node (node (lf 1286173) (lf 3260771) (lf 1044925280483328036) (lf 1286173)) (node (lf 1564843) (lf 1135012670153392192) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 8855337962174994251806) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421719) (lf 1130522264732368932) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15503581351) (lf 95662008287248) (lf 1153051260133146692) (lf 15503581351)) (node (lf 1597507) (lf 10603446288) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1144009971320127534) (lf 7315693637) (lf 7315693637)) (node (lf 114852565098911132447113276) (lf 138004547862598) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 40133315338247) (lf 3408145) (lf 1153035862943596552) (lf 40133315338247)) (node (lf 1974447) (lf 878300893853155356) (lf 1974447) (lf 1974447)) (node (lf 15973613710) (lf 123156845821996) (lf 15973613710) (lf 15973613710)) (node (lf 139104396091565) (lf 1144050653250650196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013707411) (lf 3178821) (lf 7969876226739257507860) (lf 12013707411)) (node (lf 100617327796375) (lf 900827139535339566) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 139653010145376) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867093) (lf 1062934733740933134) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546511) (lf 3457393) (lf 9002839861568947552294) (lf 10671546511)) (node (lf 8389107765) (lf 123158389325908) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 9298275992726942973982) (lf 1843297) (lf 1843297)) (node (lf 66528440393785) (lf 1130531060959739942) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12416491657) (lf 123158389325840) (lf 8560262142076933308496) (lf 12416491657)) (node (lf 1026930679425286276) (lf 1134992876326060048) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 900818887158333492) (lf 1892455) (lf 1892455)) (node (lf 141304358953183) (lf 1130531064315183192) (lf 141304358953183) (lf 141304358953183)))))) (node (node (node (node (node (lf 286727) (lf 140204310388927) (lf 140751985139800) (lf 286727)) (node (lf 1400875) (lf 136347495456784) (lf 1153049061915164752) (lf 1400875)) (node (lf 12027736542807803314182) (lf 1135001672419213328) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 9298059832039456702516) (lf 7986864231) (lf 7986864231))) (node (node (lf 1188989885118226438) (lf 3195157) (lf 9076770936559321677832) (lf 1188989885118226438)) (node (lf 1974465) (lf 107212853379100) (lf 1974465) (lf 1974465)) (node (lf 53331750363153) (lf 98967723868206) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167084) (lf 9371954913417183887446) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7748434236364146507923) (lf 3162439) (lf 1153040261795479572) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1008913530592428078) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769417) (lf 139654620758136) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329169461) (lf 1130493676355878932) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14966841503) (lf 3277173) (lf 140748629000230) (lf 14966841503)) (node (lf 12953559213) (lf 136352529055828) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 9297942734051098345516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528306077753) (lf 1130538757541249062) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1597579) (lf 141304224751857) (lf 1130537662861443182) (lf 1597579)) (node (lf 11068316684945203691532) (lf 11677319203) (lf 9076870070726705397868) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 1144024264971190288) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860044900) (lf 9371846809433940754486) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 24740152582149) (lf 3522847) (lf 972854491232124940) (lf 24740152582149)) (node (lf 31339638464533) (lf 864780749256523806) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 123157382692916) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 1130494775062216712) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 3391829) (lf 972859988790263830) (lf 1237015)) (node (lf 1405189058732695604) (lf 1116991674574110772) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1007711) (lf 1008892084881096732) (lf 1007711) (lf 1007711)) (node (lf 1117027414004498612) (lf 140754333892628) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 417827) (lf 3473789) (lf 1153035866164822072) (lf 417827)) (node (lf 8523341879) (lf 1135024766928781398) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 1008900880974118956) (lf 827459) (lf 827459)) (node (lf 141303956283625) (lf 140749836845083) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 738665110377365512) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 1335380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013001) (lf 10469670940) (lf 119311039013001) (lf 119311039013001)) (node (lf 16712016073) (lf 1135012667535818816) (lf 16712016073) (lf 16712016073))) (node (node (lf 25839664226311) (lf 3506477) (lf 9076473702282449567758) (lf 25839664226311)) (node (lf 103915996881045) (lf 1144021518340046878) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726246480931749908) (lf 117660629778496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 1130534357481406472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963857191810515078) (lf 3318163) (lf 1153052356557783062) (lf 963857191810515078)) (node (lf 516139) (lf 105564055699520) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 7379508364282998194206) (lf 6510321693) (lf 6510321693)) (node (lf 113039213253971786519593014) (lf 140747555692566) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 125906229502117) (lf 548880) (lf 7969930296323065118788) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 1135039058432458864) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 8264961095818015064110) (lf 1925315) (lf 1925315)) (node (lf 1024123) (lf 1130537660042870852) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617434119) (lf 3227913) (lf 8560172030501967134728) (lf 2617434119)) (node (lf 16040583343) (lf 16912449603) (lf 16040583343) (lf 16040583343)) (node (lf 129757137731780) (lf 131951999451166) (lf 129757137731780) (lf 129757137731780)) (node (lf 13429734148749317144620) (lf 9372062992111659581512) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9346855575561) (lf 3473723) (lf 9076770939857856561166) (lf 9346855575561)) (node (lf 65424633258007) (lf 1008913530458210348) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568621101266) (lf 16643981396) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445818464107210014928) (lf 1130537656284774412) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10537312397) (lf 3228009) (lf 8707800041680603316260) (lf 10537312397)) (node (lf 2056371) (lf 1144021520621748288) (lf 2056371) (lf 2056371)) (node (lf 8523603999) (lf 8265105202209998159902) (lf 8523603999) (lf 8523603999)) (node (lf 140204310192311) (lf 1130537657895387172) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127005875364007) (lf 105557613084688) (lf 140751447654470) (lf 127005875364007)) (node (lf 1614019) (lf 12885426192) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 9150593962542034059310) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345131196) (lf 17181139014) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099197104318) (lf 1130534363923857512) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 139648916504592) (lf 1153056758496673872) (lf 7181033515)) (node (lf 44535120453701) (lf 1135002771930857488) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 8265105214304626065460) (lf 7986798631) (lf 7986798631))) (node (node (lf 109960357789828) (lf 3293463) (lf 1153051256106614792) (lf 109960357789828)) (node (lf 7717953587) (lf 1080971123422527516) (lf 7717953587) (lf 7717953587)) (node (lf 1513262256791027728) (lf 11677630510) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 69826572574767) (lf 9150666047623862812768) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46731190509573) (lf 3342663) (lf 7674584207470803320854) (lf 46731190509573)) (node (lf 9076626847213796245654) (lf 1135014320159031342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 7895990175650529263644) (lf 136903762043081) (lf 136903762043081)) (node (lf 112434528969722038816768052) (lf 1130504671472320532) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15101075615) (lf 3277175) (lf 1153051258119880742) (lf 15101075615)) (node (lf 12685058205) (lf 139646433132611) (lf 12685058205) (lf 12685058205)) (node (lf 17248821471) (lf 8264952087519248678956) (lf 17248821471) (lf 17248821471)) (node (lf 13872496543863466033208) (lf 138001057890360) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1089541) (lf 141304224686273) (lf 140754334679156) (lf 1089541)) (node (lf 11068532865973856010252) (lf 12080930868) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333810761) (lf 139646433132560) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282196226605860028488) (lf 9371909859828724056118) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9887652990688889487364) (lf 3260709) (lf 1153035863212032012) (lf 9887652990688889487364)) (node (lf 93091568025198314593337380) (lf 86867056287774) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309182611) (lf 139650057355316) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 85221278531592) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 3539285) (lf 1098960780235685910) (lf 47832447049751)) (node (lf 12953526455) (lf 900819991971561526) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 8855446047466539712540) (lf 1810643) (lf 1810643)) (node (lf 69827109511283) (lf 828747553654112278) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1466531) (lf 3383707) (lf 1153049060304551992) (lf 1466531)) (node (lf 12953575607) (lf 1080987063388209219) (lf 12953575607) (lf 12953575607)) (node (lf 942147) (lf 9150548925446248644652) (lf 942147) (lf 942147)) (node (lf 136905641107641) (lf 107762541969476) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 7231871349203642138632) (lf 11074117765)) (node (lf 34637770711055) (lf 14362001475) (lf 34637770711055) (lf 34637770711055)) (node (lf 972891882211803272) (lf 136349911810076) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7449960523) (lf 9298239982621621616704) (lf 7449960523) (lf 7449960523))) (node (node (lf 81604190059559036492267526) (lf 3506479) (lf 1153011674090078222) (lf 81604190059559036492267526)) (node (lf 9002857885867424759956) (lf 810742501865848876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 138551351017536) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194345) (lf 140747891343368) (lf 16175194345) (lf 16175194345))) (node (node (lf 7896026205551422750854) (lf 3473761) (lf 7674593222366639472676) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 1008911880586788928) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843421) (lf 9150404802561591132190) (lf 1843421) (lf 1843421)) (node (lf 136905775538359) (lf 828752501791981604) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10846928735012479320070) (lf 89620801110032) (lf 1153035866970128452) (lf 10846928735012479320070)) (node (lf 175926223011896) (lf 1144046255204073539) (lf 175926223011896) (lf 175926223011896)) (node (lf 8929278100447367282850) (lf 7896107279136445759534) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056435) (lf 114359611818054) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134560903) (lf 3178765) (lf 936823494653034504) (lf 10134560903)) (node (lf 131403384938639) (lf 17047249022) (lf 131403384938639) (lf 131403384938639)) (node (lf 129757137633420) (lf 95669054717996) (lf 129757137633420) (lf 129757137633420)) (node (lf 16980484331) (lf 1117010363385823316) (lf 16980484331) (lf 16980484331))) (node (node (lf 1224988445433233416) (lf 3375425) (lf 1153051256509267982) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 1144008874291871788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568621101206) (lf 131955757547606) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16443662515) (lf 1130493675953225742) (lf 16443662515) (lf 16443662515))) (node (node (lf 14832345229) (lf 3244397) (lf 1153035864822644772) (lf 14832345229)) (node (lf 1548349) (lf 1117002671837872200) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 9371909846634584522782) (lf 15101321375) (lf 15101321375)) (node (lf 9372063017957968232630) (lf 828753601303609382) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1515687) (lf 109964249595920) (lf 140751984590918) (lf 1515687)) (node (lf 11953868501719538221060) (lf 15033171984) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443613413) (lf 7379517383576880857140) (lf 16443613413) (lf 16443613413)) (node (lf 2089087) (lf 1130522267685158992) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 141304359002337) (lf 1071986464089030764) (lf 1335429)) (node (lf 11745452171) (lf 10469531676) (lf 1153051261475323992) (lf 11745452171)) (node (lf 48933703852103) (lf 1116991671687872528) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 9371954894725486215220) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3473693) (lf 675616914617319436) (lf 9597722763)) (node (lf 16308936883) (lf 1135014318951071772) (lf 16308936883) (lf 16308936883)) (node (lf 15101206729) (lf 136351119769646) (lf 15101206729) (lf 15101206729)) (node (lf 13503521126143666995246) (lf 9372063005305799114848) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626131) (lf 3260747) (lf 747680006213517334) (lf 99516339626131)) (node (lf 35737953558581) (lf 864790095440904244) (lf 35737953558581) (lf 35737953558581)) (node (lf 136354476007638) (lf 7379508363183486566428) (lf 136354476007638) (lf 136354476007638)) (node (lf 139104664576181) (lf 1130522263658627092) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 123158188507292) (lf 3449251) (lf 1153029269094957112) (lf 123158188507292)) (node (lf 16980091037) (lf 1008923977362178134) (lf 16980091037) (lf 16980091037)) (node (lf 17248821469) (lf 9150404810258172526636) (lf 17248821469) (lf 17248821469)) (node (lf 136905775554777) (lf 1130531062167699512) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 4630585349) (lf 141303956119745) (lf 666607516339306504) (lf 4630585349)) (node (lf 130303739125925) (lf 12214362166) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485877828) (lf 1144052852273938448) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803301) (lf 9371954895824997842998) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11610988683) (lf 3211559) (lf 1153040261258608652) (lf 11610988683)) (node (lf 134702591025331) (lf 1008893184392585246) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 117659958689846) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946257) (lf 972852292208517128) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488019) (lf 3490135) (lf 9076734915458884042774) (lf 100615985488019)) (node (lf 136902151184565) (lf 1008913531129298998) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056415) (lf 9150359766565317345310) (lf 2056415) (lf 2056415)) (node (lf 69827109511223) (lf 1130522263792844822) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10773348923200854310916) (lf 3506559) (lf 9003083065844430651448) (lf 10773348923200854310916)) (node (lf 12819292319) (lf 1135030262339436640) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 9298167914032467279916) (lf 1990885) (lf 1990885)) (node (lf 136904835801273) (lf 972885277557686299) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 7231952413996934955016) (lf 13221798021)) (node (lf 11142328842320922066958) (lf 15033983072) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1486246156182241290) (lf 95668115193886) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1126030764565946538) (lf 1080973869248577608) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 96217938911371) (lf 3424565) (lf 882783596988366862) (lf 96217938911371)) (node (lf 1499191) (lf 878307491996762156) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 123158724870216) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419347177) (lf 1130484879725854732) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302683) (lf 3162467) (lf 7969876235535350530084) (lf 1302683)) (node (lf 1548443) (lf 1080969471201927232) (lf 1548443) (lf 1548443)) (node (lf 1810589) (lf 900806792530427934) (lf 1810589) (lf 1810589)) (node (lf 136905775440087) (lf 137999715713060) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88859811120685952352403462) (lf 94562496643088) (lf 1153040265016705092) (lf 88859811120685952352403462)) (node (lf 17248559289) (lf 1144052854756982908) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 963865983540953134) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347516) (lf 127553751547974) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208417415) (lf 3211535) (lf 140746615734280) (lf 11208417415)) (node (lf 12953444525) (lf 878296495806578716) (lf 12953444525) (lf 12953444525)) (node (lf 16040730767) (lf 109962706092076) (lf 16040730767) (lf 16040730767)) (node (lf 16175177957) (lf 1144037459110920276) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 3506497) (lf 1153022669609173012) (lf 1543675923)) (node (lf 101717107859607) (lf 819750794189783086) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 131956428636256) (lf 48934106603593) (lf 48934106603593)) (node (lf 9224480056519836713138) (lf 936833944174329870) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551816850382935736334) (lf 3342703) (lf 1153055656032239652) (lf 10551816850382935736334)) (node (lf 8389140541) (lf 117660831105108) (lf 8389140541) (lf 8389140541)) (node (lf 2089183) (lf 9371954882630858309662) (lf 2089183) (lf 2089183)) (node (lf 2039929) (lf 137999849930790) (lf 2039929) (lf 2039929))) (node (node (lf 1515685) (lf 117653516083216) (lf 140753326932038) (lf 1515685)) (node (lf 13490495621) (lf 17046683664) (lf 13490495621) (lf 13490495621)) (node (lf 16443547813) (lf 864790090139303988) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544365527102) (lf 1130537660848177232) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1335431) (lf 141304358969537) (lf 1108015261108060268) (lf 1335431)) (node (lf 1417261) (lf 13087522846) (lf 9076861061328427384936) (lf 1417261)) (node (lf 48933166964745) (lf 1135012667535654928) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365787996326) (lf 7896107283534492270646) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1155085) (lf 3408159) (lf 7674584201973245181964) (lf 1155085)) (node (lf 1482805) (lf 878296495940796446) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 105565196386356) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735727) (lf 698134917183275016) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 98966516703378) (lf 3244369) (lf 882787995034877974) (lf 98966516703378)) (node (lf 1405158271937331252) (lf 1008905283517022260) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778333) (lf 9297969746852769595420) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 1130534358286712852) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1335331) (lf 3375485) (lf 140749836959800) (lf 1335331)) (node (lf 4362592287) (lf 1117010366271782998) (lf 4362592287) (lf 4362592287)) (node (lf 17248821457) (lf 9298023798844391161900) (lf 17248821457) (lf 17248821457)) (node (lf 141303956299961) (lf 1098979474550980664) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 2483200005) (lf 9482770506747171569856) (lf 6124994647185017716744) (lf 2483200005)) (node (lf 12684992653) (lf 13087801408) (lf 12684992653) (lf 12684992653)) (node (lf 114912455598217) (lf 98966515908636) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 9371846814931498893376) (lf 15638241481) (lf 15638241481))) (node (node (lf 11611119757) (lf 3326247) (lf 666610814874189838) (lf 11611119757)) (node (lf 103916265447573) (lf 1134996726899245086) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 138550679928886) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171752) (lf 1044920334828765192) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118208171532423) (lf 3391835) (lf 9076843001849941131286) (lf 118208171532423)) (node (lf 516157) (lf 1135007172595253302) (lf 516157) (lf 516157)) (node (lf 1126021967398977690) (lf 7895990176750040891422) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 69826975162455) (lf 1130537656955863062) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12148056197) (lf 117660831105059) (lf 936856480001867844) (lf 12148056197)) (node (lf 17114325151) (lf 1144037463741677664) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 7379508373079091216430) (lf 1990887) (lf 1990887)) (node (lf 9187586568371679461560) (lf 1044942876092203076) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 1153022668803866632) (lf 2617319431)) (node (lf 16040452267) (lf 16644333688) (lf 16040452267) (lf 16040452267)) (node (lf 15906513037) (lf 109961766567966) (lf 15906513037) (lf 15906513037)) (node (lf 68727060930661) (lf 8855446071655795523656) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671480967) (lf 3211577) (lf 1062927584633339918) (lf 10671480967)) (node (lf 65424767508519) (lf 963864889196724268) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881943) (lf 139651399532616) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419314385) (lf 936833944040112140) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 33537050976269) (lf 3309923) (lf 1107975676206039076) (lf 33537050976269)) (node (lf 1564827) (lf 1135012667535679552) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 963857187447930910) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421687) (lf 1130531060825522212) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12282290311) (lf 107214061027344) (lf 972891874627551302) (lf 12282290311)) (node (lf 565315) (lf 11543085072) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 8265105211006091182126) (lf 7315693605) (lf 7315693605)) (node (lf 141304224719085) (lf 138004682096710) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1188959098322862084) (lf 3457297) (lf 8560262102494514708488) (lf 1188959098322862084)) (node (lf 16174817455) (lf 864780749122306076) (lf 16174817455) (lf 16174817455)) (node (lf 130856783577230) (lf 131952938975276) (lf 130856783577230) (lf 130856783577230)) (node (lf 16175177901) (lf 1144052852273938516) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161191059) (lf 3195205) (lf 936830091722801172) (lf 14161191059)) (node (lf 135801968418983) (lf 95668451049518) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882121) (lf 136355548954736) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727597867061) (lf 140747891392526) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12819095703) (lf 3482023) (lf 1153022670817132582) (lf 12819095703)) (node (lf 4094009373) (lf 131952334995540) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 9372062969021915398174) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440295513) (lf 1062940781927301158) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1515657) (lf 131952334995472) (lf 9002983999846767853648) (lf 1515657)) (node (lf 56630687899719) (lf 900806791724777488) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449944167) (lf 7896107282434980642868) (lf 7449944167) (lf 7449944167)) (node (lf 141304358953151) (lf 1062968269717995608) (lf 141304358953151) (lf 141304358953151)))))))
set_option maxRecDepth 524288 in
private def p41359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18402f911703e644a43c58787224e44bc899859b08760f6c3728845223e1f4c3ef912b0c961ad4332400785ee0174030805f222e07cc89485ff000d214e1dc880a800f0bdc02e806100be445c02d90c304c207cc89480ed224a240403e8007000207ac0f7910d22361764315896512d2213442988ab11c206dc192821f044a0f0c14486dd22550bde076807d00be018402d8059000e000486590d91f9e3f448c1817d04c206ac97680e503e6004c01191e121a2478c30d81e905ee0c1c18182fd03d646648f2836d22b218043c085d90c56259442688ab03720a7c15390ff02d2046a868c0590d1211e42b88146a197017c03090cb00b643440be90bf230d432e030805b00b206ac97790df21c2098c30d81f303d2437417b830721a6438c30087812195437e030805b25de437c17b830721a6438c978878103e64372978d2ef00c2016c86f830721c6181c0ec90caa1bf240403e84911965432e030805b03e64374480807d000e00040f581ef2196434c2ec862b12ca25a44268853115623840db8325043e08941e182890dba437a977c05902fa4bb4030826101ca056c85f92d106060bf49778feb06d94bbe1e9819b0326126c1c98288a5db026c13580e4a5d71d242d2862aa5d3066c2a98192a5cf14fc08184b0a5cb0a6c1b652e385260c2a96cc17d25b20392970c37707954b7e07d92dd80aa048246fd2c311bd4b6e155916aa5b3008c0a352d79336258a439c21f0511213e427887301614ade07d814aa17f0f6c2cf819a90231f344084f7592e62382480c2d701da01f402e805f00c2016c02c8007000224047ba91252186447c88b8261035607a42fe861d0c2e07ac0f791312252443488d85d90f0218ac4b2884d115606dc112845b22553dd616b80ed00be018402d80591eea43648c1826125a13dd616b805f00c2016c02c90bf21a23dd4968529187ce4b5a7bac05f00c242fc02d82d7013e0164868825d04ca05f47bb8f75256e4a441e9836ca1af0f9c0d48057005942fe48082d700fa018402d8059000e00040d590bf03d217f430e861725b2435c87190dd03d607bc86590d30bb21e043158965109a22ac0db822508b6437a96cc05925a14b5e24883fca17f098413190bf0b3609ec0cd92d58302120285fc05b00c2438416b805921b642fc962c571090142fe0a580fb217e07bc869807d00c2016c0f981eb21ba432c1538007000217fc3c585d925894b4e2b8847ea58b18ac0dc92bda5862592480c2d700fa017402f806100b24af448092c49207251c4814901a57a0b5c03e805f00c2016c02c92d121a206ac0f4861d0c36185c0f790e321c2437448090d2a5a305f40a2802301c94b1688b81ab03d2187430d861703de44c489691291202446a961c99d115524063c08900a57b017402f806100b64b0c076805f00c2016c96282d704f6027c02f806100b60164948826304c24af42cd819b259f15e424052919eea4a4486852bd80c2016c1318261257a4382966c29f06794af602f806100b6434403e90db03e607bc86e92bd21a54a460be84750336064c0a292b50aa6040c94852cb81fa0db2964c053258f0b2409048b392da06dc42ac855116502760ad809ca58b43641309182a587430c1309116927725cc49d52918a7e0d640b9489da5222272960c54f092611a295fc2bb0bee1bbc39452b1a5622272430c89d10c225242c252bd8f16240295dc7cd03d2186c30e8810a57306ac0f452b78202051295ac0fb02894ace62e818d18854ac64d78948a55f171439152ad831e064461c52aba5261612954c7cd0aee1abc40752a7892211a2952c54f093a11a2951c65904514a864c68872920317fc942488992e62222332c009000217741f889010cc925be4c6896ea53f1bac390529d8a9e11a294dc55107224a663e587eaa52f267447f490192de26344804931929226bc49852959126252a461c9a311854a4e920894aa52326bc4cf493792a624da947c85912694a36636928b99a2062c62952899206251c45852878aaa11ba46bc8d7132e2252405c7cd10154a1600480010bae0fc4315928391fe26744b2528187420eac6e5527f8dfe0df43ec527d8ca21a1a93dc97d0d8149e646b8997134949de30a8648a4eb1c8c939c5b30ed949c644c89a8a4df18643b6497d935a26bc4bc485b90b625f292bc37f24ad49b691b899ea4c70dec931526b8dfe3282934c31306c609ca933c1ad035e0db2932c7cb072a1a143f652498f8e4922931c7c70a9a1bfc3ec42ef87360bba930c85b10fe03c292fc8f11127268c4494881a49a0f1a42ec85d110123564d188d4a4bb0fa429f49eb93de27ac016525b817a071412352598cc208b292bc54d0cc21f6a92ac29324a5348e1bb83751a45494e108838d06d949460a8854d02c5493e3e3831d0dfe0f1c3eb924da48223c2925c38d0376091a177c28d05dd49262a687d8a48f17d41fe4957915223e64cd88b490bf217c47c48499092255c2d852458fee26d4466c97f119923264d788c8a4871b043ed897b2483268c4d0523f82a60e7c1e5817b247b23bc91dc9af113948e64db88a592a6229291bc9af135948d61e59233935a26bc4775231873a48be1ba8151079602a447b81651133217444c522d82a202a40b283cf81e2224c4d1887c879b0f3c19f83cc8b1305442a3837502c5161e2c4851f0b0d) (q (ReplayFast.packedGroup 6 0x1b48ac910f229e460c866936f081a10748b193a722d64f840ff93e3a306453c887915922a20b749c688bf11da264c8b7859d0a3a1e748b684d30dd21d229e3c0f702614dbe9e39163274e45ac9b7899b12c618ac9f0c78727bf07fc8a853c783460f842668409121a251c45e896b03a618ac31482510eee1acc9e353b1a7624f762109158a73b4e7445f53d985ba1e1c15593d591ba4e32923c0110042491a9e3d169278e45ba9d8d3b122b2180c02c93d189de02129e7c9071336218c04253b180664e649d890f4a7974f2c28b423f847e08cc1b653718c424dc422893cf0eee459c9e8915122aa412421693d500ee01cc8a790cd27b2458c9edd16f0b3a14729ecc7770efe1e148b6916b22de0bec375934f22d2094435a8c8d27af09f466c53d5a2b2180c9b8916727a245448aa9049085a00dc02c910f03de453c9c893c8a79f4dc48aa93cf20914f4e94b8908a7a345548248059279e1ddc3c5916322de16748249155085a00dc310915908a2180c04283df10da23b448784090992144a9e7d159085a00dc9c95371a2aa4dc4020803d21ea427c9d8c011003a4ec29b8d15522b201c48a7806f221e460c8b3805926e14f364a388bca79716748b7537188264dc49e4c41307be18ac31487770d661ad48b4916f278e22dc4ce88ff07e14f1e0d181d5273e074c16b916d049218643fd934f278b171435853c388ca455401b83f0a77f174c9df53c1a77a18ac9dfd1670bae11948aa53bd8ba618aa26fc4df09ba14fa9ddd3b50c554ee631593b7a67e4ed69848962a76700cc87a80fb273200bc9d8c16702394ebe3ef86870b8a1c829d6c3df0bc212dc1f944ef90da23b4487933e880b0f84485840489db13b429a84eea7571bac2fa85cea75312e41f953a78bea4c729d2c3e7248d4e8e02e8135000602129d0c03701094e7e175938ca73b23b44b68626a7370f540c95399806a00c484f413387c2102409982d512154e5e2668cd4a72b18342698408a7274dcc030939192d64e3e0428311928e21aa187c30f06b60c4297bc1a125ed4e360d19380a717068c16f81d5265e18b2067c0cf271322e443cc98d10f14e1e00a801102894e160088146a707068c0e9933501094e06302806703a94dfe37587990ee14df60d180f705ba07549bdc13526f322ec16ac97311190b4616a835305a14dde2b884e6a55315dc34e88089b230ef4954414d86ee0dc41b98d908293053400e814890a71d54429472b873e158497747258e5616dc3924471893a153c2385375934e23164bf88c49c8f1bfc3808e46a6e7180c315537192c6266c9b7c90726814db63c9916ea6d7082412c53698bf2072a9b3c6510d614d9604b80c0a6c71bac391520587ce17e40e58117016a00b28d1c3b5061146868d091a3240a47f29b0c0fb028d4d7e2d985b50d61468e8d091a2a40b1e24902524584b21f2492251ff91da25b285cc2bd023542ce2f8927ca16342e48598787216142e63c5878921714696483933ea307180c3029182836f068401d8225036d46868d291ff0f0e46828d2c78b0f0a46929aec0fb024122ce31581a1044a00ec459535b812e03929acc7cd0f9620fa9abd26706da1bcc14e47738dd61c9a3b7c76f0b7e1dca9aac61d03d14d4e4dc88eb869e23ec47548db9366265c46d53518e721cd4660534f8c321fec3b6534d8f9a499a9a5c76d0ed60c1c2744985933a26129a4c2b50235084610886b0a68f06b4109802ca6570184995534585be07529a1c01f0b9d4d06308933f87c2101a99ec26710061ac299dc3e100d610224c3c973130d4ce6149836ca66f06ac30d85cea66b23e443153338206137425848ab91564cc64ce8864a65f23e44b14921928e2482996d30912354cae1f084072653020c993c9071336218a4d6c9ad135e2492992c43308323ac2790cfa1054e3c82991c4c126432694494c9971251490e3e39242a63f1abc072847aa63b0f9c221804b07f94c6e378853ea6331104324531780aa0ff298ac34f11de26bc47149a1873a0f1a42bc9a110ae252c2c14995934a1e3c42cc85913294c4e1bb87d6a62315143ea530f87be0fc2986c3e108054c2e45493099336241a983c53308d14c160d081b68faf1f1c3eb530380de023a3eac7c70fa94c065f68be5025e2f7297fc7c706fa1f5a97cc7cf25f14bf61ef85d7084a0fc2108c21106d94bee11a836ca5f31bb429f52f7854e176401f81b8a5eb175c214862a91bb0c8c45a899b11b94bce07d811ca5e315ec1df880ea5df44ac2c152e18f9a15cc3b3880ca3c70ecc3e6874b103e20328ccc39d25c144c63e487350fe144be1bb85450aba44b62c2912b8796447e4a8895311ed1fae3e683b30ada20944068619071615443f5865121a143862b690e0a237150c280857ea1c31f3441290df8766203a450c4d9251e228286ec1510b0612ec0b150d98aaa1faa869c7d10aee1a8c407835d0cad43463e587e90fd61bac2f785ce823f047c00a8124909b003c426884aa197138c29f49018f9a1d2c40685350ded23862c287f70ccb48dc4a442f7877a204203ec5d9036d001e076805d00c2016c17b91252186001c23b912c800f0bdc02e806100b2017c88b805b218609840f99129035603b4892807d000e1ddc0f7911b0f161e043329127226644c42cd83db0dca210c30e81e90ece144a332c77700ba) (ReplayFast.packedGroup 6 0x3d643bb88ff09c245b4a1e916b22de0f5c0f7914f034607540e982d704920cf416082b70b3a066c0be817f219a0db4128909f046645a4369828891ff443c824915900c207a4050860307c24d542648409121a251c45e81ef229e068c00181d28267194ca0b40038492028430183e12092018420489071336218c484899d11fe021c0428003273204cc8c18175019250d29e1c26308f94d568ac904900c24d5488793c327ca453ca039469209201840a49427121a251c4b5946d213e4f9aa13d427209151b605093730bae51cc8aa54698142180c1f0888d85ae22349f7541b87220db2a03d46d22b14f968ac81ef03d14f2e130847ca7871ddc9e55355a6aa45b48ac81e9209201841f080a1272a24344a3896b287a45ac3d793caa77f098c17f53af8346506412893e4a6ab45640f487a527950c16182886c911b22fc182c8ed0609101e3fd876a83d3454482480610142180c1f08621040a07a42648409120e266c431888d080e443a446c0a10c060f8482480610812242c4b9888d120e266c431890d128e25ac484899d11fe06ac04293a3006e4e6416b82e122aa460c8b6935528e609f413a82630eee1e1c8b4940722d645bc35a85f5275e459a0f4d04900c207a4a3488ed10da101a84fd09f27324ece0738082880f01849d94305921e101a17fc07703560c1c9aa41e9814218841029151209201841f0910f28da021401b939922aa07a48b68781272a4ed4a3941e9a09206ac03083e10c3a0bfc182947312ca258c4ce899b11fe241c8c181e904c6506a8c1d04901424efc9e19182860b02843bb87870ee21bac8b542ff8c3a028430183e11eb63d640ec830505fe08fca38940d28e7028430193bd08ca459aa38c0a10eee1e1c8b5916f0dd617d43b58721103251be40a8288a7f317bc9fc546da0920184a35c86d11da51a648780a128cf180c99f52eb8c0a068c0ea88bf11da25b44c992eaa8c717543c29372a89300cc04240db81b600b29d9d3b301094db62668408932f4db48b5493589aa14ac49a8997128150f62ea877926e550de30193b6a81b258c4cd8907080d502e37594058bea5012a03c0a10c5a18a43c385d10ba64fee8b5943722dd47fe43691ff0c510bde35782f692e322fc2d888ed12c1256634b85b112e226744ac53ed80ce4df23a4c05f0c1e1df43a448e18abe23828b2c50119cd10161d7830c8143502c050801100424564202840d22ca10548aa85eb07f94fae1e1819292ef0aac3be937a81434564202916512ee0284a039164a6f70b7c46e808881434dec0504875933621d29bdc20122c94b6e03080f705d6134c9bd93ee814345642029165014225de8b1841f287902868b2943d22b24fec8a7861100d645441f08405081a459420a91550bd6028486689770c9218548b68089117e23b4487940d081525de308806b03461acc36786d922d2459c128864b03a61a5c45f88ed12ed221e2f593ea814345649fd914f0142443c8b28405082a45542f583e722a201ac20688870c2a45b404488bf11da243c0be83fd002a518a443d15927f6453c050910f22ca101420a91550bd61034324827d0d9e4b64425c57108f102868b28405082a45542f583e722a24fb4308806b03460f842069445116e22d44ce899b1096221c431807f07fa4fac02890f5213e4df407b84c909a6003c8b680a10c2a512496d8112a8cb05f40a353e180d64f82a31c61100d60f840a384c908155186025808ea8bf15dc92e48e3935e238c1a7545d8b6e1922a2dc63d0b9d516698e9154a8af097c1b65455871a0b4aa29c56b0b41514605f811ca89f1bac3b55447899a511aa26c2770325512e01993cea88f0f84a2354498bd21bac39387210ee20a4c1c882caa88f1844a1c944585ba4fbaa21c047011d502e824820322c91d2604486e90e92502c45f54418eb60c3aa17c06b285d4ec603593b1011150fe87a915122d60b441558ca0880b4594202943d84064122a1dc3e707f950e69e68408a7c34fbc04482d727c245b2a1bd3f922cd500e47f899d00d6500aa1ad35b219950ce022808e9117266c4454405880a45922d4c5a90b4650c616e81d4880b10148ac542fa6de4f34044542d89761c3a044c1a3011150ae325866685eb0bcc17a823e826b03dc09a542982ce064aa13c061268150961f082eb272a4fbc9e6d3cd1219508e02f8084a843118c29f541d8ae214fa9f0c4e1029510160f9914f00be08048a893e1283a458c0428003080a4ecc887440580be0b742668135111a25cc202541d83e650748a753b1a76222faa0fc05f279d507602f93ed279f4f3c9a0541ba2d25066304933ea82f097411a809b043950563a585cea82701849b7541185fe0c141b6540f853e0f0c18f540d89921462a05c8ed132550264ce89590b6126264cd8988a80f1ec48b75405858a1c9aa01c909268150060268167013208cc06053ff87b6066a9a2c1a300be02263079344810f021c0008088a7fb132416b814aa7f707cc8b253eb87ce4faa9fcc6eb0fbe1c829fbc893113d4fd610c836ca6634cc447f53f3806e4eb29f8c16702454fae02a93eaa7df068c30881d4a7db00bc01b915507ce17ac9f5c44107f94fa6019932aa7cf05f486653e5921a4f340e953e190da4ec6476890f26814dc60b3804d25e54dbe1f0860d099610228c1d37100b24ec4824806f00e2))) (q (ReplayFast.packedGroup 6 0x245422b48e59232115a1a7c8e9069d234e473834e91a323941a7429191a60a42428c8d10521003e428800e908f211c00752558b8a1a1a924c0652831469603593eea307107ca09516f83524da20dbc5df036d45b61f49332a2d71f34954516980d64d0286cc7cb21b1437e3e690dea2cf01d4976410782b2041a37bc7cf0ded08760d6821c90131f34404480d8f9a2032407c7cd101d05ce0aa8172839706a40e546578fa2195a3f4c7cb0fd11f9e3e587e68fcb1f2c3f2429d835e0a72258c3e9096106260ab81888fdb1f2c3f651638706492217bc57705ed04ce0d68132a2b30ee497051558f9a4bc28a8c55524c9453e1b1835d0615000e8ac800300d64552201c60307c24eec201510f90ea23f287ac06f28c14336214928283ab18140d1939103a9189635a8624826b019c0d1813526f24e02092c42902490916122836c9eb3059c8c1496d80460302483c175033522d630188b525ae4dca272c3b524a907a614f8120814305f407240038142241c00191630f164692001c9070eee000c20693da80071394001890722b24e348a781e927bd22fe47688be83d343343bb80a10c060f843c3878122d645b48b786eb27f2459c0f4910f056e22fc476890f12da102431484c90d6a101c8b441e9a19a000c050860300de03ec27088b5080e266c8b4896303d1241e8ac90f522c645544838f590142107430183e122a250bc8b6940d01421074301937328c64ef42e893fa920f000c0ff8906932f0eec0cd4907a2aa02848ac90f522c6107430183e122a2241c88784cd28720ada483d15122b243d48b180a1083a4554a17916d00061394301806f01f622d44cd896328c6265a45ac1a307c222d448381d527fa10228aad38d229d43d67ac800309ca456487a840d0142104c8aa938d265e4e9c9f1916aa65f011c98150f5a71a453c87a91a59eb2454287ad0cd00060284301862b12c6266c45a82b7221e01bc07d93e0a19b000c05085d10bae5162203c619080d427e997862889cb3d642724f5b8ca211e27acc1ff000522361e1832689cb456484f916322a243d40508603271a453c272910f099a4df2272d1630142180c87a841d22a21e2c9c6914f25064554a17916d1eb63d648d2899b12c618aca3193bd0ba245ac8b3888d09ca138c1fe488d8dd60f9c050860307c22234001806f0142180c0a4814b02fa00a486693af22d24d2630c86510b9d4696050860323494a0e02092f52506049284fd09f21ea454400180a122b2104c8aa93a722d6012c206938d229e4f64981910ea13f45440509159213e443c9a491550bae4e348a780a10c064e648b693a926e618a43bb86b322de16741ed819b108605f43fd90cd275e45a29d4d43701414e663c0808927234cbc315538d83e2000a9a4c003274e110ca1f5317a76e18a284fd0f522a24564001909f03e2453a975d3b50c51427e05086030006509415b93d922da22fc8b588ed274e1e5c4b691550bae01049e4916727f245ba445c88b12c541262bc84788007412405093dd0005249e4a584619346249a0f4c6b50c5104961ef85d72751000e0928003099207a48b19049014218848ac845507c2180c0308409121a241c4a3899b12d6218ca31944922d643d4230937325ea17448aa886b87ce4c5a230d44921ea02843bb877f22da502c9d09154824b04948a843fd88c214fa182c1ab040904960f49163209202843c58003099245641f0860300c210249c8890d120e45544a3899b12d6218c9de808522ce11949cc4003a13e0284435916d0c020494182800303d2458c824862122b21154030936f099624345b48e5b128e0ccc4b592b725ea18ac00891550ba20ff284fd04903d2458c87a886b22da4564030936f264e5122435c125000641247ad8f5905f621ac87a80fb256e052400d801100b201cc0bf9159219a51ac84f8167269208fc060486ba0924564030946b2891049618281e922c64124050910f00ba4efc8a7812522da133c17592ea824b02848878003277e453c1828605209207a48b1805d10d6512487a8085005e4e649e08963133622d49c682d71eb63d6409242bfa4be0f12092c3d502ce50040c9811d024a03f419c82bf0ede0efc1b653c1a7820282435c0a10c0a21b443588ed128e25b445e862b273e17548b693c322d54efe0f78002860b000c0f49163209202843bb877f0f0a45b48b5916f0dd64efc8a7860500be4f2c88782fb269e45a48ac93af07c2433403992b721ea0c14a2453cb81421dfc8b6878522d64efc8a7805f0eee4f0ca24808521ea00dca059154a78702849df914f0c0a21b4476890f22b24db61f0936ca77f187417c937ea72300dc9c892f4a5cf4be4973535582ce0f6c0ce51838182008c0914dcf81fe14fa001c1e922c641248a880a10c42456422a8003221e460c8b68dcf0409460e03080a10c061e2c9b784cb121a241c5b48947133625ac431862b25ea02142e89155005e0ff26e7c2ff277e4f2a001d04922b201840f480a10c4211548b19447099a453c0018dcf04c24f0a47fc38f03390fc61ef85d707e10fce1ef83f28583068c0ea42b783461814a1841e9a09202848ac83e10c0601849aa84c9081224344838947133625ac43181e926e6175c8aa9473273202120f4d04922b201840f480a10c060f849aa84c90812241c4cd8863121a251c4b588bd1eb6) (q (ReplayFast.packedGroup 6 0x21bc85d803128e651eaa3fc5e3037151f620a933ea8f74f448fa54798bca4c3aa3bc609006203b4995547585260c3246fc8df064551ce65b908d00be07cc8c6486f83e6463465b908d00be07ec8ba803523ea21bc9e75471a706218aa36c86f23e921ce43981b2a8d705f4a14546980a2518e2f5943aa66b182c02f80eb04a2020c99a81d2a8c3243499f486f996e423420d841527f9211e423886f015d516626494478b36146aa22c041054e06e2a1fc06705ba0b02a1ec043082606e495e9372a8730a4c1da830ca86b241442a81b8a86312e41f95427a70622a2a12c2a725ee237c193540788ba48229fed20927f711748ed538b80da50ca9a9d3530fe532dea03938b242a4ff465b9109040607fc0fc921f236645d430292f7257a4fea9c5d3fd196e44249c58443088e112c8ed91f52412487c020916912124a5c97e5419837245d29c5c1ff23664ff49c590ed00c632dc884820303f2487c8ba92f70bb200fc45488b111f2240ca12930f23b54ff6a0c91db04064ff490f5419a83207e48ba5419996e4424206941903fe46cc9d3922905564e2c8768063007e178c0dc88a911f25094101921ea84b518415b806f2285506690a8203243e10748fa4cb7996e47d2a0bc88723b532de02381f1231a32dca2181ff00de080c0fc91b3061e450c90f917512ba176445b92c3282e1064209920923b64e9491482a908ba06e401d90baa82f0b74659541387b648aa65bccb7242a110c8ed844b243e4e2c87680650c06103499f8909121e22fc96185d703fe07e48d993b9234a45d418c8043037132de023938b21da32dc8a1806f01f647d4032808f081a080c0f881ff03f2487c8c691b322ea1e2c2ec88b4996f47d40f881ff196d4fe6369922a996f13cc09384ed099a46348d9830f05ba32da9c5c203243e4fe48ed938b27fb104c8fa538ba7f2476c0fc91750406487c0ff91b303e246349c5804722124bdca0588a8a7f3080c90f93f903e24634a09840d08864ff2a09c04b281b01b404753f98c0a501a9c5c06d011e080c0f8921f231a4fe430290bb27164ff690a940d27f54e2e2239209271647d29fcd3fd27f24822a06c96328174e0c8fa53fd80da01140478477244e17fc206844723ea48549fe9383280f07c48c653fd92c64fea9fcc04500da023c0f8918d23ea10648b4890d12d618149fc91db088648549fdc1ff03f246cc8ba878b0bb218aa9fcc1f1231a47d420c9169121a25ac30285d70c56175c0ff81f9236645d402191f525c24e0c18c88a9037107a602181e903714fbe30281d2a7cf017ca2443ef80820fba9f2c469222714b423c426f84de186c95c5111a222133488953e3805a04dc07253e1853e047a9b6c06926d94f7e38985ce847308e43298098a7bb160c474894aa7b70a4c16553d98432173a9e6c53508fd4f2e29c847aa773180c2eb93b8a79315e40c4510d8caa026604c821c8c5f18bc88653c399fe13f467741978afa065a9e0c3b703354efe8b4932d091d0fbe25c83eea7770ee41b6510f8afa065201ec093221e00f29d7c5510fc94eae0ae819ca753019c15b413585d6133c09a53998de2101a9cac4cd17d94e4e27e8beca7234e2431652eba67e1ae4975538d8dd61e4c203538ba80600f29c4c96327074c248b453818de212c29bec54f08cd4dee2eb878b03a94de62ea87870c5500f601e92fca6d317841f9534b8af20edc0c451718d4211f2889c4d322e1444688884cb22254d0616e92e0a67b0a5408353338c2a1e54a27515f8532041a317c4cd099e457a316c62f0b4618b298cc5f108d949963c09264a5e31dc43b583b725db15ec0c44f559eaa3d5c29f5269876a49a2887d10f01a14b9e2eb8628a5c345a496cd3cd23494b5e31e87a10f5a1bdc2e752d18a6a11ea069c25101a64e240e952bb921e4ace45f81d2a55b14b423d52a98ad611ea007c889001d43762a390dca5074974973527f8c3a4d2a932c6052715496602f9382a4af10849c9520583524812916c37f24593d660268f58a26318149cc50b98c124eba4d7c05f26f5268e20f9396933b01cc968499b80e64b624c7c1ab257526361c0925892ff1074a31474985be1d224bbc05f12ed16a603385a892e70f9c9d5496180d650924afc3e127292576035944492b703f485c49538da64cf203ec1a100f91fae3f590e092a3158c89849478bd64c624a2d2ad2565058e0a8816282ef054c0bb417b82a605ea3eec7c70fb906d60d081b4836706840d941b9834206e20b2c15102c905860a8816087df0f7c1f742ef862e0bba0bcc15302f1075e0d181d6839f068c0e7440987c210220e9c1a303a507460d181d08fe71f243f947f98f921fe23fac7c90fe91fc63e487f092871f1c92b48fb8f8e49fa3ecc7c70fb1102e1f0840a8fb71f1c3ed47f78f921fda453c8fb114d226e47d889a910723ec441491592a62452496c95312a123b64a9892c852323b4148486d91da21b2472c94711c924364a3890c911f251c447491392fe244a43fc97f10fd23a64d188e891a3268c4684917935e245a46cc9af11b121464b98850928325cc4c7491f931a247a438c99d10e1239e4cd88e6908f266c42345b192c216c249fc95f0b6124f64ae85b09247256c2d8452b928a14aa48cc9410a55245e49e852a922b250c29548e9927e14aa254c9230951115e48b845691cf) (ReplayFast.packedGroup 6 0x166c0ca819d07620f4c1b680fd0239042e04391db196e423420a91f4810f02ac9d9918d196e4234876805b203a408408590bb010e4854443921f08ea45d401a824f02be020c219940682bf32dc0af908c849f176401a860500b6219443192c311f201f40dc93ef05820a341bc824b049e1b5647188c1045911d69d9918d0156015408590bb196e423487685f9287611748fa840d241203ac9df857d26aa48aa043c10b217602ac8768cb7211a1b5490f845d241203ac23a80868dab042c85d8cb7211a43b421a808702bf03aca03408782be021a2d3d2290592118e0e580bf023d057e9d9918d196e4234876805b10c60c4447c896b0b4e487c302843508c60b04913815f2365169e4319309021642ec05593b3231a11749048475291d118e188896b10c623e408590bb01564ecc8c68cb7211a43b402d80a1203e181421a93ef058218ac314824902be1ddc3c286b3236648a491594050b7e171423186b110024be2085c10b243e02ac02a85a7274a48a42ea8cb7211a43b407380930062016ca1d85f922ea1b5443293fd01051b5665b908d006221c496180ad037205749f045a7a766463465b908d21da1034a05888482bf4ecc8c686050156015416e878b228618ac07d85d90baa45d49639228821743b465b908d01ce00c405593b3231a016c443921523ea184420f810b26525212085c0ab0bd621aa069c8e3280502aea099109196e42349f491b32766463401990ed00b64fec2d180ab241203ac03f886510c64b0c47c81d30492042c144821f01a621cc8ba410ba7f20282069ccb7211a442401990ed00b603ac03f886510e2087c11d90bb012602ba055d3fb0b4e168c8848cb7211a4fa48d993b3231a00cc0d190ed00b6407481086d501a6021492c886510c60924125824f10e24b0c47c82890582087c16c887322ea08ec0dd90bb0126039c055884d02be042c4718c11280723bc1e54873854e06ca069d1090daa4fec65b908d27d246cc01990ed2806487c069886510c607ec96188f922ea5244153824910e5500e20685d10bae17648ed947f22e94fee8848cb7211a00cc876805b28064824a36921f292601fc04280e7085a4fec85d5493a7664634a36921f0c0a500c90491090daa32dc84693e9236600cc876805b01421a2480e902110ca218c1888871258623e44b592f727de0b048ba82490496093c16c8289043e08ec85d809301ce02ac0af88d310b647d421086c10c5151b6a01920922121b5465b908d006643b4069886510c64b0c47c947304925242069ccb7211a016c069808501ce51b485d5491a766463465b908d21da016ca4846d58daa0282a01d109196e42349d9918d006643b402d80a101d601fc188896b28061acc367921f0c0a10cc3145403a806487c65b908d221200cc9d9918d21da016c075807f10c623e443292c328e60924a48c1d30c2247d2a05d40b10c551ce14481fb043e4c148ba5403996e42348848033276646349f491b321da016c075807f062225ac43188f910ca4b0c30292f708664fbc16091750c5609241448319063606ec60853e9a7d24422966d2cd03714fa6100921f196e423401993b3231a43b49f480e701d642ec904845d23b610b42eb91f528064c3a9f4c201243e4ecc8c68605196e4234a3993e923e9489e2ec9226a91f45a48fa41e98bca07a2377c6ef0539521665b908d00b61034a42548d92661352043ccb7010e4232a45c21d06d9522632a821ca7674ecc0f9921ea76743b465b908d27664ff465b908d00b607ac8ba9487806a02129d9ccb7211a43b402d93b323e9520e07f84b0a767218c9848cb7276642322dac5c50b6a1c9a9d9c42128cd2216018805b27650286a3d80a1110951ee65b908d217f01848fa4885a8f642fc85d8cb7211a2214003c007010d2216a41914328f632dc84690bf217600c404180ed01ce4824876817d1109489e0fb91748143218c984947b244e028490f85ff290b4cfc8fa5483996e423402e947b244e028490f85ff23ea13bca3d8cb7211a42fc85d805d006202128ffc0310bfe03b435c91ff010552062fc947f80ae50eaa3dc0a1243e51ce65b908d27fb10848fa50bf8142487c65b908d217e10cc21693fca8c30f540ce543f84a24fba85fd0bf23e9505e90280c0a17f32dc8468061244e028490f85ff217e00bc028804f009a476c8ba91090bae4c5c91380a1243e32dc84680610bfe5184050921f24561acc2eb88bd1162511403e91b3043e0f5c14481ef04924fbc8c650bf996e42340309227217e43b4924890f10da021423e8cb7211a00dc9fd50bf996e423485f8035006645d4884816704764d92975c5ff25d542fe050921f196e423403092270bfe4f42442d0bf245521be01a932a8a2701549d24475996e42342188427282e485222cc2a928fd044e2f487a70c91034e65b807f211902869138cb7211a51cc43790bb03f608040f9917523664634305947b014243b404980e701a502868fa840d196e423401894732046407c20d841f082a482490a91db0bd6221c88482a7014201fc4328863258623e40dc943f0bc6450c91487ad08b2137c289856b25050286153845908ea50ec0098011022623e40e9943f049202848a14113a046407c29f8cb7211a00c444288a9036606e405485e3022648a407b92f922da450aa3dd22703e646343058cb7211a)))) (q (q (ReplayFast.packedGroup 6 0x40fe2b3903eaa230a9c65052afa55e1a1aa87d50f083e10547dc550f9f5e10ac7e9550d86ae14cca7c54d580a65352a85d509085a10847d755099d5e104c75540078062001aa83c2fb028954160308408aa0705640aa80530239048e1648122aa03194499b54ff87ce114aa7ec6010efe18aaa7dc061010953e6a7687b10fd153de45e890d081553d626582c2a9e73fcca78c15502ae53be2cd8194a9db17a43d68648a9d710b498754e9921a25d2a73c561256153961cf83c88cd719ac33b85cea9c70fa427454e18a8a22043ed53ad904e4eb2a6fc827072e1564a5792990e2619a28b8c49901c645c2a6ec7d10a7d536e09c813f005953662af87c902a2151c47454d78a3a13b2a6ac2c9294d19d61f384668cd319d433485cea9a71c5c38f85cea9a3157c43786650b05533e2df85b30e4d533633d846ea997151ca5b486f874e21baa64d4bf08cd531e2a394b7252a160aa62c547296e4a542c254c38b0e03c44418954a98305cc289846aa97f17d4289943b297b02ec0b952b182f608be9588582845708bc1a0822aa97748dc91d83ad28e605ec34480c3090152e624a847ea96f0dfc0548164a96b0ec41df8842a967472483d841523c152c628384ff19d952be1cb87e8a95b15649d654ab86e64efaa54c5ef0d0e171439454a78bee072aa52c7530ae62032a51c81b0ea645aaa50c75305ed527e33d8466a93b0764187549990421a7ca4c549b8e5a0c2a88bc31d222d136639a84d8a9330ef44075497878e525691987f4a92707bc13954918dfe1c0472c541b8aa2506aa47c8c904a552162a288fa820f12b4083547f87164a62a3dc68f28e70eb42b387f6a8db027c113510982124422a0dc83125314f162df93c4a83326548b148df8f1e237c3fa5413a80a0962a05c57721bd501e3aa880ca80b22944675403a4da3042a00c51f0fb54ff634787f2a7f7232412c53f98c321ac29f4c5430a0615fa9f0c109098921be2af886ea77f082411653b380f608129d6c39725314da640d869f10a5136625384f909b14d5641493298e361fa2993c6890fed4bd60f291a2a58f1c9490d51758ac645d2944c3a10fe949ee4d5895aa4f30df438387d8935b129c27c8735098a26b43fa50bb872a42ea915c68f0fed48a614982cea44f17c4a1d4915922a26a290fc8810fb148560ef8308a413159c43851f5a49a1f6a8edc5510fd1236e46d87f4996f0df465b87d8a177154485d51b3a46e1fda8c6c89b125d266642f8998a17720b485d51758e6a1fd28a1c1bb0599445e380878ea2131be416750ed82120b4285fc68f20a142ee33e9298a11b26a4496857ea0a349ec3fb504189fa161a81fc3ad0fea408e91c817aa04318643b5501da5f21c9a65bd279056130462a486fd0fb1256e37e9162926f49b43ec48df90b226ca469c915136d21d649484c090e71d0c3fa4871874e21be39b87f48d9f0a3447145a7926e26da2d1c1270e5a0c32277c4ef0b4601ac034903e8b4713bc8288067208113be02e805f00c2445a161c05f083e1844042932708110ade22c82a911bd0286021845925124eb2043c4ef056e32dc8468087005e00d401b917523b617b4a1d40878142021c8fa8cb7211a11dc904841b058513be20682c3056e32dc846803503f645d2231c61103a50c7e39387210526506a161c2b703e64634a3d8cb7211a4f3c8fa42b7996e423485f91f5243e180c65b908d08420c7c017803723b600cc884803121764cfc15b91750bf232dc846921f0842180c486896b09de0b0c23144ef856e45d42fc921f23664de42d3431f996e423490f84210c0613bc18f4475a9120db2137c07504dd0c7e65b808521190ade65b908d243e47d4210860300c200d49e84007800e0212127c60500be4fbc160828d0746073e12c88cd11a5057e308886e829f15b44064125806651249988124821705f40a740ab897e4da2043c1cf021632dc84690ed00b6021c8ed803702be020c188896b10c623e49d9918d049e0b0416b82b7243e175c315877701560f5419e40ab839e042c65b908d21da016c04391db006e057c0418865258602ac14f82c328310ade10081ce849f073c9d9918d0c0a080490f41cf821632dc84690ed00b6021c8ed803702be020c43188f910ca4b0c9d9918d0142093c15b82d70582073c2d1860508e90ade0858cb7211a43b402d808723b600dc0af808310c621d405582b7063e05d49b890bb012603422d4c6050f164bd215bc24f2366042c65b908d21da016c04391db006e057c041886311f2219496193b3231a02848a182dd056e16a40e78475a43e09243679472863f042c65b908d21da016c04391db006e057c041886326124ecc8c68149099247d43088408849f0f0c8d9824f021632dc84690ed00b6021c8ed803702be020c4328871015605740b390bb012602b2127c10b196e4234876805b010e476c01b815f0106219496180ab049e014c8ba85e527c206e2127c10b196e4234876805b010e476c01b815f010621a47ba80ab27664634127829f063e4bcc8a1431f85ba0c7a127c11f0155057e8768cb7211a03ac904815f0b3e48aa0afc15f242a32dc84690ed01ce42ec055940102ce0134085808723b600dc02d9023203e02144329297275a48a40ce83d307a2256c1b6415fa1da32dc84680e7217602aca008167009a03ac9049023203e) (q (ReplayFast.packedGroup 6 0x406602a9226a02f1a1486c500b8d46173a7ffc57d03353fce430817a9fb712542364fd78ea250527e9d3591ff53f3e1df92ec9f870e6c10483c5069e3efe16c82529f7317bca804faf806e175c301808524ae2194431929726120fcc27c95049f3300d42ec9256822b12ec15681149eff017c9f741e9a58607a2312c5d30c493d8603792b69e77166441d4f1b8c021de43154efd855a06e2771c06b25d50fc694b83f09d8707dc1674d59a13e074a611c49108f5306e16e81d497f72fec7e98fcf08463eba5fdcbfb1f72105c7d94bfb8822103c7f64a7980d642e24f5c021268527a6433938f1161219e2f2944488932f8c0888bda887f4edc9bc443da57a01f20fec6510ff61b2435841dfa5561f6a0afd2930fb504a63ef812587ae20f2040cfd7082a3efa038c15902b6171c2e4802c809301c4a938ff301023b0c7ed84492016180c2238fff024a3f0c0248f610bca10340ac8157025223f494b930912ca4db4a7e93731e76407c3c5806f2a0e3e62094c0712a4e3fcc0408ec3088e3ffc0928fc300923d842f28043081a05640aa94311e36048e023811c810305540ab80811ffe0654a93859b1fe502067ed81251f8601247b0804300e2103429c853d09e6020479d84e929f601c403d812509e6114c7ed8fc3081a0d5c299886510c64a5c98493f323064db480c901f0c1217a437587952666405c39087fb25310206038807b024a13cc2298fdb00923d84206808102be547a040c07100f60494279845302463bf403980808247039c7718fdb00c204947e180491ec217940218071081a4dc478d943126625122040cfdb00c201c420681f31efe184495d40499fb6048c0248ec3024a3f0c03895271fe601840948fff088a402c30180812a56218a040c0712a4e3fcc0948fff088a402c0ef812300923b0c030802f0101077e09180491d8600440278ee3024a3f0c07389eb1df904a60918049024a01c427981fb08a5048e0928fc300e21034a938ff30246402c2248ec31fb600dc03081ed010a51c47bf4123aa06549c7f9807102523b0c2238fff024640643c281251f863f6c30181de824701c4a938ff302523b0c7ed8603088e3ffc0928fc303fa3e643c5812303bf433478d412382b20554091412980e201ec310812529e6114a092d5271fe6077ca938ff300e210fc76180311fb6018421e900b0c0610349e84071824a00444338fc3025201c477e806d1fb63b0c2109463201501c60388f7f0252219c7e1812500b2549c7f989e91e7601bc7618fdb0842107c8058fff08ba17ac4438ee30062039c0fd82012a5127a609488671f86549c7f989e908ba3b8c0738ec329e2080c7ed8fff083a402a4f4c1272a4e3fcc29c853d29e23f6c7ff84e92729077e22e8ee280e304a409280711fb63b0c2108a78825304946118fdb07c201dc79d80751dfa2fec76188671f860164a938ff302ae1174771803101ce22140498bff13d221940ef884d0252306a611cbfb1d86219c7e181252a4e3fcc7bf8c231dfa01cc22e8fdb1e763b8c01895152a59308e7bf8bfb1d86219c7e195271fe63f6c308845d1dc600c4073932a97f7055c09280592a4e3fcc29c853d00da01c403794f11dfa3dfc7ed8f3b1ffe13a430884cd26da3564611890f01924aca433c867024a549c7f985390a7a2fec761806f29e23f6c79d8fff09d24e5a5fdc15702aa4e6c092803710ce0fac02c801102aa14cc0ad808510ca4b0c23780c12a6208ec7b04a7983e6402a433cfdb082254b2092c12510ce14cc23749eb82b6055c0728fdb04c2180c2098f7f00d64aea481ca7901522b22433c9031d86219c04749039206402c0ad815907ce219c01681ab1efe181402f89eb1dfa3f6c21092ba93d7056c0ac8867024a3b8c481900b01ce27ac2108fda90cf056c0ac90d71ec2012c02a8ec31e362fec7ed40ad815a4a844334bfb9206402c0928ee3007606840aa83e10c06108403092bb1dfa024c073888517f63084432810d10994aee0ad815701ca0924130933f25763dfa092c1251fb521564ab9304824b240c80595271fe611747e185d702aa056ca9781250182087c11d8f61008651e4482885526090496a9795271fe611747e1815502ae01140268ec31e36018409294ef1ffd54bea938ff3082611747e1552ba61251f2481d52b2a5e549c7f9845d1f8600dc0fd82011ec23e64a9888b11206549c7f9845d1f8600dca3c84151fb554c62f2815502b64c14a22821f1e360134060552f9fb63b8c0ad815703e63dfc03586112a5e45a448788bf10da074c12480e51dfa2214a95552f84063b0c20f952da9e63ffaa95c2031d8553cea9394f2aa533d841ab83651f320b2c03f886510c64b0c47c84590112406480f87970ee5549e29c848308f6120ca9280751efe3f6c241952500da3b0c20d80731e7605540ab934127374e6c7cc55258a72056c0ab80e504d211e2a91c1550a66056c060805108cd54861ea9508aa3f07cc7bf551d813e11b2040c40d010147fe2b3817a9def174c3144edf8a9a0e0c3ed4ed5a47a0f22759c4330bb247fa750c8c511e93a7e7508e9f01ce03a47594e9f9d3e03ac76f4ea19d423b540768ef6aa3705540ab8198aa1305540ab8192a8ef106ca3b400f801e045275fd5091d7d54660aa81570329545e3a984e6aa2b1334161551390261fa2a86d50d0c91) (ReplayFast.packedGroup 6 0xb32171c1532476232417188e2ab9b1a2406195cb8ae252e2ae4cdb5241234d2ab8c5672ae1571e9a18254ab8b263ca5c557daafa03caae1c7552b3557066b8898d1a6956fe330820904511ffe3ff8de4ab7b02fcac055bb8aee203aadcc6f92285214e40d8852a4c34984451498f81be263aadbc49508f1551614588e285db0d3412682eca72f55149cb55b5875205ea070d2410fb5036e07080daab6715341c195a702c5567606e959cab631d9c18654bd823252f2ad7c1b1059556b606483a92a81569e9389162ab17231444b4071833633f4038869d2b155646ac785cf04122c1aa47c39d23320824a4788eeab1715ec24c8478ab071c84167556191922242aafc117023200b2aa9c57708f1552e07194b8aa7f1c84168550399f20c6c65c54ffa4be0f2a403d23d07951ff691e817a80e355846538cfd2b2201c442295530ffa0ddcabb955f07951ff63fe88070f9a0a24149951b06ee0e341b6823f046a450ca2886f90fb21504a9e54519356217c8cc8c929f7349742e747ff819235c23fec8452a9501c6ac89561194e33f4038955305120ddcac187552aee0f2c47892410f260e34a8d914303760d8c14a82d10ffe1f3493387fd28a23ee4123498f81b200b203ac2ff131e01d47e754518f9a196434186732b4d17ee28784ec80e3564465385fb19fa329cab095912b1601c4144426f84de263c03b81889a4f0b3c166950306d901c640088030ff61f34038864706ee1a243e68cf72aee0f2c47892411a4e23d442d838d0f7e143c0dd91432b3e0b441b28297052a12c47dc82470cb20ff43ed86c10a82120c2344fb9809a5142693c6f91a4e1f5c3ec86590a8254fa038c38d05260c3418580770376450c32382cb0e2a1ea403881f129fd01c630d81ab1f72173c10a836d048e013403855ab8df21f642a48e70ab17562c2fdc63b0e3a0a240e386830bf5562e144958b033556a61dc959b8aee2032ac5c38d0f9a055c1df92bd24ce562c30c86a314ae173aac8d59119fa0bdcacd819aab4f1f6c7eb854124b956961b1835506d24f62ad1c1db01160812ad0cced025e3192acfc36306aa0b32acec0d70059566e6c887fd01c6124423f559981ba076c13955958df25652acbc5490fb51bde14b86f6ab2b1f5c3ec86612b2715246d355918d5e33f2ac7cae315ce173aac6cbad1762173aac5c2970e2a2402693c6f90fb2458c2a48d26ab130a540165253871a494c93382970b9d561e1d49412a7f74fec44842e384a60b8c0bb501f8702153480f9534ab0b152492087dcab07556c0cd55818aae05ca98dd25d2636173aaa8c6f905a51d963b29550aaff085c016557d90ba23daab0d561194d548e10b82728a6714cca91846ca7b3499c9ec836caaef0e74abb557b86ee36d46ca8da70736220495b5579a4be0f32abbc39b1b8d55d614b836caae70f9c2265571819205eaab7cde7019235caab6c5b70b661dc2a98d53105a555ae1b69267042a173aab4d25d268d559e011814aaacb15dc404556380da3f3aab0ccc906720ddc18a83cd2abf23c49208cf92abb3044671551d89225472aadc57b077e2042aacc5490cc21f6aaabc54919c5555635585ceaaa745540cd55518ebe173aaa7d2bb033555366c88288aa974af40cd5549842a195aaa3c49108d555163aa82f6aa870e6c44055418aca05eaa9fc0bf2a7b1244236553b90be0f2aa9cc3b706d954de097856502f154d62a694b68bf70fd42fd55339286153493894b683cf173ca9781e7061554c61b18246aa5f1d3c3ac85ceaa5b08a446881b105160b32a95c259119223baa60c6990d36173aa0bc557298142fe1d590be80af015ca0b403d81d200f2470c7c911c13ebe2098fae822b00fc08a4ee388323b8a094c6db02513bde3028ef6a9c30ddca7054fb883e53ea975c41925d550f62f2943ca6f710a49bd53b988264ee2902c055240948ae1d5922a8c4b17fc3124f1b8baa3c6a77ec5e31df951f6030947ca99b1554a665143871a450a9f3c43527cd51960399464a87f017ca1f5479807651e2254c3e509510a460d3829090a3069c42848e587c62392473c3e311cd115e1f18456a9e7159ca794873874e21caa5fc56b297d4e3e2b5938e8fcf0e443f352b387064aca955c577255542e62a790b8a7e7010ca3c41fd8c3207f2231c06b08c54eb62ac93aca4f3152493c40ab88564fca020c041015554a6037936092bf01a44af524f86ee493a9e8c57927a1506e1c5941aa95f1564a57516f80ae45baa93c7cb02aa0e5c3f686810cde14fc25585cea6930ecc86f93491019547e1d6923b246e159ca7981790e5a049c275550782e6144c237550190be4662a79c3ad0fe944261c1854d112649040b1910922c5468e0ec91a290e7158c43954f18e9e1d6433554ef8ada0ee440654bf892611fa24dc54f093551161b983c4a863155ca5f54158a9652da9f7c567247648dc0bc82e10fe94f461dd80e303114ede2af8582a6334c64234539ba9424e5e4228d90a72b15742a385828d3f1a7c40d9154a69705049a5538f8a9e124c2d048a1914205e29a1d2370fee1fcc29482e511c5003e0498039001d4cae2c192ed8cca1fd295ec57b077e20323f3c71b0fcd4aee34e9154a56f0ddc60852b38a9a0592955c6a90ea22022862c4cb218942e6249846ca13f059480fc89b13561f6a24dc49b0b41))) (q (ReplayFast.packedGroup 6 0xecc1c287c70702082420290df11821a24adf82590362232cb2782ccaa8b5514625568b87420f2aaa2c19d19f6324cb45838504de343405482092a8a0a4cab1568d80e60512b45d68b19f557661bf889111820584aec8226aac70dfc16682cf03620424ab1568b99260e140a8826f0f8e0e0c68680a9041254d44488897118a089c0d882cd05160d6c14988e315ce208cb4542ed874648dc46c82ed11c5551610480a906fe05443e395351122225c4628227131a06c471882cd07465512ab1d56302c15a2e0a887c70706343405482092a6a224444b88c5044e06c4166828b11c656ec57355d982125762b44c46d2d0f119c0289364ad0b4354879878721d55a0e32087c284df09bc0ce48538d12214ab35d35b00224d92b0dc5792c07125423d549ba49a458a697c98f293509be1378d2f2a321f2c1c283b324ce295c688426f84de312a9fdc2932c3509be697826f0e3601d4649960318fa0a1c9fd563187561a3c12c53fb8412338c67e8cf7282a0eac34793faac0701d40618c7d050e338c67e8cf919ee505444892372ce6589465c934b19d934be6978c4aa93715e4a5c8e378e3a1c54a604db98df2569a6bbc579297135062ba8141031134be68686f92b4e33ea686c07518f92b9e1d183ab1c6d10161d4923b119205ec12c855b2c6109be573840504121c6c03a9451050e350414983af04de34346bb96031ae222443479237119209543f981cd293509be69780c904120dfc054826f1d2639dc2a59415245a224444b88c9118a096435b822c84df55c444f88932c7609ba6a0d4511a8234346b98d772c0635c46a58891246e59ca6a0cd2f04120dfc6a08891282a09bcb1d8e769a8348ecaf895711c6d1016573871b160a2c1c6ec84051a232064b35940a880b3444a0a8891246e48ec6f38d411bd6159c1d68179024e53cc39687371b8e0a4c2024ae78e3e1c5c1c2807515ce2b8c69a8d85050e36ccb1d8db90aee20649a490d8ad030eccadd4d31839a094a697cd312c7634bab2bc6610fad58ae74c962b1ae957ee6dc8d352c7636caad3d5a72a69558eac582269f7f227c45188d1119a3efaa5ac89b2cad51461d483ab1aed0af61d982bca4971264afd431f892a11fc34d85cf0cd60b162fa8466857b208cadd4075a8a2454413a94510e3e1c5c38d967d0ab2055414087cb071a405c34280bf2b7a066c141924b058a0af408c8117108652d40d6857b24ba0c7c03a9562863f0edc90a9347063d59fe2bd925caac715ec1df815503760e3416581c506da573c08b85cf268e558c10296518c265942b3ec281033959ee39c9679894e22862b288a0acd71a8cb3555e386ea578aab4c181027a04dcab456778af24972af7c7cb257a45542bd86192bdd5916b228c92aceb1864278567387464ff2b38c2c502e559be30d86b0acdb15dc407880d0d461d92b35c6a929a559a62b383ad05260c2cb2c95df8e5a049caef566781660272b32c68928e5598e39a903eacc30e0c92846f789561d3438a86f6acbf185c3e0565d8d5e09caaeec3ad0ace5774a39565b882641bab2cc2930611558e0379562a13f0e0c2a6909eacaf26ac3ee5321931e4f223ead3210fa959560378144aca758ec67b56518c2a2042b27c28b11a14d4e16c9352ac9b047416555fdabfa4292b25c3ab2c4e3192b24c6150ed949ee1c19251113649eab23c01301c958f6b1e8dc6ac8b33dc632962719f9590e258853eac831a24a05500b8aee4aac805880eac7f15941d68873025e5772b1ece311a9638dcb1dc3a92c4d58e61d59174ac6f0ae41b6535387460b7c1259352838b0e340e28119059558d61498755061558ce08b8119131d58c6344880eac17582cb17c06f02955146a288281199158b6185872d0ff158aeb138e90ac53188436156278d1e55c491c9472a42b04f490a54518786514467d561f8eaa4af2b0cd53b1355514613a837728a20e841e588f124825864b0f56258ac648aab0fc19d06ee51441d083cb11e249040dd961eac473a3c95b8e70a8a306741c6829f00e2588c149832b22860ddca2886f90fb21f5c2a08659017e541ab11c1bb06ee0674abb9623062a0f2c47892412c3d588eabb8377078a23c492096232c330ce4b0c5623aaee0ddc1e288f1248206ecb0f819cac4319cc2e7561f817e338c2a487db0fb2196437c959f249558763ad961b82820c32b0cccf92c2f4adc6715615817e155c2365613a5a213a2b08c3bf2c1f206cadd56018526071c27287cf2c0155460849550ac1b15ec1df8074ac170a5407d82caac130ddc3ec56078e36209ca5754138d1e504ab02c5290fe9580e69a94151ac137463448dd0a7fb1cdc9fe42ed85da1fcab00c29309ca0ed43e881e6ab5f56bc11355ff8c321dd2afec0e720bd57ee3208454abf31c740e082d0abef11bca9e9480abaf52ac1b988c32bad57d635680db08f957ceaa282caabe348ec06482e30a4e05eaaf7d25d21a157b60df82ca84df36cca0a8e7080eb01d4137955aab771a74add55eb8a9648c2af4c5772971579e33d90d8abcb027caf1c54b02c9374606194b89ab737440648d5aabc3076418555c9ab923652aefd4f32bbb48e40bc45a3a9e6168c0bc554b8af21a84aa555db8a5e11baaecc1b105a1575e47883caabab06bcac455d38a5a11b2ae8c0c32791573e3e8821506d9071e1c681c70e3a) (q (ReplayFast.packedGroup 6 0xedc9338d41131e1f7e256853e8ca70e3c08c95ec81df09bc1c7803d16a654b432988432a8a33f465c803d2a5a194c421826f16a61564a9c8c931a1a08245738cc906e6523c47887c90da61b8437287df11ea21fc46188ef119248dc07787370fea14a4468828b242a11b2077c209071e2ed45d9857908fe030c12981cd01de58cc0b940ef813e485407782bb2765194e5a9826f071e156438d87ed007a209c03a95390f960554aae8293076e0b346939267038219bc10e8027013654bc32992d5061956ae919948eaabb324c6868ae72aba33f2acad22b19ed55765a9803d104e54b4aabc7c90412332467b8cb906e6523c34795c711dd095e1498256a91f0dcc1e546538ca64f140fe9337229d392e91d88c902ee094c09381cd06112d4e67d8e4b19262d4c6868cf70cc20e04a4795570fb5523e4d5885f233233225a9cb5319f54a8e97c872096a709bc0c58b53076600f440f8c931a1a0e0410487c718ca33e4951899f2ab94a8e1d480c902a648ecaf888e32b5a05dc65c828b19da049cad84e4b96a6392c86bc57b2825392e01e882303352d4e01e826f2a722d4c0c588409c3b5654ad54b5399f633f401e95392bb220fc1378b5305260e3c70e82cf059a045c0b581671c96037c06c90d7092a11a2725c57929721b24afb4e1d876e0a4c3c9830d02fa586a6cec3b72c392d4e01e953919263434aec883f2be60e041378b531c9636742bc83811c960eac104948f1c3a2cdc59a8e291c5646642a485570ac623bc47887db246e230c32c87f725463f6c344829501765712a47c579075608241c087c72c36030c24a948f1991367637c95570fb12d4e01e826f2c562d4c59b8b351b392d4e2ba83ab070208243e3961b018612545a9948fa332523c47793432c831a2423c4b5396a62d3c6ce562b8f521e4c2ba838f02aa586c0be84eb29c614bc29d84ad24ce52f499055f3abe654e2725c9ab1c96217cb458e1cabf705542ab925c9c97267c4d5923710be21ccb458e4aabe7060cb0d55d9831609ba6cec575092a367436484789b3b155c1c78fdb02ce3672ae0d4512c5556be0a980c92ae240fc44f88a311a22334ac9c2e504a5553e4cf9596aa73066ca96c3db0079168e2b383ad247648dc2d154078772501a688c2cb0bee0b3a01ec075007a0a2401e954f1a2151b62bb94138d3a56da688c075007a0a24688826f071e579a720c181250534be1db830a9a23344467e4257876e095a688c075007a0a241378d11192634bc03a8c7d282639041b9820907561f24b4588ef11e2230ca36828b0526238ca818fa6a8db0dcc9514e419c8209ba951c557071e0b3490a81b125463f6a720ca5714a63902a09c03d1991390624a8579071e367408c8117131e11ea6cec57905a20b3cafc81bf052e0a54a6095c49a5f33f467d807504de00f46888c931b3a34bc14486f904120e041d587c91c825a2c47788f1118649043ec87d70aae148c32c88e305163f6c90ac38f013e059cad74e4182aa2d4c5a785570af2125497c831f1c824c643904e418aae05542bc92f9071e059c05d898f052a0b2c71bc5f70e410c7e24a847f0d320c7a697c07504de00f46888c931b3a0a2437c83811c6e34bcb4588f124821f643eb85410cb23f6a697c38f16a62d3c2ab81730232045c6974e3787020eac3e482090df20e3c04f816f02ce38dcb4588ef11e2230c92082270fb206c429195f29c6f1be41048b53169e39042a490f10cb238da878c381045a4dd43ee4d9d8df236746db8377233223c492095930fb135861db92149a630a4ca9c4d11833600f6137838f02aa00f43e58559295e34c41d992670f96517c6884d3184de062c6328c93050e594c67e403d99f6324c6868d3104de51b401e818b18ca33dc06485772c9d095e166836d0362081c11440c78192504a01eccfb04de0e3c0c58d3128da0ecc68681550f9a499c37c80750702324c104952d1ae259043308557007a031c465825904ae0e8c0e68d4b22b259644cd90ef21e217bc93e40c7a4821f742a48d60807b2ae4b208d7107661be4063857721be203497c87d70c321a8c4d385cf12e6231442d85ef23ba570435f803d0d8154b610483b3019210144cf83810df2595c67b5413a82655c2a36cd3104de062c64994512c893616afd8d849a635a04698434f914a0d3a698c26f03163194a3686591a1a09bc698818b02a609bc1c78cfb192633f43e3838104125144ab8889f118654b2a36cd0d04de34c40c5946caac70e04608546d84de0e3c67d8c9319fa31943e3838104125144ab88153113e230c468828b059a155c0d8946d1fb534c6b408d310cb209bc649818b2ac63432ac2c51f0fb9558ea2886f919f633f463283812ae2227cac28ce29a635a04ab1826f1926062ca28807518fa33f463295d9041255c406483af114659a44668d30aac709bc2ab9562abb333f467c8cb918ca1cdc064903eaac7295c5298e37871e38dc24a86e70c825322137c26f189555162aa954484df09bc0ce55458cf61fb2137c1512a8a0e441378c932d3a2064686837f01520824aec956305160a4c57388e30a4252dc44b88c5277e5a8632c969f8aaa1fb2b4ed545072209bcb4dc5550fd15a66b068204ad2f48dca79482f905e579ab4ad58b04595a4e0e6830aad2317cc93e568f8c7a0812ae3c3ab1192571ab27c3a902a6) (ReplayFast.packedGroup 6 0x1b565738dc7074e37aa151d575054633f41d58c9285470f6c19780a906fe05441c583b1007a225c7088e171b821a3c3e48209054608b436a88c1118e0a2c91b88c911320954a5b81cd0a3e58b244bccfd112e324aacac1e10409225e3e480a906fe08240b089b1112e52dc28f9594912f0e2c44b88c5045a0a8e32c90d882c30dfc0a88893118623440b082a3044d03868cc923f11e2147c070561387721d5440f880cab870ee4ae155f184460abaaecc3b90eaa207cacd55b19036587aaccc31d19f1563e1048dc691af0e0c46b5575aaea0672abfc269051109b61cd9444813709b404d557599f60a1caba5557903e36423f8c6890e5a1fc2aaac8eb13561f5a957c5ef255d54e637c87ba84b7096c8a75537a476463aa91d27919c5392e1d48e4aa4a349448a982ad22c552d61bd854b0222058aa4dc39b079148861d295369d2f1bf4ad34e8387921be4a4d48d79126490492882ab22c51c7e30b87ba8e2317a4391470da9360f122d2c8d705610ae601e8e172c76384215ac54d070652d4959426f84de3a5c39c8e8684df1cdc3a18e82830b5a5c47740718e221694386403d8e2e48840aa807107221f2c01e95b103360eec93385590e3e09bc0b98119022e0614a9c8363056a210c35783bb2aad0ad691080710722156413781732a720ae415a829706c600f43e581552b62066c1dd9267022e04640c295230fda55fc328826327a21ab4aaa89eb00de5a3aabfd22100e20e442ac826f02e654e41b1803d0f960554ad8819b0776499c08b8119030a555eacc95558af2027492e802caa7300f4ad8819b077648840aa807107221f2c1b6825f24ce15641378173022e04640c292ceaa5b0dcc114426f8e3e1c5c01e95b1033609bca814ec39d860b4a137d22102aa01c43e595b103361564b3b8071072248842ac952302ce0ce4afc803d2b62066c1dd82cf06c61f2c0aa9267052a09bc0c295f105a1548e38f871700e200f4ad8819b0e36540eaf988428d4b1a94aaa471f84fa00f238bc03d00e256c4910819b02aa0e443e583bb24ce52bc2ac87170e3e524e071857924ba4ecc967546f86e608b29f7c0e327a215e49a59282a5ab52541e65221ab6206720c2c18524ba567290bc027003203028ffc567075a05e28eec3ad27dd463e1d691fe9a1b10349f94bad99f2338c2828cd691ff497ca2247598d5e554a03ac6a1297101c667d807106564b5447f803d00e20a4c68692f500ea4b540ab83b5033a07648d1827d0ca60c2c0be8141026e2114a4987590b9a170c3b547598eb21dac2e5957f1d411d662e086192a4600b203ad2d511fe01c419692d51a1a055c01e83b5052601d40ce81d9234609f40be81810eb258d44204759865a0ed414981d906161d3c3ac93f5175a0b34167946f03520704a44816b0b9e563c92e90ef8cc240925d6c32d076a0a4c185874f0eb24fd416b954f0e3a1e5c3ca8bad2b1e198481291b52442463c90b90ef24ce018c9bd897323b94b5696a8d0ca927055c3e6945722a934360cd803d00e20ca41ed827f1b220a4c01e83b52a5a34325d6c3b517622eb40f3407180e233ea70ec2070d12524a038d5b103360674a8c803d00e2576442295031c3a32e2a81cd2707760e3c3e6857b257a455493395fb2a72097c3558fcf2bda3a84a6d87709c3b56c40ce819b00e2332401e9503079a23bc91b955719f901c665c803d2b62066c13e96132b62067419c803d04fa54640cd838f19920ddc1cd83cb11e2490403a8e1d07760a7cb0b8cfd00e21f342bd94a5257a455493395fb0d4a3f5c28a863d0f85585e0ce837707360f2c4779237007a555c0cd5613abe62102a9cc3bb071e0974a9c55f38af6038c3578480abe30a5c0f593b304e5555e4399556aa7354e41b655579a4e295c5298ced2aae05f4a6d95ed842e02d404e55d9aa9600f2ae2c2230fad43b637c90ecab6309ec01e52d5831600f413f92d4aaeb33dc63e9533189517b62f685e905a155762b89612aaaf0eec2ba818901ba035c6939539005a045c08345c58b8a16f43b852f5827a4bd2aa7c5ef0d0d54e614a8367035e349cafd959c839304640e482d0aa5b0e046328cfd19ee338c2d186612a9d544e2b98810a04751cc1d68567204552f62fa846ea91317cc343546fa7ea0b340e0958ca8c30a4c38e871503cd4fd63e893f4a7671a9c35685cea5ab3434625953319ed49ce09e813700590b9e1d3856729e60b9c0bc4ea18f9e55d2137c04d009e0b4212bc3910e36544a04dc09b291100f603a826f0f960e44750825702aa066c01e83bf24ce51bc5a9403d807a0cac6498d0d04122b9c750819b04de0e4401e8315199232e467e8373288a1f24aab88ef2b8e1a24af392158dca41225a9c55902aa2d4ca564ea187aa00f26a0c55521b22d4e33795ee84df00f4195826e8feb062c664426f99f6095c137818b0fea2d4a693c557071e52f25a9c03d062a332467c83772aee0f1447892412c2d1fd619c803c84df00f41ea819a84af518401e40ef8dd649cc390403daa5a01d45a9803d28de54b4a9c826f16a615643e5838f02aa324c68680ef0fea1fb432c8cc9073a0dcca478ea104ad1fd61378155071e2d4c3e5953901de0a4c64985592a5a34341048cc9073a0dcca4788f1118648540b98119022e0edc933857924ba1fd494193208b4f169c26a47f58af2))))) (q (q (q (ReplayFast.packedGroup 6 0x48dc0aa8e2910e633ec7d592791b4e39ac33093d10af2137c8da853f2952138c3de426184c609840f781f303e246e486a91af20be1ae407386b5234e429422f91b481ab0acc583816101aa0a3c32dc3c303350a3ea5787130e320ed40aa87cb072e499c2ac949281ab0acc0ec8333160e00f41478e1506ee5a2c70b88ef27a248dc0a08e0f0ac60352147cb07056633dc0ec837124d233ec1b8833318ca09d41d083cb11e249044779237051e31f204ac1d9007a1c141e6827511de23c40a69237248249a404a8e151b1e3524147c6612802035204ac3a103b245fc1e688ef246e38c4478924104ea3e9c16b82490f9202546ba8ab71a6a198437d4095879a23c492088ef246e09d40ec917f05ae0e8406a851f0ac6025412dce8503a305049e84095812a1f6a06ac3b503b20e8494487f70e5a1a24a4e825b02fa09ca04ac249246e38c40e888b910f23e9c3e4865f0cb6198457280e312e24354147806301aa0254471470583b245fc16b83a10f9200f47088e9106e20f2447788f1246e38c412481d1116e490446a8baf03463e9c13a8db31bb21bee97f87050df60a9410689709bb3198c32e8dd9281138c6305860f0fe525c60d1897103a1376614786fb2be2238a338c24105110ace58382b30786405c14442b9ab323842159cb0707860e840b0828907260acc18a8cf719f60ddcb4588ef11e248dc92085572b7a02fc649868f24561fcc28f872d0fb61f6432c86f908de1ef444387ba85672c1c01e83cd11e249043388b07079a23c4920803d056637046f492791bb10ace58383c3079a23bc91b88f124820584144839305721f2401e868f2456147c1598e151be20ddc3ed95c70cb2081c2ab80bf2bee091a159cb0707860e841e688ef246e1a3c3f9872d2456147c2ad88f510b623c49208289007a0dc415986590fb61b0435f96350912188473086830a1e1ee46c2872885672c1c1b883c307420f3447792370d1e1fcc47a885b11e223540b0828905720acc0fb88f1248223bc1c987c9017e091c10395c71c510ace1c995bd017e585408484832c520aca338ce111d2249e473842eda46e1f24b0282ec85732c1c0b082b9078600f4a5787130e320e5ca5685590f960ccc0aa8289047a08d41208671033605cc1db926706da0a640908019008e173c31a959485732c1c15c8659007a33dc67d83772d1638c447788f11b8248dc920940124550ae658383c3066605841448393007a33dc67d83772d1623bc91b8e3116462c7c6e082b92c4a0edc2ab95bd017e383c23781411b3a0154b294e3186ee5a2c47892412a4522ce1bb87da856742942ab91b50e5a1ddc8d787bb0ba6180437c9507056610344594871a46e58cc29488709b0b1d3425584e69ae31cd490e4b07818e0a1c66447f584120de446840c79b0a1fd4063819a95730ccc8d140c782c20a0413d80c68ee7042415840c7818e2ae4a5694af075e0cbc13d8cfd0ee6592c64947738f9217bc01e8db31bca1ffc7088d7106f20824a28918f02a61dccb494ab984f62ae4063ccfd160e324c0638c649763004c0118120960f00f47088e31051a2c1a55cc397067652b4a5785ef0ab2055401e83af15722efc33794a695730e5c1d78155295e0cec13d94ad0ab22ae2063c0c7041231f2583c7c9007a36cc6f287ff1c2235c41bc820928a2463c0a9834e95731f2c93387130bde00f433794a70b822ae45838bb12b22031aa53c7cb24ce54bc573863503c21f0418796ab0202137c0a385150022022ca5382048feb1fd40b04d8582c21fd46c2819a9d270ed40ec83ad0ace468caef830a9b0b0a046c295c104f637a26c2c27b1b0a1f1c1c08e931926592c67e42b9807a352415c8dc0854b230c46882a504515616330838124825614ad7c5230fb53a4e7498de50ffe35c41d69571207e08240a9872d2b5e58f41d7832f2d25561610483810f8e230c46882a12b7d232e330820907021f1c0a981cf04b2232c46788c324822294adf817b054a5612b49c89f11462344466828b2d26094ab58d2f90e51405e1ca9016ad5f48f4a4d56ad88ee11b2b55c33306155aa62fa87268b4b0dec2d294b4a7ef4fdcad656a7804a007c07255ef877e1f340ab92672bde4a62b52c755102125064a08746abdf19c4af756a38e0239d2b4ec3a30d9d5a5e2bb85cf0eca1aa4408568f8dea12b414e5689862e526ab40c29b06150abe14682aeacd3172c015829c9c5338d493c8e28acaf0dc4b165633851a58ca938d4b524e249e2b29c2992641593e23b93c8ac8b1d6c3e04161833a0a040b045a582221692b1ace912c4a3a12b19c7c90e6e0bb274cce991bd238d4b398e90aa6f54dc477562d874258ae18e83c8ac3b19ec3f2561b91de48dc8ba4e17807a35249348e16a7bf48ec91b918f28e6030c9ef56179bd63f5aa66c3e7242e53326f5c5551bd5566618b8e30aaeb566466452698742159c91f83cb018623bc91d923702f253cca3981270e5a1a2493453df8d1209ca0b0c19d04f605826f5c6810e321f926a0c4950dcd2b9e2aa90d90fd219bc34093de818f0ea4063416182c20652463c5550cf63f6a44bc5550cf65a2236ac815257505860ce95750716058440c82a382ae1f2c1d892671a81058663e828718960a8c64986d5007a329c67e820901520dfc3e48cf702c21a3c4d887f70a3e52dc44895c71971) (q (ReplayFast.packedGroup 6 0xe240aa83b324ce155c237853f016a02ec27184ad00f200b2382c1bd0cb61ffc6ad8623175a484a28dc77128ba146a177c161071202541d987cd02aa45643af865f100a0bbc3824773a1d243543c490f28e0b05542ab96428de7059c237451b8a3606f432d87ff1ab6188ca5892128cb743a4875878b21a90bceab78772820306f40cd8095037a15dc06182b902c205543e6838907660a0486f86890d46186404d836d0de60cbc17987170c7e04043b942f3837a02542bb90df0c3211dc344828101860ae438b877305e60402197d6a70cb6173a179c1610c92179c2f5816f82de11aa080c161071202541d98155037a0a04179832f0f9a15dc86f809b282245641b681010de6186423b86a32d4e1c1428b834d2ae622e61fa85ce8e0b06f404a86a32d4e058428d85f309de0814b48916f117217dc8d0816f119642c40768705208641dc84484cd1d01232e82f919f235e465c7d791ac9173173c00c81ca8ee73a3c7098db51ae6379c74a83a9119505be0b784668be701b4b23808e88eb45bc0e585f308cd0ae615c843d837a066a17ac6fb2d190ae60de816102aa02541c483b3050209eca52871705720bcc2bb90df0d120c040a490c92b420bd4ac78d94860331940648c9285eb352c7158dc72b0e56b2179c3b30f9a1bec2bb90df101a026c9ab42ef80460a6423a42b3867257e2150c3bf02aa1f341cb926716a5082e1df961f294a052a0dec161012a1f341df88b904ea087c3b9857b22aa4af438b81bd04160bbc19e960d22fe0acc7e782a1214a11dc8d3919f01da417c0fc820322a623648d742ef8ee6058404a87cd077e055445c839324ce2d4c38b827522aa1a2495e82d705663f3c06182ef03de08040ff82f505e60db4103813308ee0c04382843d01da122485192e1215910f68c4920723ce108497043019c9a3a446f29199073a54aa177c0950f9a058495e9155077e22e438b8773037a082c1598fcf22b20bbc85282d7060245fc23b91a7233e4b8420684170a3646b2180c1f120be11dc07691a685df02543e683bf02c205541c992670af602e40b7823f24ba0a644c742b38726055415941bd812a0efc45c8275043e4af48aa87772c3e5294b0681bd03ee08040ff87a50f320bbc7e7830119ee11dc22a843d0912335a21ed07d2406268c8f34301a29244f48219141223244542ea8035086a181421e862a85df02541df871702c21f340aa8393257a0ace080836d046a155c15941bd812a22e413a961f2c1a1c5c0b0839302aa0bbc0de82050c7a025495e874b02c21f341df815524ce15ecafd900a837b4af43a5961f0f9a0efc93381bd04620db4b34900a85df02541808fcf1172587c95e874b077e1c5c0b087cd02aa0e4c8aa86190af607e423b82a12c2a08d417748d980761064a13807c854305540b7823f0a7e04141504301812a22e413a961f2c1a4af43a583bf294a1c5c3e6816102aa0e4c93391550c3204041b695cf04620c04102863d1fae27ac015814a8603025445c83bf02c20e4cb0f94a51ec256f2080c301020122e604a87732a9921e6afe90d48ee7062c0b04705a11641f435d908e8df7008c00e80e48cbf502c04a465b93d6009c072434d88ee1132177d26706da091cb3486832c410ae6ae1809482030404150c6f305390a3e1bb831724f249344d0426f872656f2130c3ab2ae1096e37e8e0a84430de411082a90542555206ac047003a0482063c75b028d025667e80c701aa025401e83c3041755d46534095812a405c583865b160e0f0c14483a101aa058404a83cd11de48dca5783970f96055401e820b067a096c1dd93d101c604e4377836d04be4b3a12dc76f237a09bc71991751c55082e58383c302c20254a5785590f960a240b0815527dd028e10580a30459025658380d502c202541d0803d04ea0f34477923704c2096c17782b9051e196a15cce991d290a3e1e688f1248223bc91b8275051e196415c42ef9b82384c9fe8df084b70f344789241007a096c1d083cd11de48dc13088f510b623c492088d5119209d41c9803d06e2196c1478659057237a474a868f2c6a1afc3f9934b0ef2030c12c95bd069a1dca15cc37107421f6c927851f2456379a147c39302aa155c05f95bd057207dc123836b051d0ae67d5828e85670e4c0aa80bf2b7a0a3e2bc853f08de03fc96e4261879a23c492096231d21025658380d5079a23c4920803d012a096e70a8e13256e382a04acb07078603541448cf7079a23c492088ef246e0e8404a825b2b92098493c8661051d098671a8e95241235d212dc3a1079a23bc478924111b2096c93c8261051f493c7394261879a23bc46c825b0cc255ea12dce351d2a1cdc9e8812705dd025658383c301aa0a2467b8261079a23bc91b88f1007a05341d0809524d2096c6b98d751a6a1984927425b876a0e8492087c90cbe3a548ba825a81ab33f40b080d505662c1ca5787190e26196c1cb85590f9605541dd92672925035606a82b3160e00f41478275074205341e588f124820ae437d831719710a3e58383c303362c1c01e82b304ea053467b83cd11e2490414786fb9c2a363c33087db0a92382a147cb07007a0acc13a814d01aa33dc1e688f111de48dc1d0828f19f60eec92087c90cbf49e46d3866101c61f6c3eb851f0a460a9470e87f6851f05842ab803d04ea0f34478924111de) (ReplayFast.packedGroup 6 0x107c8c3400b8f361e843ca905f0eee18f405581f308ba1034844903320aa41dc0fd893b0552178c01d88dd03720b6416d88a9115a22bc47c92a111123dd44c38463064e00ec7688ecd08b6423c112800b0126092c058837501a5002e22d908f044a120c005886b2079002e01d84bb022a01c400591992afa02ba46ec8dd2349417e90d9091083e47e26cacd9520be47bc20d9202a0bf107c21891e69b2b422483e841720ed24ee8269173083e4582284c50923ce471421191ee921f47e48c38d952265242e8e2842b23dd1e8e3d19089082a475a3d1c411083e41b2284c50923ae103c9014509882e55c2055c0ab0f461e6c3d091ad0406417c20f919e81571e6c3d195750f361e8c05587a1235a243c88e919f099a1e548dd863d0eee07cc8bf933b121624ec2848647097650ec02a90f6921f1e8c3cd919f0f361e8c0f9917f01561e8c3cd9471232e243c8b4519780c2465c86a957b234e03acac181fb22a5560e01a8082aaf7117444290a4a32f01cc45f817d00c251248d290f705ae4ad2055c79b0f46465c3d091ad0f2a46ec101905f0156241443680372af607cca11917ea677184499d557b8f461e6c8cb87a1235a10acabac20320bd55c68e7841123cd1626a7f8588aadf13d49ca54958742158ca4a8df0a0d3224cb305059a0ae104482c5047a0d20aa482b5045a08a1044823556b8a6a168290ac55f2429559e9388cd2aaab20a4a57555390621fa2aa6c55302e554c61c681bb2a6154dea9b83ccaa57157c1bb83a10b0a25244a58955246e490442f92890fb20f2439686f92a4f0c543df552386ee4edc70b894b12aa490442f96090efa0f224cac9952c11541e1bb866123ea523aa7dc82b28fd493638d924ca9d31b0442d894e8603204c180482f871620ba405c3bd10155326a3994bb8cca161aa58c6a92aa552a62a38bdaa94f19bc32b50d3a1a64102a49c3ad22e951761b8962aa8a3157427e8582a8230eac70b4faf80c23eba094c7ab02513f0e01a94fa9dfb00fc77e48cf919e3f0a45ac06b116950062ac9526a6870e9c9a153fd8ae211ea9f7c567297526b62b189aca5af18d496b41df8a8a077a9f1c38f2abe575416953bb9986140466242bf86ea0afa402d3bb1626201456353bba37a0eb41d58aa2a37b157c8de85829b930e841ce839b1b9145962839164a727144c165535787021f629a4c37f02c94cae27d850116ed0afe15f8164a5ff157c2b0855d1add06fe2be81bf27fd4bb60648804a59f0324ada52b18ae213a2955c5350901006e00d8011018139ae7358be8a547415c2099058a4d33a14747d0651d1e41fa926c3910fd948569768584a37b46cc4a449318b0624c426b51b98abe4a228d7c35b06a20b328d0c55f07420dcc89651198abe0e8489641bf8af206fc879c6d3297143ae2c390d3a23e0f320dfc6d3037d43262ac87ec917311441f388b8a16314dc23c4d3182ae34c2851c339107d3ee61f485cb0b821db427341bf837e0a142be921503353e9e1ba81649d0b3a148e8841523d13a6674290651d1f104c8384e85884210b48e04e718a8a150c5c54df186ee5a2a0dfc1bf0afa37c2735c50117d537c624a88352092066a46dc3ad29cd06fe0df87730afa1b6c3728287107e0e442aa8897299255120dfc645093215f4143845108aa0f9c73583390f5206fc0cd80df1be106fe0df805505a10bc646d82f09cd715f424c864508aa212c28b4e6187424bba726ccc509ea331a71ac3a1119538ce67484f519e538c62a28e2b8a8633a2476c8ed11ed37c66f8819c9c5315e40cd4e1d8722534c3f64e178abe4caa707c55508cd0a5614a8e0e9c234a8c1694e0f86ce0a5cb214df19bd203640cd4de9871e575416782cd0352557a6f3c127045d0c160d483049bcb0e7c1e54dd9802600440724dc7a7262fca6e0c38d2ad536d627a872a9a5315142a385431a5136ce8ef91fd084241e234ad4e90d2908be2b0822f02f1365616e82b69aeb0e7c3fe4d738a06311a69acd3509fa140c6704d5b8f9a0a4c9dd4d4b8aba160a6a4c067183534d667884f519cd301e0d481eb27c659625d7c36306aa0b4a5a9c57d03392c1e1b9837715d52b962a29608956f0e3c0aa92672b120db24f4d24d079925c633f84952c292366634850318c1232e1bb96192c11208e95b8377110120161d494e68fff1a742bb806d08f212640474773a1ae208c7ff475f998a140c66647178ac20e7c95845a5859e1bac2d24705925a161a32fc37306ee301a2d2cd112b05146e2ae84d4887b006cab34301a55615dc180866f21a50c06573961706a22032179c7010b49058604a8bee8203179c93e4095887a040404a83b32b3602540b081550ab252b4a5785ef0f9a0e5c1d992670dd615dc3e6925d26910406080843c85df0ddc91f4101820202541d9959a820304046c88094857317dc391425b84b65a8c70a425b8dfe096a0dec03713d104060de819b07aa02543e68161071205541d992670502040415c81bd0e2e0bbc32f8689100a186417983010a361d74382863f26c61dcc22287cd0d464ab47dc47058e4a5a1228dc2b9037a1a2417983010a3618fc9b185170ee50c060de83008cb71244233451b837a1a2417985170cb50bbe0b080950e2e0a0408082b9037a0bbc32f86890c320bcc28d851d0e0a07cc10186490b72179c2f588050f9a))) (q (ReplayFast.packedGroup 6 0x242c2eb87cf0f9a4b9c31586b30eee3ba4937895f1f35242e4b5831112153b960fc8ea903f63e5c716805f1f1e50dc76686191f3a3e3c0fc8ea903f63e5c71686050f9e1f2c8c38fa11dca06ec11e82b91f361ddc9de51878c0a175477186291f221ad422d8f9a9dcb45bc7c783590f960d9ca6a8f0f006654547ca87970b4938b62108f8e8c4f07e416a8ea91ee2017c79881fb1f2e4e7c45e88f90622258c3138e2d081a10b4a408f8c9c5b3c6c7d094d528923c3a313c1fb05aa3e5c7b88f31273e22dc94b81f91d5208f411d8f9b1db6189c7c68dc30e5a45824afc6b51f39189e01885d329d50b560fd81f905aa38b43138f7d00be4d1445e831112be25a67e080371ab202124afc1fb1efa4d1445e83110e5a1f3c3e585f91d9a257c8b7829f135e1ddc3be87212021257e0fd8f7d00be08ec770803100fe039c0768efb1fe211dc30f462785aa0d9c1b0830912be189c77489691e5a3e0417086b5197525a63138ee90d121e043008e2d0e5a017c9a288bd11f20c444b1919712d2242c7e2496983f6187c76646278f02180471686b3050625a43168627086610b42e98ee51f923ed43728fcc9f93461c8b74ee59ef23dcc22d8f8092d31e044b1896912d623e47ba8311268a3cb402e82e10646242c14f916f1ee5257e16a8e2d06ce0d841848ee512be3e0c3698f8a92bf257c02f9265081a10b47e45187853e26ba772c95f1dd2461c2e98ee51f01461e3c086010c4e258c47c919f268a461a8cfd19f00be44c28cfcf2d05c232ea4afc7810c021acc7748ee51f023cb42e991870c56258c984895f1eed461e2108f769dd31f443e58ee89dcb017c04488f912c622f418887810c0226bc14f91872262021400393bd0ba200bc0e5823d04763b928c3c05f011222f4188890b081a3f2621091869c5b07ec0fc8ea71d463ac471689609d8b1f443e586b30d6a3b14774c23d2911370e2069480921710b49d042d583f60d9c1b0830903f2370c76682d51ab2242c717c421085a3ec2485c1f91c5a3ac216ac4ef0f9e1f3448582d51d823a9c7658ead05ba1db42eb877703a90b5648582d51c5d242e3e787cd1e723d0479a8f331b2a1dd43b684c90eee10249da890a85ab0b7416a895d27523f6216ac7cf0f9a22ec45e82d506224e8c04284c9006e1dd47e44e2f8f9e1f347be8f771f0e3dcc3b685d7006e1ddc92b4dc383f213bc0fd836706c20c243e685fd1b863df47538f2d1eee3e1c21086191f0638bc4318311261225ac204936d26f213247bd8f850f2e1dba717c421000e021476c8037006608ec7b98f0b29aa3e142ea8dc5a5d611747bc4dc38bfa07e427781fb1b8618648098ecb1e823f8c21093a9117a23e41888963000e02149bc8ee9006640ac11d94d51e45370e2fe81f909de07ec1b3836106121f3430f8dc305ba3a8c79c8f35084238bc3b794371b8938be79a84210b6617f43e787cb09921d5c204890d12d64de43908f3e9b8717f40fd81f9058222ec45e82d5062224346e184c91c5e3f6479a8eb1274610342169187a9023ec2717c1f908121034716842129023562716c40d03f23b0420994811d59370e2fe82c111f2258c45d8f750b6607ec0fc87d10f961f343b787771c5e370c124827504fa1a1c71691871d823b1c76291978ba61ad43134e2d8bfa07e47168ec1277a3b12716c5b30bfa496471683229c5f17f40fc8fd91c5e4de47f587931fc138be758843520be3f526e1c7cd0ede1ddc2fe82c111f2258c45e831111763dd416a85b303f607e46e28dc30d660a0c71791871d82242c20c86271d5a3ad42e9845b1d89461e0fc84210646356414f916e9c5f07e43168ec106460214716c29f005e072a6e2cea31e7210849bc8f490f263cfa6e1cdc3081a4d026e1c7cd0ede1ddc3e58dc31b8a3b1c807842127460c9471294951c4d37163e6876f1b8a38bc8c38e269b8b1f343b7868f1c42461c7164dc38f9a1dbc6e18dc5230f13348c3879d1ffa108475e5187a02a108476951739f9a105476951619ee23cc47c789611f4944768838ebd1faa10547de5107a20e3ab420f8fb0a20f10442158eb0a207440c7de84251fdd440e214842f1f6943967d58781206143763bf878b1f4942b68568413083a3ef2856cfd508523ec282fc79d1fd540f628784e69f8f3e3c0358f709da31e043bf8f949d9b1f443e781a907ce17e42e74d958c0618147bb4d599fb23f0420a8ec09277175c2ea8fc6921f0e2caa9490b8bae104c9b948b18c0a18aa444c6051ab121ae1d085452a451e8e2818543276d16ae1ce83cb06820962231c68f11c10b6624580c905b10c9e1cf856122590b6e1c0866103bd0b662b085451fe504561c8855126a9034e47888f70163224c920892d015f43748b140ab8636526a038c7a3121641da005c79b0f42002c03882030f464712038c79b0f42002c038842b0822080c83b407184061e8c8f7400b80161e843cd82031b29002e101879b0f421e54055845d20be002c057803100e2034c45b407180161e6c3d0845d015e1ddc3ca863d015607cc018807100be417c206943b2902015449d80b10552178c22c82b7115e22c416e8987062201fc07381150492074c23185ab285a47ba08ac2d9083e243c08a90e485b344f4874811582fa3762069d2c308b207ec49d40b1a20e107c88140afa16e107c8564071a316) (q (ReplayFast.packedGroup 6 0x56ca717c3e71f963f342c6925c9b8b0f9c218841f237d370e24f95729b2f002c324405b80b603ac2198082980f0174a4349698bb218a24afc3810cc215143ed43f380860fca487c551121d24ee3ab84e6921713347a44905a6da3cc2436c7870bee400a41dc5370a76139c7538ecb1d623af416f84cb1c3d1e1676890dd2009189e1c188811dbd00be2ce802e8bf31aec35b900e84c71b9413145f78f0a1e2c7d045dd8f6a20f22ccc3ab0a8a385a22ec26908f50fbe1ed883c85ab1904ab9402f8f6a00ba161c7cf0f9a187417c876c84c71f2c3e683d90b3e210211ec7d10f9a098cb37423b87b621020fbd0150ef240ba0f5c5990f961f343d886df1075072e0e58eb11fa210c47ea41cb83963ad420b8ebc8397106c20f8fee821738bc75884131d5902169928eb508423f4203fc07f010a3f542078fee810b108c2088fd080ff3ec47da84171f79001e0f58006809f1f3c3e6861d060e1dd2003c1f7000d010675a842f1d7900be1ec9358800f189c00381fb1efa021416a81f9005e01048099345117a0c4402f896903f6001c04282d50c4e3df4017804120264d1445e831100be3b3430f804f04763b84018807f01da039c7f884771df5013e80987771f9101067ec8041083e072a020c04f1f823b3430c900f008206a43e883e71fb21d5ca97805f047a29e477d807301f6042a11ed44b1e31013e0fc83eb006e356416187971ffa508c4329297047a40342ee804e847b08f4a6a83ef1e310b0e0fc83eb1ab240442f0804e85734dc477041cb9ffa1e7480a404f806e4c3c482886d2845010602f81f90f9e1f342d985f7038617e40e090111f8200dc7ec8d590c22010416082d70eea132427082c31ff9010645b929700824d7478c402f83f6001c0178ecd1efa07e47ec8d59057200ce3e787cd0ed61db426482d7080d00be042800703f63df416a87cd0b8216cc15c86191fb2403c017876f05ae00cc77094771fe24b84206841f288e3ff2019d00f1fb207e4027823b039600cc77d8a790836356422e8ff08067013c1b081a900e6025c9398c0704f642c4249819a805f13242708ffd083e0b0c53c802f006e00c40198efb1f823b8478c8073047648149b242b9800e07ec7be80850c4e14dc1b083670616404c16f934511763dd415c90150dca21a6369847885731f3c3e587cd1dd24034434877d202a404441e940f057121a63e587cd1c7238ec3308d97202a0a0441e445b8b3e3fba203d2d92675021600381f903f63b0202bc4e10ed5001e31382d503f2001c02b8ea71d5a3ac42eb860503f201ac20991311d9602142d492e726f23af47628ec91da613849c68ec6810b104c035943680af001c02b808500c24ee42108603087e101c316443f88420184a1b4085800e02147d84407a77a1acc7748fc4810b015c2eb842d010a4a5c4b28d950c5502162eb803729d5015e003862705aa1f3c3e587770f161e043c38e370f9e1f2c3e6893b200640ac8178f8509c2101c02f90271fc24bac7fb86e51e75001e313800700ae10fc042845b0f161e1c801445b8c4e001c02b843f010a116c210890b12be00c46e185d30baa406c43494229b8700c492b495f9b86174c2ea895e9b87189c0038057087e116c4858421271222c2485c0611d9a3dec48580311db208eca6a8f850baa25fc4b1930923063e1c30c8dc51f05242e4859257047a1754a6a8f8488b71084030845b1ef63c2c3c580332892242c434c3111dd225ac359862c88b710840308ecd08b64f3c21080331dae3c5c78a8465285e3c7479185d30c323b8c78f445b9dba117476b40858842018476685fd0bf218840fc87cf0f965204390872908aa127c3bb829f03760b2422e845b1dae242c042925910d209247ba888d0511242e7c085d324ad10fe0038057084201842fc86270f9e1f2c485843f1f0a1c843d48f8a887f3b342fe843e9217015c0038ecd0bf2189c16a87cf0f96242c30c8dc30f2e1c826e1c35906ce370c761916f04763b5c76ec421283d3b5e01880331dad370e2108ecd0bfa03eca40843b1b863fd47fb8a790baa1e1c77c80731169370e210938312c64de481386b928ee3bdc4afcee708ca406a485c00700ae108476685fd0c4e242c4af902b27124de24afc5f90f9e1f2c39087a92061242e21093b080af001c2fc81f90c4e1f3c3e58ea700ae242c39087a91da5242e76681f91d921754a40806b081a10ec8988eb51d963b8c30c8ec680af07e47668ebd083a1e2ca178ecb0c323b1c7629390800f07e475880071fba3ba436d8fea800f174c313890b1d9a17f416a8f7700be257c7f186191fbe370c4b1896b11f20c44160943f05ae3bd40398ee51faa10d49f380071e263b7411d809700ad3b963e684e120be1dba6e1cdc31ded257e3c0939d2689242e76686b31dd23ddc7ee805f0ba61ad47ef86191fc6370c89846279f1e189c0fd8f968c4f189c7c68ecd03f23aa47b8805f0842242ca1b895e9c5b00c4076808292bf3bdc7cd8ee90db63eaa485c5fd0d663ba47cd86b50d763e747d58f910c323e9448594372779242e3e587cd0eee3cec76846279ee23e3c0fd8f970bae07e475484150c22017c98b81f91d523ebc7ca87cb0f9a1acc7748f9b0d763eac7c8859910761ddc9dc42d583f20d841b3830903f60b547548f711f2e3cc402f86050c4e3e947168ee51f1a) (ReplayFast.packedGroup 6 0xffc84386e907ba1fbc3a3898b1326261445f870f01120aa482981ed20950f762dc85c1081a0f9c74c907f0c920ccc3de9071000a421c26890850dd20fb43bb8ab10bc20ffc3ff84830cea163488e89bd17062df45c883dd171621042a2857f129248dcb12827b16010f761ee83e90fa61554384853f130611cc424868b21050fb61f380710816421455884bf207612f425983ed081a16e42e083e71d3241fc32487770bc2001483883ff0ffe120c75b8ebb0b1a171c1ee87b30f362c8c84386e909a224fc88d8949122e26fc14f88dd2096068422c864d115209d442486b10c9e420a46ed07103da2374829464d8b720f740d08459115222bc42489870c9e1934385908321021f4c93e49bf80560064090493fa10e00ac00c8bbf0e862cdc09081f303f646bc971440b9562421425f83e70cea447481d802b003215dc92e8557023900161f3911d1d7219d48428ed716ee00142bb925d0aaa155c5d3807f1511001655884b30b1a2e5c2a18b9d137e16e42e0840d07ce3a6483f86490bc21ffc24190711d6e3aec1ee8bab0abe002c88d90871292253c30686e9122e216c002864f0c9a1af2002d409127e2424472800508153b5e75c83e71d3241fc2dc85c1081a19241f485711dad3ae655884111d7241d276bc00b09cd3ae655884b7896e292a757d32b172e13dc5be4eab822601c2717c3e926ed2ac61f3906520c21074833820103e607ec8278ab120891fc62bb87f093fb02544fe4ab187ce415c20685b90b824194830841d20ce19243bb80710016044c835904711bb0b7c46e458d87ce44745588dc51c5e104420f8eab0b1938e68308e37885241ca717cab11b8a0f9c88e8e2f1d5e1632717cab11b8a0f9c88e950f0b192fee5018a0d0cc22762558c3e7223a19d43ff858d87d216323ffc3e70ffe4194838840f20f11ffe1f387ff0836109c8e047ff87ce471c20a91de8ceb0f9ca878eb88b2b122c4e6458f92be29da2c5cbcb09162832284c54f0ce902be2b5847880ff02bc0d3858f07d201fc5e2859d0b16164c2078fe71fd614fa03fc58f07ce01fc2848bfb0906167c55884111fcd01fe2c783e700fe120c2cf845b08223faa284c3e707d21ffc284858d8b2a163429f458f87ce0fa471784831c6e14242cb858f00fe2fec29f4e3787ce16742c585931f9a3f2c92e495792ae11620d3c3e7034e38e471b80af1dae108c6e2842f0406470a76bcdc507ce46fc214820323c138de0578dc507ce105c208841d040647226e2cdc507ce38da71cc0af081a17042dc8e391dba109c20784251df23c7483b8ed720e53c7620688d09df338e40578edd084a103c2139071040647a276ec1a71dba295a77ac42d2cb53b761f38edd0b0d38e60d380af081a17042dc83e71c72471c8df91cf11a2418c2108ed7239138e6057840d07ce38e477a91c3086623448304ef587ce38e48e091c51dea02ba71cc0af07ce106c20c8e3920da080c8ec4e39815e106420d840d07ce38e446890669c7302bc71c8ef5881a17042dc8ed78f621b843244e398832106c1f390650406474271bce3720c2105c8314e37884610448374dc588563712591c3e720b24a8c82d87b120b92af62ad858491a3008400c808e834f2af452541a5834a069c4684abd890602bc55e85010b0e252c9208383182249c49d5924122c61be44499661021228cc53189c9066e54d416881bb14490b661d482d8957b49c459140af815e2af452b4bc58b3616742c585931ff23fec92e4abd9c722912558cfed0b3e401a22dc45b2011128e1f384a30c8a11323f8c3e92a2d02be3f880af1562161c71b8a4a956329141f3894b112649049598edf013e1964aa347f19dea1fc40578e2f148a0f9c1f491cf237e2ac476b91c7089a1e6c8e684cb26ee2e5a558c0af07ce473c3f88e2f148a15340ae8ab11dba1612558c55d0abe2ac42878bab103e0672558c3e70c8e11323f8c0af1c5e0e0c2a68a571dea2f1495988931136252c4d585870b0a13cc2ad85610aba2af46088ab11df21fc255ecabd17423be623d817d29c52f1605783e71dea473c1c1854d013e3be423593e50cb21a24364924317893be604f80af1dea38bc1f391cf0fa616e42e5846b27ca1c8432c86890d92472c76f88450dfa269c1ec8b8310b6464c3c386bc9deb12445224e2f9dea167c2ca8e2e9deb0f9c8e78fb51f661ffa774c1092cc13b962ce91ce9c73127471c40af815e291276bc51114ad02be057848307ce3b5a057c94b1dca02bc27984830a9a295c2c185610abe287c53790490d3a297424589c893f327e42c14ee787420f22772c4831c7102be057848314ae38e62a78e38964727f401e8b228fff163c2cb925c815f120c1f387ff015e3b764a58ed7912649049598edf013e196423547ff89060f9c226844f0ab615842af89f91dae190476e848300321ffc23d4edda9c63ee40a08ac69daf156c4fc856109063b5ca7189d302fa11ea76bc48b14b927e62af855d0ab6120c5d584790d3a2e7424589f8815f15342c180af1da3294427a8a4a970f298c27e8a508fe32ddc27e8b86815f15342c1848307d202bc71c852d09ce1fc4766ca4b0a06298a3f8c75314dd02be52587f10706224c92080ae8fe3120c4d883e926ee1fc44254ec58df20424ad94e3b8f9a15b492e4e3987ce19d42348659013e427a71bc4b70972)))) (q (q (ReplayFast.packedGroup 6 0x15dc3e6857d2bf60652747c81f03353a162a38375064d39862a28377064d38e62418bd093f327e42c34e2f874a04bcb3c4dc590261f3492e835f06ae20343cb87e89b2f01fc5474bd58a8e150c5434bd18aee0084013931f08f11e768aa879d2ab52efe5df8a03090e2daa5dfc48b090a27ba2cac595151d2e9e1f38ba72966104c5dcc42120c52ed63d887a125792eae4099016974f0f9c8df8ef523c12e863e685772bf52e7688f83c8972f1dccadd4b91a02e533236fc5410dbd2c8e0ab8b2296fb0f0c5a94a93952601fc5e84b69877e5292539cb6914e52dde33d94ac96df01fc4e64b6980fe2b0259bc287295a295c4bb8a2d14ba27242458659166d2d6e91d92ce966f156c85f857714dd2cc638d882b295d2c8e3e6967e960319f49d64ac78cf64eb2558c5550dbd2a261a895ba93fb52d48c684c4937f1f34a2f49bd824209ba4c3c3a1130d264e1cb817292830e144a0498ba9da08124c4c1d9293a1e84102498786e2586cb164985908602524c1c377243d22061be888124f125de3e581550ab249724abd25f02c525061498329059d24fe1498329111b0ebc18447f1867206ec168476da52a161a3a4c3ab23790fce1f9925d06ae1fa40aa84bf943212f603f8a68896f2e2c03f8a8687e712dc1f38fcd000e0d643e587cd06ce170401580190b960fcc25f8f27023a048416684bd06721dac28b90310e921bf45ec8735174d1d263e685cb0b821dac8188feb005600845d084d31e9206340a344bd87e600ac00c83e71f9a12fc79381210fe213241ac800706ce0fcc015801907ce3f3425f8f2702420b3425e84b709e63fac3a4840d0a1622345da876d2062183449f8909267654147c581f51da524fe1f38fcd000e3db446ed29727e51db63e68bd50abe1f2c5e885c10b961db41948b5b06ee3982446c50b06b2001c1b3802b00320f9c7e684bf1e4e048416684bd09e61f2c3e685c10b961bf45dc8bd9111a1cb43b6832916c20e8470b488d8f961f345ec8359000e0d9c16690310e6e0cac5a047498f961ffc5b886fd16dd0fce1f38fcd0bc21d241f98849881a1ffa1f9c3e71f9a001c7b68043286a0fca3ffcfeb07ce008400c808f22e51fc6003835906ce0ce41664749800e3db40158019053e0ab43a2c1211e4d12de1f38fcd096e40221f4c3e9205a40bc29f470b9296490493c46659da2160a326c72d1c5d15fe332857e89471934251870a8dbf0f9ca4f464d8e161b7c371864d0e161b7c2b580af0d9a1682326c0050c991c2e36f83e70e16125c101844e8e1f01fc54d470b8ad61b7c00285c10b7219249c7881d106e20a43cd859f0b1a2dcc5a28b711c5e11ec0c6837716d2030c5558563247d1c262a8856d102e1682382c1550aa638ea36fc3e70cea125c2264675800a2912326c5510aa616365b8807f1505134693692b689672b1c0648b12880315a427443ed950201fc5b041ed89a64262002c019081a008404783ed07ce00141ee840103d90c8638289a883db19341f3800507ba16e42e0840d0c921ddc33a87090966044c3cd83210fde1b7c40981ed0fe213441f684830b1a0b445258a3314d229442a492790aba423236fc4d1000a0f9c38591ed23d64614374934505be183c36f470b882a47548e991810c1a1ba49a282df0dbf250445d458d937e1fbc38484d1000a00ac01083e72b3e163420a91d523a6455c30686e9006a116445489890e8a1d1c26982d7029644822c6c9bf09a20f9c002950f0056008400c91ed023a0e3c6ad814b0dbe0b8451c432187ce00141ee85b90b82103432484b30f36044c33a87090eee13442c68749006e10548f691eb0bc21ba4190918503da1c3c8ad4321a3d61ba49a282df12ee22dc45d9101130a3dd44df829f0e160c843e983c310811d261f3800507ba16e42e0840d0c921e6c089870909a200ac0108019238247548e987ff22ae07b48c0874912ee132426990fd2242052c0a383b725c604823ffc4d107ce00141ee85b90b821034324879b23aa044c8e986e90e121ddc2c680350e1f1164154870f115e1f4c7ba888d10811ece49384c28e1f00d422c85e3055222bc4c3870a8ceb16e41f3800507ba170420686748dbf134400283e7224e1054890464d8b720f9c00283dd0b82103432486df0c9a1c26268800507ce466c20a91948dbf13441f3800507ba163420685c10dbe105438491d503e607ec8c09157268a00d445b92c308b2474c08989fc8e1300142dc85c107ce0f742068d968dbf16e41f3800507ba1704206864900160f9c00283dd0b82103426886df1d5647aa36fc4d123da00141f391c1006e0f740f981fb230a456c4ab934489a30f9c00283dd0b1a10342e085b909a219240058e2f1d5d19d6324864d8f6601c2268c3e7000a0fb41ee84018dbe01c21eece85083e10d421591c2800b0fb400284b30dbe10041ee44b387ce01c2205c5730a7d10061f38e3907ff104420e906687db37143ff43dd87ce3a3a002c40d0b820f9c00283dd1d323aac83f43dd87ce00142e0840d156210442148eab20e500162c6800509923abc002840d0b8216e401083e71d3241fc32483ed07ba0b5c038800b0f662c8c843874305be2e4482982f725710f761f68b310b72170420683e71d3241fc324800b0b72170420683e71d3241fc324833320b60fb43bb8ab1210a178400290710802) (q (ReplayFast.packedGroup 6 0x53e43244021804e0a8c010943285470f9c23484b708d5009e151808100320f9c01380c127c90a8e0cb95fb0ab60f9c0b78659148a0014279882f015e295c22e848711a20a8a22ec9d908ba2832151c3e7174e1b5c15144458abe531a0cbc081032e42c21f6c6451b85065e3e587cd015e12540cb800514ae07ae241849115b22dc45b9855f05b62daa0cbc5370a6217041f684a3088a07ac37194ed032d128e25180c307da120c27985310f9602bc52b83e7097a14242a0846f1fba3f14806809f082612ca2a0c5c70b721b74343450989220fb225ec4a307da030c24184f30a621f2c0578a5707ce1964237809f097a127ca618bfa897b23441f385310cb211bc04f84a307da030c24184f3015e295c08584b3a98627ba251c5370102120222ec54507020fce42b87da87db020485843e9883210cc83040af81020fb4057419787e60fa2040c081032e295c25086cb0a110fb62cd84a285ab13cc00282d514890a8e8e791e7082a41f20cbc08107ce065c15186cb02dd065e040819715621b445c84197897a0204a36870f032e1a2454b854511c20e841d58a8104fe29ea151c4950101069e83686bd20ed065e04083e709062ac40cb846702de0204a36870f0a82120c0408689034e0fb45b7848700fe2a0c16a86a109e60a8a1f6c541034e02043448a9300fe2a1c28186a105471d2453d41a7890602043448a0d17161a842438b0f16e20eac8de84f30a060b545494197832e0204363867f0cb2120c558946d0d120f9c0d38bd9142615142438b73089a1a8427984b31009069e04081a7136e22941518ac1141a09843508b0e8547069c4db88a51362490404085450fb60e0454f89d904c21a8456641a78abe020434494730fee0eac3508aa2832f120c1f380811562196433f8197034e155c234809f031651b41f682a317b22bb43508b0f16c20e84aeb42a38a8a0a8c3ed43ed89060f9c0408ab10cb219fc0cb81a70aae11a404f818b28da267c4d39237118a0fb45798b672956552c58943ed81021a242af87f707420eac3508afa85470ddc1c08ad6834f0204a36868915362a5c53b855f0a8a0e0435087db14f6267c1d591b2832f0204363867f09062ac42be81a7010251b45ec8aed0abe120c1f3819716e2113427994c71419065e2438a0c810302040cb82a30aaa2c8c71c42a388ba295c0cb82a300fe162a151c45d14ae065c04087cd07da15ec15143ed810238e40cb42a3abf616520cbc591032e2d040408afd0032009c151870507da03042c943ed8aa221241ab929885471e040cb82a316822bf42798a571742161c4aa885f129649042c783ed00320f9c01385550ef10fb61f68a7315da20061cf948e8f032d0404087cd15fa13cc2bd878114ae57ec2c3894b24822c8c2aa858f097a2a5a2c7cd9700fe163a3c0c0810a9e2c8a2c8c1971682020457e88010f02164478f47818f9a49740aa801907ce009c3bcc0c108dd065e57e80811682171c2dc8687096e065c74c8dc50ada295a0cbc0810f9a2bf40cb87052bf615cc28b419796822bf40cb8bc514ad065e0408b41096e2c8c15181968d7b104c84544b78b8e16e475d42a397422d045e882a317420652151c08115fa2d045d084b70d7a0e2c15146bda42e3c7c2c9c5930b8e16e434383e708dd12de5d0808110322a3c0408b411742209440c881f0b72172c39085c70d0e295c3fd8afd09e61a2425b85871296224c35e8bfb0ef219846ac477995da505454b46bd810e161c549894f10b61af43c0877907b246c2547ca8f00fe2f2a6acc07f14ed2f4657e8bc58b363b425a0cb4117432e840404b458ac216025a0cafd178a59f2555c39d079521262a88e3a8fff206480b445d81022bf42cd8bd10b262c8a040ca5d0b82171c358808108ba27242e085c70d62020476e8afd09e61a241f38a57091621243ff816f0cb225eea7485869093122c2af8aab29920f9c2ab8469013e05bc32c8ef910922a7c4bd88c320a20d1c19f822c95570f9c7688587129248dca398ed714e521261f38eb902dd1ffe1f38ed11dae1c3a22ec56b08b916361d691bc88e70e44994408195fa166c2398afd0ffe163420688d1010257ec52b848309e61a242c38949246e1c3c2af93ef0fee0e641d38a732c9e14540a08eab168102062068afd0b8216e41f3855524ba5434a8580811d7d16363ff8a5708e6120c57e84f3092257ec2c685870aaa252492e815715551ffe52b84730b82171c35886890f961ffc4208849168a06723ffca5707b61f2c3ff8849092216323ffc4910ffe2d12085c10b1ab12aae5b993ef15552bf62518f3b033a3cec78e800515fa12445414afd9e3a001403f8afd09222dc257ec4a314ae151c78e80050f9615547ce8819164611cc23b86af0922497457e89ef1556032477f4f9d8aaa1f2c78e84830946295c002868908e6124492e8b7302ae23841d68aaa8e1f1c3c5ec4f3b9e3a128c52b80050d12171c2e08f3b0d6211cc5a2c977090612445b58b7116e615142af88e105b60e8456c827716893cee3e68f1d08e657ea78fce9914ad3c761f38675089e080c2264ef987ce155c05f84689dbb15e4071847a9daf1a147074ed18b8e16e41f3921708d211ac75dc5550d0d3ae632c86c09d333a645918555097e3a643e6857b2bf53ade1bb92ee9d5f0c5c1b896af24413aae03f8a189d33) (ReplayFast.packedGroup 6 0x25ac0dc865d12d20a7c81286b3255d1de63e587cd1cd21cdc71247458f9e1f2c2f787208e1f07bc00547058eee1c92368ced30ccb07fc00540ef8402002e0038f6d0016405436880ef0cca3b4c7cc8fea80171b440778fab000e3db43328ed306b20d9c382900900161c3c81782cd0f7a0aa4702841f1fd51c3e002800b2062199476987052012001c7b680350fa21f3c2f4870f0b9e185c7f594f51f151c3e00590310cca3b4c7d5870520121b4407780071eda06ac7c582df135e2cbc153842b1e4e144c7e6400b800a1b447d580071eda1f443e7835906ce185436b863d0f2a002c2e7902f059a0aa458c47058da21c1481887a10dad1c160028fab000e3db43328ed3006a1f441b3853b0e0a1eb48178459115223e49a28f8b03564b5a382c0051f561c1436880ef0cca001c3e887cf06b20d9c36f82cd1c0a37cc59382df1f16185c2e78feb0bd645ca077cfab0eee03bc36b90310efa1b7c81740ef8eee3eac3e587cd202a1e1c87280ef205d1b467f5870f0da207cc80a46d18e1e3eac0038f6d0cca3b4c01a87cf0a6e0d843e683670a7610842ec87451e920c346038f9910ca1ddc961927f0da206e23a2c0071eda1994769870f060e43947cc470f85ae3eac0038f6d0cca3b4c01a83610f9a0d9c7c5830b06123fac8d288b7117a4b0c18884591f8640bc80486d109c206e499985d92029015e3e783610f9a0d9c18583090c2a015a36fc7cf0f961b7a382c0071eda1f3c3e5829f055240bc3d687108dbf17a439046dd8efa0b7c6f946d78f9e1f34b2446d1800e3db43e5829f055240bc3cb87248ceb18643e787cd24de1dd42648409083a002c80a46658cea080c80a81f11f1619947d580071eda510c79392f7115223e49d48f492606012c7e684131fd519d6101901503e23e2c3328fab000e3db41ac8367003a00440378feb1e92104c4ae8fcd116e491c96182cd25ee1d12332c6650cea080c80a46759f56001c7b685d90c0a19d4804878b0c5625944b192c311f24bdc9d48f27265e3d2233ac605000e3db42ec8fab0f9e0d643e587cd06ce19d479382cb25ee22a496188f912ca4ea49bc88b11e9240bc3bb90e509c24d8c35ec5b30ed519d67d5804726063d249a08fea8ccb07c47c5464d8c2a00ca2eed49124d6381a2e5c39f06ea151c2e3d4ff02c917068cc923d04c116e6245912c8b2b0ecca89459386c60d5416545918be211a22a0c7cb0f9a1ec441e44b38f961f342ee43e79c9a332216ac015270907ae80b87a922a102be1ba80aa80331cd49444005800a02bc52b40058a82286400c89c9000a120c24582d514b9001625981eb0afa00141f38e711d32446453743e786ee0dc459441eb803213cc2c889c91d9a3a64537855f09660e3c0f58559158e1fb432c8a5d09160f9c2c2854314950f9e245855f1292253c4aa923710b6217c94486c5079a1cb4310952683d712cc00c8ecd1d3229bc0f584f314d239c432383e7089a120ca954005800a38a44bb45918032164476686f9096600642798e990e3629a45378e710abe58244cf89a9246e24b4944864d0cc916462dc85cb0b2225dc3944019800a28fc2a080191431008624590ea8033164c537859500321ddc2be80211c7229a47308a1e8b2b164c2be80050ab229bc591819a8b2700644358a6912ee16462bc857d000a066a00cc005147e006474c8a6e803300644e4458b8a864bba00cc3a10abe00645128373291e4bbc47b8543125a161c241848b1ce21b7c5c1401994c60e842af85410032162c3e58a2d0b2225244aa923710be4a241e58371143205544bb8a330ae213945288743147116469db85870a862a1c2418ef88b1f0e842af802b8a8a3ada00cc3a10abe15042c7858b003246f4977868f06e229f45808b24803300ac00c89bd17a9163e2bf858b9ce20e842af92ef06ee29a22bfc71b22a115062be800527551426245858685ab0b5476644b3800a28fa040c56d101101fe1ba8ee680430204a369155000a2114421857b12ed00162598005031627340ab807f141a1f2c2aa9676800b12cc4e98021140600140578a5707ce1504a5489cd00fe28343428e0f0ffe120c50983ad0a11150625989d30042280c00280af14ae0f9c0aa8557017e3be44df846f0906284c34283ad141a1514284c27708c6277a25fc82b202d0bc614682f0896712fc0c584b3004202042e385c10b72172c19784810aee142225fc0af032a055c2bc84bf0f96155492e415f875e057a284ca5d14de287cb1d8a2c897b0ca497144b78abe48aa259c2770009128e245845d8756118a151c57f10dd00861428005815e295c0108483000a0a8a1f6c81921bd0a8e0408a25143227242a394b7245a224c061894b157a12020f5c4f30ce9065e41587e682bf0ca4a3a4005800a25dc05782a30ae2145433a400582be02bc52b8021032e3a64afd8a57092207ac2b8851500090a8e248802082bf12540104027906a19043e04021944a020488983e708ce196423e80c308f215dc82480211096009c0578a5714ba20bc1f684f305462b042a2838102be27e2151c4f314de29a42a288da804f1acc76886b30546027c0578a570b8e16e41f3816f13921a1c24580270102212c23e8b870186530a013c0af105609ec59b4021948a00840028027015e295c2e385c10b720f9c7688bbf0aae0e240b78ba70d0e))) (q (ReplayFast.packedGroup 6 0x4a63e587cd00b60212085c0071ebe3e5c1ac83670216144c166901105523282085c0071ebe3e5c1ac83670596544478c40d59d823f6403080071ebe3f0408581bd1e320ae40038f5f0f961f3406a805b1fe10356a3c93311c59022601780d503e2001c7af8f971efa4c0c00a804700963c647e08867115223e498481292c5e0684809808900d63f620d0c4c909c23f647fe8411267504a67be82d7234a3f6206ac0071ebe00bc7cb835906ce3ce406a829f059a0b2c2898fc103e217940218f7d037222a447c895d1fb103560038f5f005e3e5c09482a71e32011c06a808e825300bc0f88f391f2e0d841b383091efa0b7464e41258f961f3402dc6e50b3e08ea020c04702e500be00582630016001c3e6802f008217642e982fb02523d8a020c1f5001607bc10081f7008200bc0d082f900be0b5c003805b024a25944b1896b25864c2418883d9049a521c7b4424d800e1f343cf876f09924cec7ab80352599049630287cb0f9a049202dc02f001607bc10081f7008207d417c86050f961f3402d8965024b18a409288b080b7093c126802f001607bc10081f7008207d417c860503464b0c02d9408849f0104521424d801607bc10081f7008200bc0fa81a105f20b941748605062a1f143e587cd0dd21ccc39e862b1cce39a44b187ab067623e474e90271c7e3dfc1268377262a0f1a02dc00b03de08040fb8041005e07d40d082f905ca0ba418a87c50f961f3402d8e6907ae38fc1bb83c711de23c4920824f1b4a09d41418dd51cca083c3468e9b11c5093e106865d2b5e238a02dc605000e1f1439b862b12c625ac47c83111efe1a441078ff51eca3a6c01a81b900fa016c1bc824e85f33de47c1843f00c23dda0d0c1f5005e0104005820103de07dc00387cb0f9a06847b28f8307ae1764302805f03aa0b043bb88f9107a258c3598968834307d401780410016001c3e587cd0bfe068402f840705820be447c80031ed2258c1eb86b90f3e3bdc41e86db1ec5068601785ff03ea01040f7800b000e1f4429887cb1e9a3de401a86b912d225944b592c3062201f402d821f087e016402e8f2d09663b640db81a11f0112ce0f78ef1008205f49eb935a887f001c7a680350bfe1ae44b48965258601f410f85d903720a7c4b583111d663b647ac94491e15101e2ff80070f9a017c16088f912c63c6c17c80031ece1ae40948ef71ec50be62ff82c111f2258c3e587cd0bb225a40ea81258d661ddc09241f583fe00bc005820103de07dc0038eb51d4e3b1c75285d91dc63ac20d0c6db0b221a1a017c20103ea080400580411fe207bc7be81f7201e00bc7fe80071ebe00d499a8efb034201cc7ec95151e71068602087cd05f2337c10087cd00823fc400581ef03ee403c0038f5f03423df4305805f006a4cd477d83d70f9620f43d590110bc61e7c80986e9080e3b8418a8333087e388471e82eb2a6e3ce40be8d5c887f017c0038f5f201e182c0d085f90d161a3c80681d308ca22dc7e083df2811101e0768e2d184a309c4f688650d16502217cc2011fe2002c0f781f7201e001c7af8f7d008200d499a8efb07ae14c436d82f926b20a0c13e846d0a624d6c0c6968685f3080400581ef03ee403c0038f5f1fe23df40208035266a3bec017879f20263ff429b853b066609f44ce8f3909d6133c66a404180160804017804085871fd447841f78a6e1f2c3e6853b07ae1b4c41e84b30eee1eac3cf81ff058609a404284e70512266c10f84ef05f207dc7ec8ffd13463ce20fbc0070a6e14c429d82fb03ee25944b192c32612519c7aa803526090bee00385d90baa3d9a17cceb11d963a9c4b08ea2858714dc23d41f7916218ac3008f86808301047f88ffd086207d60ff8ec0808307fc0208433086a3fba042c0851fe23b0420d8fd881df3de42178f7a8067012ca1d400b801603bc80a400b9fd6001c7b685d903ee402420e800b2062132c3bf840280170be48148feb03ee402420e800b0f9a07d41618f8b006616cc21f876f05ae0bec4858406887f3fac17c902903ee402420e80071eda180c00584c9267607fc21f80351da507d620e8603000e3db42ec87770f3218ac817896512c64b0c9848efd26da49247938f491e0203ec17d8073116a052c7c584c903ea541476942f99fd607dc804841d0c06002c3e785370f9a14ec2d88f8b0c3612d493f82f903ea1e643ba8ed3205e1324a8293b512fd12d600287cf0fa23fac0fb90090b623e2c99b841d0c42002c18a85370f9614ec81884e709961dfc72e8e5b0f721c7437c85f51bfe39547e684b5097232dc14683331c3d16c620e80071eda176403585b1206253f49da936e8b6301ac0038f6d083a180c2ec861900661ddc45881d512c60b5c984867483ef1b4400581f70f4a0b0c7c58feb0c06001c7b685d9006a108401985b30c3240a47718ffb087e5164a82443f800e3db43e887cb12122434961896b00fa25a410f86b30d6a1a1c81241f79fd619947698421000e3db401a90310c06176431083e103421f2c3e6870f1f1610fc9b9877703ee1de416b8745234a101c81288b7117e1cd439892c30b6239a432e807c8ef33fac21080071eda00d430185d90f9a1de43c387390f02541498593048f0f101c39a8e268f03087c31081f70eee10840038f6d006a180c2ec83e103421f2c39c87332a0a242448692c32812) (q (ReplayFast.packedGroup 6 0x2842f885cf0bfa187431584e70f7e258c72d8e671c0a4c242b181e101064db471184cb074e0bc2050c00706ce0d6401782cd00ae176401980ef00ce010c31080a11f363f7480d860326e60aa44b289631c0a4b0c98487bf03724db40008f3d0812132402740a1800e0d9c1ac802f059a015c2ec803301de019c04480430142020c0de860326e601544b2896312d64b0c9848311036e4db406a8edb1e6203ec9f840d585523f0c79f8ec900ee023a050c00706ce0d6401782cd00ae176401980ef0086188470287bf0e5a02840da8d8b25860a0c4b2823d26e618947ef40a18f9a010c70487cb1c0e002c3308e03106620d47008df50abe0e84ad5928880cf0224021803300ae00bc0038f5d1f2a17647ea80ef26e6259496192f71e2e144c8018459006a019a044c0430066015c01780891f7a001c7ae85d91faa03bc0894089808600cc02b802f001603542ec80ef01423ec49b9896b06223f0c04440a181de02847c786030bb23ebc9b990cd1d5225944b18f0f01d64c2448240ef8f9e14dc3e6853b0eee49fc3c240a18bb21f3c29b87cd0a761e2c05081f1024a3ebc7f088dd01dd04962ec8eb102274dcc46e896481df2594a7e8fe30f2649fa075c0fb008e07a206ac0070a6e14c429d8f531eaa3ebc0f88ea4811307c4756406783e23af2021c0570066019c0f8804280cf10d42108fd480873af420e8eb08067015c310802f000e0814005853100661b6c3728043271611b2021c00b006614dc879403380ae00bc005800706b21f2c3e68367006602242ec8043265e0b2c092878500ce3e1c7b88f0b0c024bdc961942512ca0f0c3158841092603ba033c043265e0224033860501aa43d407540d586ce010c997800706b20b2c04480670226035487a878b0c0a3c44214928526f504963c9872481ab1f3c3e587cd05ae0b7c06a8f2282271e2c2ec87cb0f9a4bdc15388af258650947ba896507860c8c458883d05be10743c98fe280cf001c1b383590f9a1f2c99782cb0f9e3e547bd8f1725ee22a447c806705ae0b7c80280d58f2649d2033cf7b234a3f52021c0890f961f340338f951ef63cdc9d488b7252e4b0c97b8f170a263ef402192fd00b63fba033c36106ce0c2404487cb0f9a019c7b88f2d0f16044c78585131ee610a41ed883d01aa32ca089c7cb0f9a4bdc1539425115e0f0c7ba883d064603563c981a080cf0d9c04480070f9e0d643e5860500ce3cc406a82cb1e1e03ac2fa87230f2604d47d240eb9e1e001c1b3835905961f2c7c68705219903563e587cd0a263e3421483db107a1e4c8b0406780ce035478285131e6616a4214804307e2259206ac78b0f961f3497b82a7284a22bc1e18f75107a0c8c3c982df1e81019e3c585d90f961f3416e80672752306c45b88bb085e4b0c7ba92f7064a0f0c42080d50a26124c78a40d58f961f3402d91028113001c1ac83671ea23d747a6878b01120b2c289932f1ea63cac2eb84291a9102260038f4d0c0a3d447ae878b01123cac9978f07219a43d47a940898c0a001c3e787cb05ba019c9bd8f530a2617d4783872327da1e4c2678f688067015c01780070a6e14c429d82fb00663d447ae8f4d10da03540de932f1e56019c0448c1a81ab001c7a88f4d10da035479582dd27a903560038f671eba0d9c1ac82cd0a6e14c429d932f1e0e12ec6fe8089883a3d52019c02f00ae00cc044932f037a03540758f8509763c2a06ac367265e06f40038359059a03546fe40eb80ae18140178033011217dc17d800706ce0d6416687c50f961f3406a88b11c12381c701896512c64b0c47c81b9036a00ec1c086610002074c0ea93bf04121a3c9a188c081ab43d485640899f2a02244368fd5287a43d47de4033805e0d841b3830900ae0bec310800b0f9e14dc3e587cd0a7613a41ed883d10821ddc3df87750b66186406a8033215903566ca862b12c623e498480eb02260354035845b25d64002089cf8f27523cd2075cf7b1eee03569b691691e5902267ca82a92005020e7f082a91f1d015e04482030112002c017808300ae3af475486e1000e1f3c1ac83610f960d9c0f980d51d9207d408982cb0c2a144c1859107107503560028ea71d7a001c7528ea90fa21f3c1ac836106ce1be43c482a9059a0354765879b0c2a381459385cf0bd6447206ac0050e5a0b7c1858b15025237ca02bc0071d4a3aa41ac83670f621b7c0f982cd1d923a9c02b82a901aa1b7476540838112002c370808307b61502041c089001600bc0f9800701063d740758007083e3d5a075c0071e9a3d4429b85310a763d54a17824d1ed1020e044800b005e07cc0e581f7006a0494131824f1f223e3c7b88fc72a2a3cc4a389449010638b478780eb1db63bcc1ed946a84c700d47ca90031faa3deca138458849f00d41278fe11eee11644559422849f00d40308fc310ca218c961930908b24dbc7c2902b049b1e6c32641f78112002c37087cb0f9a1e9c1f741cb80161f2c3e6805b039507d63d38710837b001c0de8f511ece0aac78341bd9e420aa41568f0e83430b847c341298c6a516a085c0071ed20a9c79140d58f361b5a044c007005e002c0448205000a001c7af8ec1006a3e5c3e887cf0356035479c805d0252301c4328863252e4b0c98484592022042c2e78fd90bfa4cfa085c0071ebe17d49f98fc081ab3e5c094810b01a9) (ReplayFast.packedGroup 6 0x28d20efc3810cc212140ef4787824e1e1a3d2c7f70d6e16123bfcb3f0cc22ce22a9c55316361bf459345538dfe1c1c5c2424b87620e2c933414b945e044450a40c78356007c01481af028e34bc0a54085818e0c543f3877f06ee1fa43d294e5142a154c0aa8017003e00a42e688ef0ad6092c28685110b361edc2588a41011e021429f424b84961e923f4c77f0fce031c18a87af07991dfe3bf8a648fcf031c1ea8a3a8f2b0c5c1e640c7818e005c014812084974e3c188881d14d5031e1258a2f0efe16ec2e683d307a2031c93387290379092e3bf8a65145e28ec12581750f4a1e543e28a6a8f2b0df40d4881d07ae1e543f38a34849728ec1be81a904961e943e28ac3103a0f5c3ca8aa50fcf23c4b4447c59be21ebe47887a191264904191424b94760df41cf824b0f420f2c477923b231e29aa3d0c1a9103a3644b5387ae84970e7c1be80c30f4220741eb8d91079623bc1cf815306fa1f1c0d58a35051a0c5c471917f049628a23d0c39f06fa0f2c4778a6b246e48ec0d591ff29e6049c396830f0f4206ac91d91ff024e48dca79872d061e51cc344856b0b3a167c9e6951f146a58fc52647b982ba064a3cad24111260df43ca47afa1aa430415390ce8f4b286c0c68a148f4328d418b82eb22fd1e5646b92508f1705d40c94787835606bc4464785873e0e8456147818666191c3df477f8efe144400b801f011e291c2dd943b005204842cd8a2f14821e040888a150a22005c00f808f1052170c0d581a9072e52bcaf387af13151e063c0878521fe109c87c4785882a106c87d4781a06e40d420790388eff20a49c74779893a16823b2c017004a405c060462fa22218bc8ad47639f56499a3a2cabf07762c3208dca2f062e28ea063c01700520554399811b0e8a28bc014801f02ae031c0a281ab03521d8c7b78f4f1e5e3c3417582ad1f463e7c3c98fa88ec706ac0d48763054e3ca416e8f4a8ec73c2416e8f028e8b28d4063c35f02ae06ac00f8029035e031a399c017005206bc0d4964c8e6305543e5839724cd1c462e181ab0b9a06bc184830f07721daa387c84325311c162b386648dbf297c51786ff14c91b6e36d95ba8dbb35d41e646d78ece0bda063c309018e0c2a368ca590cc2299235ac0a914411a960ec92e28d1b0ffc830468b8ae2308a33ac4f92cf519ae76a81788cd31f1c2a488e88ccb0e7c40392ce84330864a53464daaba11f409386892bb918ae027880c8c4b15741ac461b8e021312275c4ad027213aa2ffc023003a00122fcc7630eba010a2fbd175246601fa2f2c561259d178e05496952995175e1bb91f50795173e1cb85590d0a454405f953d28624a1a2d9c55f0a86215c93c44b98ea61c4c12184b88b6313d42538581124e13122d4c56d104a0ecc406454186ea255c03f44ef821241a225cc573101112d624b94528967125c384445b902e11661c887e8887f15b42a8880d009e203a160c54b022227f2121c6a90d46010a01ac03500be21541604237846e090c1b64409812a27ea203d5252795100e968937687e71064246932d28cd02b604980e7015a2212085c5bd065a0a4c2df85b302150fbeabc94b6809f186494c8651009d0f5e3aa94ee86b3150c2c1400f82f6598400792b28623159c188433b9122267c191432587ee02ec2344323a5663b7c18fc09f0cb242e2188c3ad247648dc8c787f701860c1e34494be85bf46b490e82df23150c06253855d09ad0bfe1b387cb06b2001c165872885f71dc46ad876a800b00146f442f9800a4f8a178c0051b810ba60028e1c8573001455b42ab800a557a131c0050601093e0029272849b0014b4b423d800a2b9a11dc00528c107de00293b283eb001435241f3800a0c7a0f8c005298107a6002900a83cf001499041d3800a59b206dc00501b50736002898e83970014afa41b9800a56720dbc00524a506d600293d883430014ad24135800a5802094c0050ec904960028fd682270014a78410b800a079a077c005280103ae002952e81ab0014a6d40a1800a537a044c0050cd1020e002866a80cf0014a694065800a4d1a02cc005266d015e00287ea809f00148684043800a173a016c005005900fe19692e2805f15142af83f28017002c01787cb0a6e1f3402d88690b3a08ea019c27b04fa2102017c00500ce022402180330356015c310802f000e1f443e785370a6214ec077803f1eaa180c0278083053e028430e85cf12e617440de937300aa258c984936d08123cac02c806505fe0c1c07d8eef2b3a4ad2050c53b000e14dc2988f55009e1f3c3e584e71cb61efc2fa8728810700cc033803f0a76001c29b85311eaa013c017805701de0224021862106b20d9c041872d09ce396c6ff93930f7d020e002803300ce00fc29d80070a6e14c47aa804f00ae00bc077804303561f443e78f690c3a173c2e88402809f001c26484cb099a3da40278f2a807f00140178057006603bc04480430356001c3e887cf06b214dc3e683670a76176404185f50a26173c16585fd0c3a18ac2738965258602847048dff0372078401f8def0e863c8a050c00500ae1764017803301de010c3e787d10356022404185f50b9e144c30e806701420354265840281ab3e3c1538f128143042c7d24083800a015c2ec802f006603bc0338089008606ac0e68621000e1f443e783590a6e1f341b3853b059a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf042a885bb0b9a19ecaf387e50e1b0e4439346a587420e7458842b18786064c31383c30aa21f2c2e681570ade0ac41ca828927a24e3c8b6853e856306b43e58157035e0db431383c30aa20ac2313c8310326189c0ab87cb0b92170c00b81ad035e0094060839506da254c0c194be8c4f20c40c98157102e20b43e585c90b8606b40d790b90fc20db41dd81830d6252fa1e0c1150109092e0ab87cb04950ac61a883bb25321a14144420f86560f020cfc82d2bcd03d62e485c304921ac42dd81ab033e06b42e681a910522d3c4e0958d166a2eec01e868f0f922c7c1b8828d062e0f2c47788f111ea48dc17695c711aa21fc42d96250e7a1d04107820917262b8c2fb86c10d8619642e987ed048e502437c87a90f56027c43282b1235245ec9f380f48bef120c42545538e620ec41cc85f70c4e154c52c462796aa2d8c231c48b08c517de2a1873107622d1c5bf85538ab20e7424585530a3e150c5c684b7217e26e432c885f249a0f2c1b88b1a8aa7122c1ce846314d513be1dd8a2887df2be44f28b55154e589c5b142f1890611fa169c5e501924982168c0c90db9052e0d5838707b60f447c58f8924cd04ae13e912d13aa122c574411d871a0cb4399400f802e00a4007812b023a0b440a5850d0dbe16ec2e687210b3a442a168ca1514ca1534007812b0a1a1a9418a85bb0b9a1c840148017023a0bc427982d114be208c37e839f07422654396879885a3153456d83ef13e104ae0078a1502560b4c532862709de06ac0d781a90e2217dc45a82d106a20c2c3b38a6a85a306a42fb82d115a22d0c2a9886916710b461ba839b29360b4438647118e2222de52f831b14691c460d581af035222d41a8965906161d9c45b866a8d4b16ec00b80290b9a06a408e953e89df299416984ef1429189e53282d3142a13bc532812b00fe285224dc09f25810b4e042812b0e660e340078a1514ca28842b488a90e2104ae0078a1505a602141968a65146a0e6c18a8375002e00a4386811d0df204aa169ca1505a613bc53242d3862a0b4c5328a1b14be0e7c4118a4685a7285418a8a650a9a27141f78a21071a189c3f58a6a825702140d781a905a60d440958085065a1a94419849a916f0e6c1d0878502822d0a3ccca150b76005c01485cd035e06a408e872114360b4c3cc8a6b10424af224dc56909361a9618a854d146a29ac1cd86a50c4d1e6618a838d14b2154c51045418a961502335c54d06ea0f2c16888ca8417152c917412b903a529203fc38d1169003e1058a1514ca153403f800f0fd6297c095831d145e0e34510866b0e232964a9989c48cd722ac5149231138904ae532820b142a01fc00787eb0a9a04ac36f838d14420fbc4e2412b93d2458a007c029003e051c1ba819f14be26ec5268a1b073e1594388879929ca208c335829f11de23c4095812d2476224c007471194be0c5418d871114691e662a683750f3226ac36f87d88f330dd442f94e514351a961c686a48aa727a44a144ef8aa6052cad942f1835e06a4a2a420b94ca01fc2b68a150b86005c01481af0352021440e940704160bc4277880d116e4dfc08e879905a522de50a807f103a15b4a03820b14ca0bc404287330f330e342a6883b0d4b2884a838a5889df0d44042881d0ada501c41d8733062a0dd400b8029035e06a408e8e8305a50bc603f881d151220740428017005206bc0d48733023a0b4c3cc916a841701fcb08807f077e17341e180850f9a16ec2e181af02ae0bc440e9155003e00a4105957f1f9d031e19586a480ff2994535807f010a031c18a8a150352153471a8df105a31be447884ef05a122d60d781a90ed70b3476282ca818f01fc0428a150b8606ac2e681af018e1cb43ba832d0e660d441c683090ed62f5c577854d07de283a3b5c029003e051c0428733071a28540d485f71746158c57581a9142a02142fb83a10e660e341a881ab002e06b4012876b01824284a22817d11de425491b87f90d1209441398b0c8ed702a450445f787420dd42a685f6818f01fc0428a15018e0e34532808514d6189e1d08626818f01fc04280c7142a29343b58a6507420dd42a683c911de48dc4398ad1245e278a3b5cbd716862bbc507839b11fe54d2313c375035e06a42a6870d2aa215022fbc70d21da1502063c1ab065a031a03fca1500fe297c2e685c30ed606ac2fb8315018f031c18745f794d60e8431385f71745189e53583a106ea06bc0d4854d0c4e1c342a086f90dfe042458e82d3071a2b7c1f789f48c4f0e842fb407f942a0dd40d781a900fe2f5c5a18bd3116e0e6c057870d11e21be437f88931656598408482d3071a2bbca9a8a0e80ff0e8445d807f11de23c491b8893116a45d45d18627063e4aca45dca5f06362cfc5998735292922de5a1831b17a522d65cf8873167922c652f8737146921a62b68868915f208495d48ab8ada5262454c8330935223618b888586ee550c3ec486d8a921bf427c899490d3208424d4867a52651423bfc77f15a11b463688a2090c706ac0d783b92d55215e2dd85cd06560ccc39147eb82ae1faa33ac12f0ce9215618888ee9093140c1ac483b873e0e6c55248098a8a160a402c817295d1e3e3c7899907991ffe1c7954c8feb151446547eb8f9a0efc933414b8296291a3f4c8ef2476286c535826114511f9e1ce92ee8f6f15644c9411b8236) (q (ReplayFast.packedGroup 6 0x1b3c15883c30512023c5838b0d25761a9458883cb0abe1b6c4778689236504ae36782b107860a240478b07073a0f2c477923702562bac95d8aef0abe4c9c36d412b811e2c1c36782b107860a240958253257629aa129c39d079623bc91b855f0fee1a246bb412b8412023c583839d079623bc46492370d9e0ac41e18289035606bc061818302fa094c12c868902561f248dc872d06261b6c59f82e505d63d0c47146db879623bc91b91b911e249042a28ae50b1e175c88c877b0cb2120c37386430c8a28142438b6c82570f0c14495bb073a023c5078bd70256151410085d70cb23502367c08f14a60b8e0c6800e856315f4133c3db05121b4c372904927fd099656485c1153904ae3e3808f160e06bc09581bd16222b0c8cc8209019223bc72582e3168506f62e685bb0b92170c19781878d3a57a20b8c5610cc904ae0c6812b0fd605b40b886db1fb504ae0aa8017003e00943528bbb0aae151446585d70df219640028b2b1fb605b40b381bd24cd00ce019812b030e060c1dd826482570e641a8808f04ce04ac50489d513ca273c4ed8a0f0f8e0ddc10483cb0562054c1dc88ef13c21b3c4f14267877a29aa095c399011e0a243a0877f160e0f2c47788c904ce2c445778ac30412032412c86890255099e3a082668eff2d8c133c69d025500ce0198a3a844715ac714412ba97215e409540338446061c019874104cb580c144422380661d04144808f160e0e641e588ef246e125409586890fee156c23d412ba97e066a019c08f160e0e641e588ef246e48ec3e485c90b7606ac0d4827d07760ed4343803315d62afc59f81530ace47740bc94f305ce0bac471914d044645e2019c26704ca0ed413e839906a200cc4ea82b113fe198445f4033811e1fbc09594bf04fa00cc04a412b84fa023c58383cb11e249042a2855f116604ac16d88d70efd1d8e1ed83d107a61d8a16dc48b05b523e62e485c30b76173424a8d910d3a15dc197847e91bb13d497748db871a356a46bc545079623bc91b88732232157c5cc848311a31fdc344884a856306bc0d482cd116a1be44e5815513e215241588e3507324d3450742b186ee0f2c4789241035e06a42a49279256e232c4f08a050df20ce415882cc919f06b40d48393048d22fe4f0924f140a02144fd88bd8a8a175a181c82b071608f217ec30305fa0db2083c299020d1d3e3a7829b061922ee2979171116f4ab44ce84e891630e5c8644865870227a43ed486386ea4bba11dc32d04750bfe3e782fe860313d41804237800e08da192c557064919d61d286748033157c00c43ff883e0ffa3fec4251de91fb63aa886282031b1c08044eb8aea13aa2ffc0150bfd12f61d784bc83430d740d043d7903a0f5a3f0c6732a911eae0038f6c854b0de41524221844a08823ccc25126a51d961d18fbe85c70e8c171473191ee233a1b4c3692ad108ee1da823a8e430e74aeb429586ca0a52126c3b90499072e2e181ca8ce30e04adf4135865a04d2335c3952bdd074e1dc81d283430dac0d0462b8ae617e440645538ae610fe1c583b307db206431583ec87df2054af343c58766207ca524305973a160a178c817087d0bb60d681af0f9a0ecc1b6408f811e2712158c1a9071e19ac50a424b86720212107c375073e158474283cb01d21ff207ac3ef060a2be2047c08f0f96092c1ca80f524ce0a04a8d40f587a20e64158824b072a17242e181ad0352083c1dd83b7030e060c07a83c50d620bc417682470cb2154a2c4c55f217d154e1588a2914d6157c85f8a5889df0dd42c442ed811e067410783bb076e0e641e282b105da03d42a984ee85db023c421867105d90f16141824a85db52b43b240f5811e2d3c01e8b1f06e22c1459a8317078a23bc14682b11776092c1ca81ad03520bb439b8bb301ea2c0433e88270eca091a07ac08f166a0ac45dd803d163e0a345a78371160a0c5c1e288ef05da1cdc5d9824b072a02542aa80f48c4f2c7c5a78bbb0c4e2ad21e0c3710b710ac612583950fd6023c15883b307810ac612583950fd6083a125c017004a092c060873107a21c841584741803e00943a04721802e009412580c102da579c398801f0da61c84132874183060392390c49508f90ac600b802504960304398808f132e0a22125c08f0f96092ca8d8721118e0ac40d681af06da0eec14447218496083a388c3730a864462125c08f04960f441e0c73103290ac61cb819c841f023c0cd419f8a8e48c2047c08f072e067c158808f0e620f0410783bb076a0ef445b83cd0e0b23bc91b87048e1b142c276470594d6286c45894f2841f023c0c6820f05620f0c04783970e620f042a896a70e0a205c1dc94ad116e28a450d80c921aa0cf433896708e0b023c398839914b229ac51496271435083e15883c3011e1cc41cb8551002e00a440287ed051209040c681730e0a083c0904705802e00a40d781a9059a0482313c3710e090ac604781911475023e31390170c4e1d941588711011e29fc390870d07822d643e582890e820e443f18b17217a1c045a347419dd6499c133873384ca52fa386c3c10aa216ec2e687e50e1a4a62390c0a9202e2b4a182c3a9154d023e38883d50e420f042e185bb002e007c24e8649011e0c12390c627035a1f2c1c581af0eca0f441b68539121e063c2a885a104f611a4b5393a71d3d0ac615887118c4e) (ReplayFast.packedGroup 6 0x2160d581ad0abe0e841e588ef01c648dc993827280ff2c1c24583270a862e2202fc1ab035a0ef4b2e4025801e00a40d581ad004a017c04280f500fe279450789cf07a209dc9ef89d5133e257a03fc00f004a017c03f80f5804a00a413d8b54810b003c012857d0052055c4e2808516aa0f6c13b818b04a62a32042c00f00be009403fc02904ea09ec5698b630abe0b6a02fc025001e15f4014808f00be1fac1e98b5513ca09d456982db0aba4e6c5a5405f804a00a402f827b13c9017e012805f001e00a413a827b15a62a9c2b082da80bf00a45aa803387b63642012c00f0afa0f0c0cd800f0052009413a803306ee151447892411166017c33089d515de122c88c405f91de48dc1bb8545179a157c1d091190fee120c34480e30af211fa019cdf114d50096af98028803f0ddc2a2848b002f1984921400f80660f6c007808f108227ec01e8b1f176e2d3c42287ed166a0c5c1cd888116f1003e019808f14ca023c00b801f05c61e1400782650a922e3404782650a92147c1bb83cb11de48dc17180290fee1a2439981ab035a4f7c556400f803e023c00b83db107a0214007838f0b2e167c2e485bb035e06a434383390596059c236401f87b628ea00bc3db0052023c2e485c30b761f341de80170562003c53f8b5d003e06dca90807e803f0f6c04782b1001e2d7453f8a2f24e22d1a00bc08f14ca023c1ed80f50f9a06bc2e18029077a16ec2e68155036a0dbc40e81ad004a007c00b82b9031a288452c808f07b628ec50d8661100223c492086df0fad00ce0198d91005100ce5358409005209d40478035005209242e485bb03561a1c01981ff0402092c08d800b0f563e2c8128ed3202a10342ef805f11121aec24b8ffa823703d40c6811b14760ed41cc8b070e0a0f2a08dc0f502aa16ec2e486870b8617340d781b502da42e2019c08f006a03d40c681550b76172434380290b86005c0d6801f0b9a06bc0d48025006604740da82b902d205b40428723023643dc8dd9153214a46d41568225159d046e0d7811b1d26286a08ec5bb0b921a1c368902481eb003c53f8ad316aa2794a998b5c806b09ec014c12b050200a401a82210256023c07a8b2d16862cfc57a8b392332099c4778b35246e12da07ac08f044200a409580f51082102416e811d14ca1a940d7854506ee22f446583cb0df223bc8a1923704a2157c2c791b910de44643fb84f30e5a1adc3de8bc084a32c44595828f17190476014822101ea023c420840905ba1a940958315079a23bc91b811d29c21964128819c85bb08840148b63060e2d544f28af902970eac2a28462823b2c345eb84b7178d03d60478221005200d4095826705ca03d2014c11d006a04ac0478267005200d40958281165900a6047812b006a04741338a3b003e00a41ea83db07a6063c176814b028a3ea416e8f44860f04ac047828116b9099e53282e310760ddc132851f0a922ab44f8866515fd099600785d70cb2094605f88ce823b04ac08e82510fd60e4c0ce425183360476140812a806b04ac140811d006a067208ec12b050204ac08e82b10b92170c110815507260c1c358803505ae087c04781ab035e21047c59029033609440be8309040207fc42b832e84a309941288a28823b00d41e893c0806b0b5c110812b043e023c0d581a9023a099c1ea81ff10ae0cac10082e5032605541c98307107a1b7c8c89091244645dc2ec8034865f3b4c7c587ab202a40bc2ea80358c0a00d2183c7cd0772499a133c08f04ce063c172c2e31475099e0d5801f005206bc13383b906120c2c3b3814684cf17242e182210d6217342dd8266823b088409580850b92170c1eb86b10b76173408e818d04cd0ac60aa839324cd0886141812a837b48ec19d412b811e17242e185bb03561734095832f037a0f541ed83d107a609941588a0913aa273c4ed87c70702054c1d4822105da1d8c9338a0f1f161e6412889e30f0e5772110c7c713aa005c0d4802502aa3dac7d480c113963bac45a822113c10ac60de83d307a20f6c0478017004a0ac4172926702aa03044818eea85cb2b2458685c90b760a1c34390ef16110ac609585cd0b7617242e1832f037a0f6c1e883d304ca032415882ed24ce14dc005849108fe0a1c35842b1953a005c0128155018229c40548eea84cb3bfc7809266837b04ac7ff82890b9a16ec2e485c302560cbc04781bd141227944e789db13f6466447781870622283a0dec12b011e06f45698aeb04ca189c57741bd85620a2409582e50d6a06f45538af901920ea42e685bb0b92170c1978b63231e501418346b5811e04ac58386270f0a1fa41e5430784120c1c12c4627851204ac0de42e5960a00f447c862685630a242e685bb0b92170c095832f0da60ac4582803d030e189a158c5cd0b7617242e18267865e52fa095c017004a04ac172826705620a244f28ad3169e063453f80c10a9e128480f865908d90ac60ab8017004a0f6c1e883d30316063c93380c1151627ec1588ae284cf04ac13382e582ae023c00b802514122d7457583db07a20f4c0c5926701822a54158c0a91dd9099e0958267056227940c589ca8563099c0ab82b107a6062c1768a9914ea157c16d828715190ac60958a3a84cf15f413389c50afa055c129c017004a0574060819d07a20f4c93386b51dd904ae04783c305c6094c095819c84a7))) (q (ReplayFast.packedGroup 6 0x64a23ac47514c1175e2a485d68bab1a7413944758f8e0f941f18a49143a293c2a48153073e159448b862711de04bc6f88a3707ae29b221cc4a10a9e19ec41688c71c1e1f9402893a48647070c5308833271d07ae26794f2838707ac0e18a61143a153c249938f08c620a4536845b14cd070e0f589c714b60f941f18a61143a14340a98a4f1492159419188ef0386227c3348a671052405c4008a2283870f7c279834d148612242868a4f064624441f0843900f615941cf84930a9e4884ad6817902f628dc515812701860ccc1da8ab9297e1d3c4c4829304ea06dc0e18474864715941cf923b246e48840bd8a3701860f5ca5f966514d907ae4e383e507c6153c24986df03d64e3c0c68a1714c2293c0a88463105229b453387c90ac617520f5c2b1031a0d3428c8a17145629241ba839d0a960f2c91788f11446224c92081eb0646299a36fc30302fa055c2a7856b069a002c29f84ad060604ac15883c30dbe1b962868a608dbf09cc9c786df09da07f485c46df817a0a22158c56b01c60ac236dc829202d13de52484f7149d1b5e27f8a608da30f7c1f292790e0e4c8a366d43123ad1ade1ce839f15411736183948c8b87281c4f985cd141512e625c8a668b7717d43f245a797862e042e68bc8885b1f241f283e30ac6234c439435786be0d5c11d43f9a4c60c744f4434d892e0fe44e3842d069a1c242a886b706ea29b452483a10a960f2c91788f11446224c342951d02c90d361a68a66885b0d3435b84f30a22142c1fc8a61085a0e842728a4e885b10b41f28a6714da292450e83bf04760e4451885398e020b02272c3e507c2158c39a85a722e90d361a6851109e61adc52484b98b9a29821a6c3f9069a1f1435b434d869a153c25c44b3852636721a6c34d07f30fe429c434d8d6e271c1a6842d143a298453681570f9a292495b86fd24e226acad38a311446217c8cc80af09c90d36216834d143a0fe60c68a16869b1b4435b83a10fde10b42dd8a6107f20d3452743f98742057455785c30b990d363e986b7078612cc41e834d0282292451b831b10450d36958884b2aba12ac25686cd069a06ac1fc812a8b7705443e383e507c6158c2dd46d1885a15342a48a85031a2aba367c54d07be0f9426086fd14c11ade51e818f0a711a96530854d07be0f944ad86fd264514e62168a1c896715bc2d0852f255a05f4274442d8a7210b42598a6d0d4a271a35ac85f1001139651584e5146d1a9629c86a5105a296c3528539106228f4b1d831111de2004511827514551a9629c8551085a12d2315d5e7072e064a313c15307ca0f8c29588a702f1172632680c302f622944db9665092e212a2e1c37711960f2c37e84bb11e241a4548453994ce1724524839f0f8e054c1f283e30a92189c3348917113e267c0bc92b714c214e42e18a6c8a730f5c29c8a37025e293a313c39f0ace15945368a4f0a72298495b882313560c6c42f8a370dae18168cc8a2a8b9310b45248a3d0322271c50b85c90ab6159c2b28a6d149e177c24b84b51b22456429788b68b9315243e3815307ca0f8c3348917113e224496794b70b9117e62a787788bbf209453645d98ace1f1c0a983e507c6064450b85d58a9a245c19d45cd87be0f9437e854926464ada2e4ca2b04ee288a2e1c7c707ca0f8c2ddc52b0aa7217c6f84539885a20743a993770a5e12d225cca6d08c715b440e85a088b721546f8443f825e135c49c88a724410e9639c83a5025e2282216c15309e614442858a4f14c229242b28675146e10b45338549087d10b62b2815307ca0f8423184d512664a3c21689b30a96285c1cb845b292629b2231c72d0e6a29b440b94ee88b70ee411d443f87be0f941f187c70dfa21d448c442d87c60f943348a670aa211841ef830709821f2437c870114da116c5184409870a4ce21f6d34b25e10f4e0ae928c865f0cbc8ec841523e50cbe216842123890c9e6e792dc860f0f8c1f288e88607124c95442f98cde010a178c6c312fa51ca176c31b0632327a174ccab062e333212dc25b1c2639cc3838e9485cb0e841bb886b0a8a0f243c18789126e46e2171c1550af2155c1cb95f32a96038c4219299295e1a0497c81b709010b761d9838b0aaa094a158c49308f50ab67318e5f29c238f2155c8f7125a23bc91b83a10abe15143d288bc84e715ac249847884cf122ca624265994231140888cd284c71944240400f801e0c0a129c00f07d90946007843e849f003c2a9424d801e18aa121c00f0485092e00785f8809f003c027423d801e12e211dc00f05e1042e007810a8443003c17c41f7801e0ba20fac00f117107ce007931a83e3003c15541e9801e098a0f3c00f049d074e007824c839b003c11e41b9801e08ea0dbc00f03ed06be00781f4835b003c0f941ab801e07c20d4c00f03d105a600781e6826b003c0e940db801e036a095c00f039904a600781b8824b003c09a411d801e04a208dc00f0249044e007811281df003c07740eb801e03aa06ac00f01a9028600780a08113003c0444083801e020a033c00f00cd015e00780568087003c021402d801e00b207ac5552c39023e1b89118810b1d4caad407f8756491202fc773257500d6104963080530d7c29c880e804b15a428688a8801f00a413e8029011e003c0128a09178e00d413a8b5d04922c1c03f8abf0e8a02145eb80e300bd) (q (ReplayFast.packedGroup 6 0xa8440a8a5b0042271a21fc31d14610b860048a4e847b1564128400d838600345ca823d169a0b842ef423d93ee2ea40e18b9505c22acc1df843f172e2e6a006ca6d09860b843e9800d09ee170c4f3400d847a003450e423d847a29821a6c3bf0ece4fea11ec4c3047a0d3418a831b146e1d9c1dc84e528ea28c2272c14114390d362a287d300420d3447888f311ee490442c892d1166161c32c84830b4e139434e87730e5a1b9c310879089cb1dcc8b5434d86ee0f0c2b987d301560f241cc834d0ece2e5c59d434d83860b5e40688110d3a211211ec545063a27a447d401f942e00240e1823d14da007c16b834d172a0f145a8434d8f8e15141a68b4d086e177a1a6c3c5069a528c5ab434d878a15143e383e507c613941a68aa889cb1d4caad8689077e0f142b987cd13ce122c4bd86590cc2139456a42d7974a0f145af401f94ce007c16b84c38386295216bc2e113ee27443a9955b257a206c1df85730a8a1f3450082d713ae09bc08484c311661964272c0bf04de0e4c2ab81552c2a57dc29f846f2c9e091c2568055027e0192261c3df07ca269449484c313e50b5e2a29507073a0bdc4ee401f85ae0b8400f8ab3087e58445cd443f8a12252c4aa924110be257c8cc8ae104ea2c0a00fc54507861d4c21f92bd2ab6206c17b801f11e223dc920892d1166161c32c848309af5854144401f8d1215141bb91991616155c245801f24860f2c5658659073602fc57b96ad269510fe1e181c303350b5e0e1803d16420b5c5bd443787ca0f8c1a6c1530ac24f721a5c4ad0272045c99e423d83860f7c1f2823d1026209c1a68bbd179e2e3c2a184370df21304230894b069510de0e18bbd0a860f7c1f288b122a21964578843712962554461846110be130c08487b7013e523c1a3946e847b070c1ef83e5295a52bc37c823d177a2e3c2a1867b09822f3c230894b086f070c5de834b8a12284211ed4af0df2070c1ef83e5054208f41a58b9516ea2acc2a184c1202e24bc35a8ae0847b070c272851b047a150c5ca84d716a108f6a5794ad0bde08f4a5786f907ca0f7c27284c108c2252c15081c3172a10fc21b451b86962ddc5cd434ba95e0d2ca5644e596ea2d2426bc57305b910fea5794ad0bde122c11e89f6886f2d14559434d9056204c5b2434b8bde08f2170c56105c10c062a287c707ca0f8c9ee834925dd0b860a983e307ca1f1c2a288e91296202216bc5490da100260e18a55142e0024098c543149100360c58a3c8013070c52a83e107ca0024396800c8013070c52a83e107ca0024006c51b251e25346a54009838629542ae84c90012299c0988a6d001a070c52a834d149104c60e18a550aba0f941f187c909ca2984098882b104e28f452d83a1138e16e41a193dc8263070c21b8a54801b070c52a855d07ca0f841508a1d2b360ee421f8a368013002451b81c314aa15741f283e10dbe135c09782e1143a062c3998a3c80130c043e381c314aa15741f283e305ae0d2c3a087c7038629542d7800d00120f942d683e302ea04c40c5888f0b064f7451e899112960d0c399874724821df43ec46df83861b7c52a434b83861b9452a43018f8e070c52a855d07be0f941f084e50e86298451b8a490da228c41c7832d0696049c180893308c2130c26081090df248a21a5c2930386295418683b7143a0f941f1834a8e8328741a5c15327b90d161f283e30b060d2c4a483450686245a399c54506ee0d2a391c54510ce23ea1a5c3e507c60c141a4834b27b91c16a478adc8dcb0f841f2855d12611b7e947894d0b051b5e2bd82dc8d4b15dc16e42518aee09422ecc84101291736025922689ef062c4e8443787ca0f841f18fe527b90d362a183970ab2070c1ef83e507c6204c1ac85171292252c23084c30982042437c8173116211947dd8fb7122d070e0e18191069a173450b434d886e0d3427b8a428b9b1764524854b02a21a940e1843707be0f941f187c90a56245c44d8925296a130c26081090df2293c51889410b9917662ec8a6c8d4b176421b86a50ace15945d446a58bb2070c0c784371566158c56245d98386064435244e58bb20d2427245cd8f9205442e68743146d1a960c786a5143917361f283e10b991a9602b8a67086e293c3e381530b521cb42b6834d07ca0f841f185651486285c2a6852b060e229c499922109aa28dcb0986d68bbf062c55945d98f920f941f083e30ac61cd449a4437886e271a23ac831202d10de52484750a1a13cc2ec86a508ea143453085d90bbe299c4958913038611d4279834d105e0f7c1f08a4314b6122421b45df8a96070c23a84f307be0f9426086f9121e299a2ecca170322070a21bc623086d11d623a81c3838628f225cc3d5040911d69c785df031e20c453385d9143910b6b28864883870d3452184750b3a10b40e1847509e61ddc1a68439097110b652d81c30eee188c2164475a71e271c2cf81c30eee11d436f882d09711b7e23a83e114b612248ef466985263a4a25cc4b914911816188833a88eb1414524442d87be0f8413991f3238a184c4a34323a87228c20e1c323038611d453089c70cd2299c3e3818d0a1a055c1f283e31492293c50b854902a21b7c53683a10ac649c4917842d122e28c45118a3711de049430246df90664aea334c34d087111d619186e503860f0c530866908ea299a334c67b275a) (ReplayFast.packedGroup 6 0x1a7c6798cc706d633bc382954b19211c161b58cef06ee15141ce919911de48dc02f8cf50abe44643fb84830d1241221b5c34919ea0dacaf98c9086d715141ce9199117a541c47b865918f624b405f85090aae54f466a850119c10da61db93c906d2079c1b596668dd30e746f146e59a4e0e3c149832d24524bd42ff81f1025257b21b4c1e706d2599a34fc19d0cbb33b432e8cf30c0e2fb4aa58cef0d3e1b7ea99827718f5197667986070dbe197217dcea105f51b7e5f6818b18920af467795330d6f0a0463d465d99e6181c32e8cf519e6181c34f855f19e20e0c2958ce08cbb15145f68c9119ea19742518cee8cbb197434fc18b189119762af865d194a49c4670465d906a0cdc1428c7b298a569ca6384870df213ccb418cd48c0f1a7c0cd45538aa625522e5c00907020eb42a2858511c225244a59237248253cc9ab87db0dd2181c2ed865d12b105c61bb8170841f083c2e546b58526442221bc329086d1a7e676869f0d6a00cc67a46b58d6a2fb46798c6319220b6467746b58d3e1ad234ec3810d391ad615e8cf48d3f33b435a8bed0d6e09dc34f46cf891633ba34fc69f0a8a1b3c368cc912c7633ba367cd3f094635a235bc2850d6b33b4143855f17da33cc63d82db19dd1a7e6b68de12c763a2a34ec2090ec906a62bb81a88beb15548a886850a7e1bb4aed846d0bea4a4400a84b0835320343a581a88cfb0e340dd82930ed5189e1d092352455156e40a82a085570aac8cc452b98224a4c42444e5873a44b2261c67d0af2055c8a88555092a383c065d2f90bea06ac82440398196224c01c43c991de25244cf83c910121e2457240f7904a364201cc00907061534b30816501ee00e442342e7875a1f240a9923b246e0b9c4714437870a0a4c88481c287cb26dc06188a5231d0f8e149832b1d250f862be890686930aac6f84323817e42e2170c35d0b45070e44f89b129e647fc396812702bd0026170800902ba070c0ce430187721d9c16b42e186460d2426180090a8e0f941f183e114ce1f1c0a893dd0aba0b844e38a490602293c24583c50b0e249c36743e1869210dc1a4881906460024261854702a20f941f083e31fd24f7221bc55b05b90d261708a6c86470b842618349086d0b861f283e309860024a6c89b10abe0c8c2a3894b0b0a120c3e4815127ba2344170432389ca189c295889b0012130c2a383e507c61f240a8855f27ba0eb41d583a7143a28ac51b833114920b84a5a81410eb60c8a272c0090986151c1f283e329b2252c4d88a6128a221bc5278a370d3a0eb41d58a1d09ca4f44515469d8012130c2a383e507c6157c53094d9129651445278585090626c44684627947a130c00483e507c6536447885f786ea5a2a295c0090986151c0a883e507c61f242af852a8bd31d5c3a680428bbf0e84ad5922a85e70a3418c82f28b871dec3ec45af8922212a274c84501290b5e2bb82d6887f48dc46843438aea0554248868b0a7e0c94256812a860f204c150400d8aea03540c440098386295450b8009001a16bc4e38a67086e0e5c2ac855f0f9229242a18307143a062c51e83a1158e296c24585b90b0a0d0c21f43079492150c17084370abe1f24279817502a60eb431383070b86049c44f8a3d231e20ac2b880c309d24aac02784ec8b87157c3e484f3149228742a184f502a6293c18389b1113e252c8dc918f0b0a1cb40618483080516be5368009001a16bc533443f860e252a00fc397087e50c400f87b68b5f07a421b45ad816a02ec01645a78bd2179c458451b8aae12443458325109601cc0168243012e4c6227bc3bf02d110de524850314c10d265368a49078a13d452743458cc22192006c00d00120d1421b85450f8e0f941f18a6d143a062c51e89c706ee13dc27e855d14c216144a48955122e217c1a491990b7228ac34f8a5a89ef13cc5278a490a02140c5218a610ea613b40be868a886f10dc2818a48886f29b45308a1d138e122cb088a5a868b15843e3854502a60f8c1f28917129205d40e185850336271c245830194da0af452d400d801a0024170ca4f09ea2922063cd85089a0fd40d5400d818e271c241855f001a122c2438a5b148625c4aa5884b0d16288c51586890186082403f40c78abe15143e383e507c616144a48955122e217c0a98a1d031637c451e400d8abe15143e383e507c628740a9891711d225244d8889f0b0a51cc8c784830d12030c9694009942e003426180090a8a0f941f187c90abe4f741a18437143a062c1808a3c801300240638a4e826320bc0cd40c7801a130c50b80c7031628743e48131086d031e533800d0986157c50b8345021228f406385cf05c110fe02a8513244e22c21efd4ad0f5222c21a2ca3d142e130c006826f07421edc2af87c907be0f941f183450b064f744a5895508c2217c21f88b10df21304382443f87be0f842328fac868b150c13782e195ba0dcc1d0855f079623bc47b9237125a1fdc2c386890bed031e1ef83e50a861ecc1ac401f88ca22c2006c1c314aa007c53081310012285c00f800d14ce0b8450b8559018e093c53640c7947a0b8450b843f14da031c1a28561138e008427b851b157513de150881514b5031e18a831b146e1d9c1dc834d018e51d450e86b71bcd10fe21f8a6d068a158450b84f70a362aec01089d08a3720548b594af0e5a1be43c744f7942e)))) (q (q (ReplayFast.packedGroup 6 0x1da625692b08c3b15d440a812b25ba011c029846908de12443418673001613b42f481f30c2a1da430e833d04092056345800b0a7e12ac25692dd08de1a0c33980430902186427648118aea04e40be812125ba1a2c023846908de002c241868309be14fc240807109561a240db928111c215142a18e5888d7004c090405b817e210433f805b08d5203e09f817d101703543f5c06501391f5e137819b0d0a02fc2ab813925ba11ba1e8c13f02720f423c1c57509011dfe05c80d48ef314ec81e800a8e2f02cc40846ef9a0e140c67543e587ca2342374c69b25891b5644592e6851f326c6758cc1051e3422367c377223119ae37f870719cd18ae24c88d08b8f04ac09f83d181aa0194b3342d385020662129c57d00460652105c55f19e907de00e80110241008e0cc828706ca06641ed802317da064404a820b04f607dc2ac947f0cb21edc04f86cf0cd60b4c64841f7833208f41b240fd87b60662011c19904f606641e8816703320644105836517da1f5c011855904a6064436a81670a2e07dc1ed947f0cb242dc07e86d50cd607dc315858681fb122c0748d691d1a39b41d6854329cd008e2ac815507161f2c4158b3129f6003c6f594af0cde008c09092dd00260b54234821d09220db428a86ef0662171a011c02301fa522a36ace871d02377cb1d8d668cd74bfc6b48d3f217e35ba315c9492476179464845c781d6597c1874253871615dc129420b831606620fbcd3519d906661b281990aa207dc85d882d0cf62ddc10587e487db20b4315420b894214cc2b58fdb2d0e06b20fbccef03ee082c0c942e38ee652da105ccc717da0d940cc81f705c633d41d085c704161dfc344881511de48dc3fb851f189248bc63d420b97da331c0fb83ed06ca066417185c719ea0e84105856b0aa21f2c0ab853f18f6523c47788f1246e2324449866b296e505428f922b1bad082e6958daf041639ba335c56b1a1e0824b3996311a42030c1db94bf03124f143f545c78ad615443e5815722a217d404f928327a21ba46248ce106ea152c2e343ed86ca0664414901705620a22171c56b0aa21f2c0ab853f0926205c0f492bd22aa1c2433586f10d52090c8b684b10ee20fb498c801526c9083e1cb901722a202fc342859f282d07de66383650332173c0c681f70ef2083c40a885518c5083e0cc836519ea07de249856b02aa154440b8805295a4be4340866f2962010a0ccc19919d906b697c81ac83331c5c0cc8717041e0b8c66386d50abe0e841b2867b0aaa12547ed857908ce01449b294b90d121a6c34c87f703ee26e4407953a8dab1c5c1078cc705c60d945f6954b0daa378c696819f1b611c5e1b282e30336032e33d88b102aa155424a85790196119a107c2e306ca331c5f68279041e0e541f786e90b9e405c413867b0aaa3f6c261809f0e2e151c2a18d248e2f1e0c38b83750b8d1c5e2af8d0f0e2e342a107c39507de173c696820f098635ba3c1cd2b041e35aa38bc0c9207e1c5c3c186dc8237046c4054815a91e31ea408c0b90059203e1ba83711a310b8e1718cec901b0e843f4c547245d0b8e5f686cf0fd2331c1718cf518f646842a18ce085c706740cd880d06ca0c1c171480d86ca0c1c6638bed0fd233bc6488c7b073a523c47b892d1a6a14223f6c6f10fd7040c25847e98fae0672150c2a10335084e19581bb0526084c69847d78b9e0d923d9d64f2ab51eae0ab832b03760a4c6ad82138b2635840e28213022e00b20c2c185015d0bc631182f08f4b16dc92a47998a7e1bd4258478f90aa0f2a3c4c31b13411ba61d086e880130024a15477b92864dd44c6474b8f9a0bdc2bb93810a7d1d063cd863d0486556a36fc56110c217921b2ccf306d60d9436f8cf50e82116c6314741831a1f1462446df86ee1b7caf98c63073e0f2c47788f12476490435787a118921dec3a58c7a8dbf2fb42a7837719220e748cc88f10f12318c332851f0f4231240aa86df0e8231eca838cee8f1306343688c488e9722ac2b6837709261abc32e847f01861d2c7448c111cd91d2e1bb86610e9622cc608851f247e357a3c3c54911651e161fa84668eff038ca5f477d8f9e4b923bdc18d09265854a5f8659018622cc28f854902f6357a3bcc3a1073e35ba3b9c51f0c4d199e333800992de00223b5c0ed1da51b7e8cc88f12482124c1bb96150cb222cc28f85490cca357a368c7af2331002600489228d6f002449e438780122132070c377019203821b2c36b17da331c1b2827f19de064436f8c4886cb331c1b58bed192206446248365031e318c06482bd19ea06f48c7436597da0dac6638c9103223124677854f0d6e33c40c78c6301921b44a998cf518f60ecc2b690e1104a16a41c386890e5a18643b58cd5093a168467084f312b61bf493d9271133e50640848ca5080a0c5410385a506ca0bea3b5c0c9070615342449243063e0f3a35bccef17da32440c88c490a9a063c63180c90da233d43a78cd5091248b435b476592da051a3b1d0b9244e4b023a2d0b90e8a4b023a7c54f093a1444231474d8f9e06da1e7c3cf25651d2e6d78e6f0e8f0e04aac47459bb2489a3a0c56b0f9a20848b581870a7e1bc437d84b08e672084add442d8bce10b2382c59b21111a7e2cf859b23ad197640e8d908c0f144425a436b86d633b2152d2410f8e22cc989852305490dae32e860717da) (q (ReplayFast.packedGroup 6 0x48cc43743058a8a0ddc1824861873a13ba42bc39d291d21361b989a08547157c15146cf8a8a1b3a150c2a10339211e37b871d00851f5e2b8901c88171f5c205483b8d1e1d223f5cc33180651ec61b46b1a79615c423e92ad25a21faa328c6510c261b1c358440b8f9a102a296c52d08cd0ff625583fc9047315ca798c9a820f04ec083481b89da12ac9a7481581622342408c53d0fad203e0ac92ca80830a04020480b991e140464647eba9ba1ac23f0d35b00e613b23efc6fb1bb204820f2c1e5028651023ebc53b2d1e0db238bc02d0e2e02723dac3db00811ece8aa92bd0eba090a058c383136202c44db47ab889a012c22a4783871a496a3bfc44901b51dae29784668e5315c4a09471f835656da292c52510911b261cd8c888d2b122c2c446798dfa232a336c8f1155518ce4ad8503064118763b384ec8c17209c80b45c790362da2298c81316d1031e28784950ae2190406385ae896748ec91b918f1ba251ca24cc4212425039e84480e7216d01e60958078889305643ef43438956078a05bc4792632090a020c04116a501e603c80b700590a762248bea851f5204913824684970dc427241ef873e517209cc1ef04dd04662ab83428173556c36992bc80a715847f940418082092c05c805304de15f43a985731b0a139c05f80fb03360efcaad84b30d5201540f195da80a709bc05c8041049604642be819b265e03eca508b69077e2ed425981410f6a014cb4c41198afa066c28787530ae60efc08c40b98082092c3a98573072615f409c829d093202e427892d1095a0a3a24cc57302e614bc278429d849601043a985fb0afa04e40f7c557017e131209cc19b077e1eca08cc14100e213ac1c9815509ce14bc0b9817d027204646c28499053a07ba125c5cf049512ce2e3816885d30ba4305424b92e215f40cd824b008213cc2be8845257a0efc2b987cd02aa155c05f826f0966432c30e42e985d219b2125c57d033601042be83bf049614c431982e905ae1d9c336ccbd063a3272319c53100820a0c1df857d05ae1d9c19e85730f9a055442291ad09b6155c29f44b3869612ca126c3930f55092e02083bf0afa14c412682d70ece092c305c2e91961092e13a83bf05ae1d9cb06833d0e4a1fbc2648633235645f442287fb0a3a1acc12591b7081a46748d8864b0c161a5499d4633a2b20cf48dd424d849a37e472887071c8909367238dfb0dfa37da125c3bf0cda19e4125824d0d92556a298c34b00820efc05f84b39a4e203c0b4436184ea2f821aece6b0b1d0c9e19684b285db1a248de405b80b62faa174c2ed05d10a3e095819a8083173c2be80410335078e3418673008501e63f5802c80b7140c5f9404184de078c03c857d0d1602fc2ab804102aa069c7358bf7051e03ec96e805b10210a3e2ba8189073246f40fbc689090107beae7832e83c701e42ba826f017e01046938117034e203c0c483990d1612047358689237a2fda0d3c5450a8630b203cc5cf0afa066c2be807912e2210203cc04103c615f413781ef051e01e40fb81830aea002c05f855702aa131429f9443064e593c255846f0fc21a0c0218635034e2fa2147c1e30afa09bc0f78079017e155c0aa851d0c39078e2be81e303df05f40cd41e380f215f40cd857504de155c0aa828303c6048425694dd09e209d49fc85ae83c702fc2ab83f7254d01e6137857d0336349c08b812a80830e4c2be819b0aea01041a580bf04de349c407853103120d7403c868522a24b24123407984de010405f85310afa066c2ba834b1a4e203c0c4835d013a07c414783930376066c2ba818906ba091c341867303c601e404581ff29ae4a7c8d741e383c607bc4f591af09561bac278428f808202fc298857d033615d41a58d27101e062414783610afe155c0aa89710d16120423d853f28761a2424195db0cb219cc2f484ed09e606ec19c8587235e252c37c897b24824c4468045318082349c2be819b069604aa262c469203211b21adc6fd09890ab60039636851f0d6c19c81c682ff52cc3fe8bb9237d04e609f880a80e302cc3bf40418afa066c2ba817502aa05741568557017e09bc2e7928d008201c44b893d1108204e428e8491068611a47e98eed08861daa09cc57d108213cc287800b0a7e12ac25684db25ba11bc23486830ce6120c02187290b0e255442f817f051e1c7ca204071808205742be819b02ea0ab42e7928d04de02fc2ab857502aa050409c817d25be13841e8880f008e016c43c833d0ef2137a020c57d033609bc05f855702aa187415680410dde15f40cd817502ba05043eb833d251a20fc1e891ac808309bc05f85570afa066c0aa861d04de02fc2ab82ad0afa066c0ba815d028204e43eb880f25ba4a34023805b07a209d46e4804108de196403894e11cd10f466608317195d0a3e18a83cc84231da4095417f851e32ba020c17d07a202e40bf8139028215d41c981550082361414e95cf065e12640b987830a5e14c449d821089334b740238452865f18cc31d8042808315d424c88bb0082492a156c57d033615d40aa8557017e09bc2e78971108220449e8861d055a12b4a6e853f001616bcb3a86b0855b13cc2be812125ba011c234846f0906124432c86830ce6002c28e853f0bd212ac39480430c6a1eec18a81a725020ab20d3c32f034d0ab62be82ad0b1200846e5461d8c3a) (ReplayFast.packedGroup 6 0xe742a291992a0e23dc5ef892d0dc20b4a0e3c0770916095c64c8c870692326c1558c6f05a6071c364912e85570f0c1a48c9b0a8a541c16d83450736157418a8c89069a066212bc48b073a095c65685452a0e44bc1698c7084af095c1698041073a122c89785790aba38ac272858506ea2554628885f0aae09bc1e6810919d20a5418a95b90b61095e1ce848b0afa095c1b5855d225e320c1b98e2b0b71095e1ce825705561bdc3a980850d120cb464185452332232c47b8c79125a142427984bb0a0213ac27684ef18ee146c61d432d873a215c47788f111ee2324920892d26d6257c28480c30d1633742808ce88557342409d8c8484af157c155862704430dcc64141c58abe128c313854306e6363203bc22100ee32a464a8d01073a1c6c1c88bf10aaa15fcb4f825718fe1964681885704121c842f1855f11de027c62692370af205cc69387f7022e1a24095848080ef01dc0e2864b17c507160e28c87073a182c5638c710fd230fa0e2c3c30afa581c0ce4077995a32641ce96111a12157c38883b7065a0a4c1938ce91c66150c4318e1725de3144396837325c60c34641813700ee071409582128e2332fc38888731372217c42b89278506320a388cbf50786066416980c719063374243871119d1248e24a892290c7151c43149238aba48dcb2087f68543204c1504885892a248a325c8270aa71554239422184421f4c2be855319523254193919906d623dc49687b48aa71f4c2be95b10c96321c64d832706d6154c3fac625191d192e3258be30fea54044aa47f58afa1f4c193836b0dc318945f5464b873a56c41bb85450fa615f48cc88ef11ee48dc496864b195e44642438ca1018e0dac3128ca28c9722f432c87f50df256c42a287d3078615f4193836b0aba18948978583090613cc67587f723721a24396892a8013192c0044221844232548cc88f7125a1b843dac62519c91b861e182d305110886b08822106ee15143e9857d17ca330488c858f090e32cc063836b09ea32d2110d6110a8a1f4c2be822117c2326c2af86e1276e16142438c8d191e031c27a836a8dc30e6c1bb912a84430e6c3da8885062a08843fa858f0df213cc8cc88ef246e46e439687bf0dc21ef2110c54517ee46643fa88bd11e21be432c889311860a0c64294b70442314a442c39b06ee15143e983c30afa5384a4d88850cb223bc47888f70df248dc44988c3125a249c2af87f723724edc2c286890e5a13cc241892b8c861b9c85187be924f538432c8bf70442314ca658c8505a655bc6754221844225c464242218af20ddc10484951a4e155c7ed809f016a089c0d8822101be11ea491c57511ab04ac23d47b5993a2354654839b06ee15143e9857d124e0c541e88c870c86157c8cc92ef11de1fd427992370df21f0c43989230f6a0daa493c377293623bc91b892705a6248a493c873195d248e2a287d30afa32bc5f18c7110e646841b584871233031c65048d5ac2232a2157c28d06f223c448c88d5055d24663e388ef11e2238c92095c4922f56144784915854a23c2480d1552ab61e6c42242ada0f636cc20e906e81a3018c15680d0896715c4259470f8a7e12ac0db46ab8722493438745bb8cb254b210cd40526d506be2dd846682370ef44098deb023607341a986ab035e086402146ab90261c4c480411b8b7a1aac08d411d8cde1a0408e436386ee189a170c36305c1244e1dc96a492230c744d0490d913a4882485c4a709f214e2433c3ad10cd24163a18cbc92070e0c1c08c3a91ff1a3c46748fb86fa0e0c61f435b894e0d6a47cc4a7122a3042268c3a109a245d2474c6fd094e4f8211dc3910475236e64487431921235e0c78c5691a7320439a8c7a919f325c39a8c9090ef313c39a8c4890cb341439a8cf285831c1c16046b7831a314a35ac11d29dd1a3695b8c7885870e7418b828d05862132329c72d222d061639b8184870f49a41ee868c842b30f4b1d8bda83a752d467441c7865a0a4c0ab838711b608540e3871503a50b963e483ab282223ac39d873f05c9171619686b4870f055c46d832d070d170e1c68d308b270bec21ec09b043a10f47e7423d847a0652118c2310b250f261df8157071a4af48aa85c52ada186402182fb0dd60e1e118959e85cb214435b41e785260cac32981e723450b3665d84b718110ab61c38876842f21cc69c96391a9d079639a941083930ddc1d0855f10d60b941e488f1246e49042e191b8832f12142c3413b8a8a541a085c75b076a05541c7832d02160a4c37b819703ca4fd4021813b037234440e4802d059a085c15640ab90ca02aa45fc82b08e522ee2ba80e3090122e65988194916f0f140cd48b58742523a3ddc3a11afd1d5e1b98dbc832f0cb4a1c40898e361bdc0cb833701121b643ab87ba914f026c23c424f8ab2093a190c48b0642257a450c9b711a1223e21f8890911705040af40278662009a444cc810a0631e2083c141020e05a2440ccdf0a0233aa433c3ab18ad1de68b2886719b51c5e6478503192d084e0328716815b0e4c1094031806202b22d8c55d0b610b1e0a0861c855b0b1c15645378a6e1de2312c4f50c4910261d7840885a70104169410b876a042a398c3730e6116c62a185b081a70e0c06945e386fe178a43cc0c300fd1ac691c88d088fb11f43588619080521d61ce839f1a85219e2818cd290cb))) (q (ReplayFast.packedGroup 6 0xbc03b80b101f206fc1c8829105a62fb407e8db121b20cb610486590bc50a4603b80f9272a252c449829129962fda148c07701f22fdc68185550f9615e40ab848b19a232141d885f522a2027c94195d1298506fe1b28547272a252c4499241037e34246428383256659843ec87db013e042437c86592a6106fe68494cb12be30d207cc57d064e0dac2aa81be8163151c1d580f9016215540df91bd28221a3c148873518fe15fc67f429185a636b2058c3ab0abe151c1b280b1237a50442c1868f0e6a1d0c4a58ccb070a340467f85c5197503e61d5855f0a8e03e42aa832d037f15f469a88bf07cd03e62a38365052203e4058c4f517d6128c6724077808201dc0588c850aaa06fc6818bf705cb122c3b694ca837f2fdc37781c70cb24932058c5550082151c1d580b1037e46f43478c7e837f2224239882b18e902c61d5855f0a8e0cb42aa81bf00b611cc4158be680ef010403b8c8500ee3424681953317ed01de02085470abe01dc172834d016212dc63f434d9b52128c60242e58756157c2a382e5065b531c8de868f17e10b961d5855f037e39ac1728491102906fe2af94c5090606fa172c2090abe39ac614868b0d1e21e20dfc3ab0abe0da203bcbf50a8e128c680402f82ba06fc015807705ca00bc642828519a106fe2bc8157098606fa017c3ab0f921acc2a3815106ca0cb41c1834d272a46f4a08802f12961a44349873b07910d362be84f518f20a141f3432d999e0a1464142e58af205740ab821f037e0d942ae82e509de0c9e27a8cea85cb055c0ae8579043e06fc1b2829101f20c9c69a40f987561f24104837f0a8e05449ca91bd282200bc4a4894b12aa1a443a1866311c6224c0d282e501f2058a193c57d09e60f9c27a834d066e20d45f586411b721f0a148c3650aba38cc19640778af205740158157008206fc193877700ee222464285470abe5044a68872d05220e0c2958d931116366a148cd9f1116366203bc02b064e055c2bc815d008206fc24a80771a122fdc052ce9719d501de104837f0eee13242a381510f92157c1d584e5237a5044a688583298e1a4439789491296238c449816502c6029403b88510522115c9ee84a90a562fd2193c3271a0e010464280c711022fdc66f94cb090e1db2277d4c717ed0c9e020849507560c9c640855f09ca531c5f944e58abe016c1b4c88f29950c9e0ab815d0af201040df8327018e0da46418c7307060eac2af87c90d66151c0a8834d237a50442c1802f0d221a4c39e894b079349040d287d90bb6199a1b4c0c7064e157c1b4834d298e2f921b4c5790abe031c104837f07561f242a38151069a46f4a0885830d122524a5c88c911c6030cac9434d850e4eea196d4c717e9079627e81e4854313f4648423390e632220e2cc8f09ea3242056c0a50159068e2808196833f0c5442640d386560d32068c4f5188d02b612a82590346034203bc15101f2238c3e487c71a1100ae0158c8700562f84015807701a6067c1698c9709fa1f2c0e2805f16fa3254010831b015907161e1857d0aaa1a1426186aa833f0f0c25d8c6f192e326c1d0948f11ee24b43d18c8e81a700ac03b80d3033e0714169855d16fa08cc1bb824d8a56323a056c0ad191108ce3f78232838b067c1e184ba833f067c1698c9b09fa0e8439a886b1c2e150c6ed419f833e071412682a11935067e6c38545033d0a861d0837305420c162a28c98849b344c1828d14838b151c0cf880d1935067e6c381c91b11034e03b8c97005700ac0e28be2805701dc0e2802b01a6173c03b81c500560f0c12680d399560e740cf82d30aba13f44318c3e805707141ce8077065a0b4c01580d306d2255442f91991959034e70d88bd225e19642419614805715741ce80d309fa218c0158d1e81a7157470d8d1d2332034c706432d80ee071465583c3065a435c14443698aba13f44048cac865b32b465783058a8a07220cfcc3f033e31c217dc7351c2d071617d81c50b9e2df20dfc5550722579c4639545037e06b4022936485f707145be83c3049b032c14441c596fa01dc0e2839d05f60b4c020855d1b8e2fcc5fa854503920c145fb831b049a2f9217dc1c50cbe2df403b839d17e62fd42a282a1878615f41e582a111ee0dac4969450838b01dc5be81c506d20e74169855d00821394119c2d300820e3c1e181570afa145c69a8d051a120efc02f82d7108a455435482fb049a08cc1e490b7062a07fc86980ed211107161b4839d065a15f41b5855d038a13962a283770b724bbc9e184fd00be341a0e2c57d06d615741e18d35038a12ee02f8288838b07142c58e7e86d312ec1698041078615f43f7883f0aae09bc69381170a2e34d4095858f06d21dbc6b88d04897715e42be832d06d60f0c1ce8d350512163c49188ef1292215c3128daa865b0f0c150c34b1a4e221414441c78412178a0e2c3770ead01de03b81c7038a321c2bf8be109160f0c2be8c6f05420dcc64d91190557150c64741c5838e0714155857f17c50aae0e281c71756071c0e280770afe32bc25182578a86328a0e2c1c700ee0f0c2be82a1038a2fdc5ef855f0bbd071612b81c5195d095e1e1871b04ae0aac2ae819885570e44b50839d0d2a32141b985b90a8633aa12bc71b07221f2c298969f0cb21a5464288570412178c47b8c53125a04644408508838f01dc0e38be117ea) (q (ReplayFast.packedGroup 6 0xea42b092ed045e539c2c18127129200bc91b8bf728f650441668737186107962b982dd078a0f542be81950aae54642b987cd008215840fa85450a7e12ac0f2877925da160c4a5924117be257c9ab8c290dfa30c20fac5570afa54642b987cd0a7e12ac0f287791c564bb45fa41e58ae61f342ab84490d1616bc24886a90d46090c05b81670b5a17b403681f481a3195c02140b18056016400780b101a2079406382a083cb093c08781e505c1093e1e28c6c81a3043c1e281e5049e01046368c6718aa03445ee424f9af6300c2518d80816300ac02c800f0162093a172c82f18d502c64178059001e0af40f288d9016235fc170c749056b1a2412840b1801e20bc15e804118aa31ac63080b118d9093e887804118aa093c63582b398ce23641908bdc849f31842a188d90f96055412783ab1076385c8de8d790e5a1cdc3448d4d081212f48b392c4849f093c6364097812e00b2150cc5f0a023182128c495109509361f59286846b150c41d42338a8a150c73c41e58a8a150c6b141c589161b7a086c8cd11de16aa03bc50100ed02261bb85451b690166643802b00b2003c0868c57057a326c19b8089192258fc64483af0526168c4a487f481130af464d8835011232642b08a270d662f840208c6f0b96031c2438c8c821b043c62b8561050204320e0c7d10bd214da0d8d1bd2b9a539a02cc00f005615f40ca8059192e315c0d8897118dd06c64178c990ac20e041264059a21e016464b81b100820b4c13782a10aba0c1408485831296118464c835b191d06c662b81178ac204365f08c9518de0b6c64c405f87b6456202ccc970afa06540aa8c570ac215543e58717191e0d644a4923704a2208c64d873719120ca41708408805f030c204815f127e1d84962935f0caa0162015cfff001f003c643802b005e003c086805f070a043c64c8be1193632542a2855f0916062c61e95330b0a31bc4a4894b05a648dc2e28232821f155445f410d801e00bc01582810382017e02f838502ae2f8464d8c95192e157c245818b187a151ca62858518de25244a5804105a648dc44982fb10de0cfc644816302ca15e414983290212027c88493db1932001c2fa405f992a325c5f0848b0af60b740c58c99187a18cc647402f80be003c015857d105e043c1b5855d005e325c150818b050a0432087c82f005e062c64c8041192e326c481855f049902c61c080b0805f15f4417802f06d615740c58285038a04365f08c3d298e31ba017c18b050a031c4058c3d17c2326c2228c6e8057003c0158c8a8027151c017400f802600ac0078281193d003e00981b1001e15ec0158c9f057a0b74087400f802600ac0078235022e0b4c0868c192952079460b410d822e0b4c0868caf07560acc2518547187d0ace70c82b51a35043616982b302190ad62a382fa846b004c11a81b1195e2f8c2af8ca918e2099c61f4235801e004c01581b1046a0ace4178c9e846b2f8c2be8caf18e230fc086855f075612541b584e5298d06c6009802b022f062c64f410d995632bc65684fd0e6a1662007c0130056327c086800f097e2f8c6578ca9029632b2007c02b0026327c08682350716062c00785550c6a16fc3e583b102ae15e40d8853f022e124461188a706da041409584b10a1e1eaa0d8c013021a06c40158c9f046a20ac1c590d90cb232bc2c48ca8822f045c2a38d16846b004c0158c9f021a062c08741b1890a121c60a41179c12304c2518e02821f2f8c6548c71195a54cc61f410d802600ac1438c9e815b252c312402f891648b2009c0130502045a009c02f00be045c1c2818b002620641ec80ad17e22fd45ed8bdf12be1f1c48181510412269c4d489ab118a22643389661036204249ed82cb17ca0a2c1d188ea815b045c01780131032017c0e0818b0afa02b46418c511a0a34042a394cb091648b444994c50186252c2ae858706d6141c3458cdc815b0f2417288890a06115c6b94013822e0cd401791550d12045c02f81c1031615ec0ba801305ba08d45f98bf117ea2f6c5ef8be517d6257c3308209074649ec37e899f056a043408788c9015908d6017811700be07041c292bd22aa1a8c0c58013046a1ecc159857b05ba0b9621e8c8318a20b94680443d879210f423986fd0c66569c2458c7e88e731e422bd53319c910f661d832118990f2667f8c812a66313a009d1550d460e143e681570526102409a8d11013608747e7801325e50ace279877909220fd431f844c83830e142bd83bf0f9a0f14b09881f2c1a45540d486a3087a18f415981c10972203cb17804709ed08d630c83bf02ae164a08bc02f0afa06742bd83bf0f9a12ec020838f02ae349c2ab80bf04de14fc08b8295025612c41b685b708f64a4411a846e869b030c00642fb89fa0bea058c55f0a5500be017802b02ea4a341a680b103162f6c2af8555105e22fc6268c4f096e122c4db892d27d2311a1b4c73517e50a8e2a182a2869b02c42be8c4317ce33442ac80cb19961aac32c8694816302c46218be7199e33440a58ccb199e15141b48e4d07560d321b4c34b1a4e22121a6d1bd0d120a462bc95b681634a2c0c580b0837f257c5ef40b197b631440588041187603441438c4c81a3198434a40b198a20eac1b281bf189a034405841bf8a8a128c5ed40f98a86128a058c5791a5246f434495b680ef121c2c0402f8056) (ReplayFast.packedGroup 6 0x34140da8ce885cf01646388be305ce3162193cc8305ce31aa190cbf50e462fca187c00517c5073609381cc84171574105430daa96066a0d6c1dd03590c1600d943285e30824b4e42e78bca03241d4821883b7054c0ed41cd861a0c3c1a981e103990b0625382c085c3085c3918ce685bf313467f81b519c90b3e1678d0085bb32a41a48cac859f085c67242cd86e2189a15dccc5042e333a15ccc9119321c8c64b41bf8e5606fc6f840778a8601da0f5c33303d50aa62b184d8854f0dc44884107876e041a14bc779175900ae14f802a816f15dc05b425f8a9219e212ec2a9054e16c2127c24f1c85094e4778800837f06fc477424f842e393a126c64f0d2e23944ba4233872e0fba117d369272d085e3858624840b4e048b5420182aa155c0fa84ab0aee1f3422487530a3617ea0f8c7071c6907ae1de87552bc1079e37c82a90b7622c20eec495112d076e146834f2441075e344847e837f48ec91b81eb23fd06e689b9201099a47920a6c005029a1f9a0dad4b51126252c28185250a71068643992330f29060632c809f0499005e1c0801682f315c438792c482970eb417d413b98d21ce462d4131818e3372096c57d026104a635085ae81cf0dfcb4a934881bb41dc26990928127035c3454005800a15f4049819a81af15c43bf4063a4d20e1c1ee83ff1c6d001614f802b2a960012018c41b23d100be297846c800b0a7c01581811b220a7c0158031000a039c14983bb02ae0e3c37293f50371001601883390009001e91291f309a64502002c29f005609d401881810aa60a7c015857d025a0e3c01785571a4e018c00286470c6a18f428a943b0f7a1dd414b87a50de60b3a002c29f005604b469380630bfe04a4af68005006206040178557071e15f43e185152b46001c0bc406380620a7c015812d005e155c1c783bb02ae1c7438a80630c8e18d400581b50af20a52031c0310e3a06042a9829f005609ec096802f004604ec69383bb00c6035c06e825d03e20bfc15c40638e2a00bc1c7877700c61f0490990e90eea57fc0ee921923de462c0358a79277210343664063abda1c5438e8d27005e0e3c2a9857d0f2e14540a581dd00c5052e1c783bb02ae068402187d127ea0ae415d95a280c715f428a83bb0b7a553c0df8063088e110c0a541bf8776055c1028007257e0db412f861e827715f41f3832709ea0e8409d4181853e00acaf9803107b60ce414f802b0afa06740178d270aae0e3c42087cb0e3617fc09481798776055c2bc829528ae12020afc4f509f6334a0a5c52d031102c69a889051a0d00c6018829f04fa00aa01cd13509a6477a018c29f0056038c058829f00563644058829f005600e409684c92bda079c3b7803080c707e40ff960a806313242be85171a6a4f4480495ed03ce155c1c781750062059c0c08295019e3b0a018d0e9071e05741248173216e07c47b081db211247bc031803104021262096c29f0056039e2be827b0339018e87480e700c5033e0ab8e4081630a7c015857d07b6540a049c29f04f600aa01cc29f005609ec01c4063a1d242dc90e918b05be024c031860f019e075a01cc29f005615f40cc819d005f0eec1a58d27025257b4006402b80560a1c0078059005e00ac01c815f066e15f445c814b01620ebc149812c8163052c119923b12921894058414b98ce2f74635814b18d9057e15e857d2bb2157426488b902be08cc91d89490c4a08bc7198ce505b22faa0afc57d117215746338bdd18d60b6c1408c54807300ac0178059001e085c01c828706520ebc14982dd025b04b44a4862519ca2facb1d8cea825b48ec2d195ad17ed00e601582bd001e00bc01582170d4a01641948293070a15741278949129648ec0af8253075206fcad681792a82087c4e18bf517b604b401c425398d6442461c424f8aba132411782e104a508be2c185870a8a0b9a0dfc949129648ec92095ad17e206fc5fa415f86520a4c1c2855d099234d41278949129648ec230822f075256b40bc8bf317ea069c5f5812706b6057c08485a4842f003c02c802f00560b34178821712920c12058c0b118c10c16417824e842f48ec91b8233042e31b2178c2dd046648ec4a4862501610b9e680848b17e90b869e1848b1b8d0b766338c6917ba31b424584fd29765892166c02b057a0b3211ec57d04790b36015802f00b2003c2be81950d4a08bc119923b1292093a129c55d208216142a28d04849f18942ae84c91a6a160c2a28ce8846748842f28be4845f15746338c6917ba31ac24584fd0a8a0b6c2c38c55129609bc23088e918c107d63e685770a7d07962a18c60827733a4672813b18f102c665a963f19d500be0078253005e02c2087c95b1a0d00be0158059001e0a1c08781e5075200bc11781f50a8a150c119963b1cfd08be2b08bf71cd61a2c24883e483eb0ea42b092cf0dbe071445284831142340a017c1e5021e0ea40178543034e0b74170402f83ca15f4087951900820ea42b092ed29ce160c11780c31292049c345923700161fac0178bdf17ee08241c082e70599043e08781e50752093c0fa854305ba0b846148c2f18563084347848505e10b862b092cf247625242c384870916395a16ec5610d1616bc061868902f648ec4528949136e161ca398c2f091639ea127c3a90ac2016c3bc86ef259e124435841f5821e1f2c2be951903ca))))) (q (q (q (ReplayFast.packedGroup 6 0x444683817b10c233420bdc555002612fca7d8c850cb2071c5fb40ad815a52d2096c027001e04b41be801319d649e44d5818b10be2aac668412d804e003c009812d17ee3424675839d06e21f2c06585431556340c47b848b078224b42c3820b02630464440412d82ba05d4009928c80a749c4675402b999608d46624027804e315c887812d075604c401580230a8a05ec0138053018e094415082ec832b316463080c7054216ca0bdc545004e014c46c817a805704c4013802b022d05ee15a91bc8263014c01382e51ffd04b6013817a80b30774ae54027a21e04b40298195032e009c64780590d6603140118c9924f212cc4cf402780a604b40ca8197075a15842f288a5136e1fdc344802b0262009c128802282e316bc6694027819240fc39685e5114a26dc264887319d215140b892ed198a13cc69a815f004e32d2098c5e5114a26dc91d8949113e49041d685610c4a0d6403b8023029a04c493c8918832f004c64d80130bca48ec4a48ceb0ac2004c312835900461bbc0638880832b04b4029812f032a2fb41d681a70362016c0638e6a832b00145f58be3042e2fd20a6c62b0ef104b6096805380a6319c029814d02f6315c0f284a282f7004c636414d97ba014e0bd8053192903161d687c90ac2054c2a184f5094e385ca7391bd27ba1cfc062824c80a707140a6819702f60aac24583ad0afa014c4708689032a030c9628022838b065c0a6817b00b2071464782171931071615584c909160eb402c85610b0a48541e089490e5a236c4678c8b24760ebc198882b039a47fa0cbc04102f705340bd963b032e150c6724197829a05ec36f84830bca22944db963b247625241d485610f6a2344677417b82f6004c681417b829a07142a1801319d505365f0812f029a2fc41d48561245626dc452892d02f6030c0ea854317da1a2c7358197184107562b083a9245626dc452817b08ba20ec24184f3018619345f6414d829a04ba0dfc37d0a8a06fa0a6cbf10ac248ac4db892d0dc104be0098bf68083326c009c01303de57cc007401383aa07bc09796110025005eaf98c94802707bc02081e703be05342a2812f002607ac0cc80850d12080400b8ce50e0e22344658cbb073a05049e88c94802f151424580168403151463c8707111a232c639839d02824f4463741eb8aba085c63c82db19c9077e0a6804103de04bc18381e70a8a004c2be8bdf17e20d14a838317073a2f949cb8be0829b08f40f7812f060e34040f7812f060e079c1b8801319d205340cc81df155623dc4968201034633720a6c1ef025e0c1c7188ce903ce01042ab848b0af60dc40aa87cd0992157427a814d225a32641cd8cbf03d614fc14d8299096101060f78041053e089a11ec12f03de0c1c5fa41e783ce155c09781ef010a171c1df857b02aa0a7c00987cd040207d49dd84490956090c5f38ccb0aae1a24245858712f6253c32c887f047a576cb5692dd07f605cc00683550139093e16d8c7483cf004c0f78199025e0c1c0f3855d053e5844127822704ba085c16d8d9a84bb004c0978307199d089e2ab815503ea0efc3e6839304de02fc07f84b125ba1bd497d95da83cf307c10b8c1c815b224c05641818a86122c1b8855d09ea189425385b90042252c1a3825d118611840f3952d044e0604260412f802615f40ce81ef025e004c2ad95f304ab173c144423d813e02ec05a834d01e1076e2a18c46825f04bc0ed82e105a504be0ed81ef025e08f4af98c96847b004c6668545073a19ac465412f83b652144d5885f025e0c741e6412f83b652140ea87230046267c0f7837d0f8e0a7c00987cd0afa31d4af98119060204bc3af851d067a0ba47c941ef80263ffa0efd5f31931076e0ed81d50026333c682831d079a23cc42c83bf0f9a15f40ef802302320b5c67487790ca5077e0098ccf1a0a0c741e688f7125a38c4a2841db98d634140098ccf03de158447b892d109233a20eac01316a504be64582f11961004e13d80130dae08f4009c2810025045e0978c58819b085c5f54013819a062c15e8013022e325461e8c6f2a662f8208bc0cd001e004c0ea80cd001e004c08b800511f61f1c694866112be08244cf81db203e122c16d80170a521574344969d189216543b38c4083b72f6c9388bea822f001447d82bd18fe31345f8815104121f1c15e95a729961bfc4488cff2d3a207cb0f8cba8027033400782bd1a02320c64c8c5117ea054410483790026099ca6580c30a4e15744488fcf19e65a740a08cbe819b033440f82bd03be076c08b41df98d60acc62a41db800a076c0ef8ca905b22f8a0efc56106fa077c16c8bf3043b14ac5f541df99fe2fc4a42889d0bc9076e6808bf51c6207120eacc3b24e231e2066c21d076606a42e895c3078a1ddc00282bd05ce03346388cad18b232a465282b9193903360a4940b0d1203346358c63025f085c63040cd857a04bc0668c7f05b22f7a066c37d0f8e0ea42b08153057a0ecc10481db0cc2257c0ef899f134e2324202969d10b6095406681d50d7d0b9e64a8c57193232246488c6f057324344af41db99de076c65d412f8752320c6798cbf04120de40978f4703b50876a058689057a0ecc8878389043a001415c82e6843b05543518577000a1f348ac85570892102c886821d08d605ca15cc02305720c84193872319fe0b64634433598a2) (q (ReplayFast.packedGroup 6 0x56b2009c5650cc9003e4168b76800b01645a9800f000a00840098041003232b42a28027193e09e463891a10906552c350884b194631640448022804f010413f800e803301040098021004e003c029802b00ee15140e4808f090e00641b2805b0156552c002819481570f0c1f040198082003c055954b00260062055c02100a600ac0df807780420e8402086b30026157c013800f0492320ca4788ef11ee48dc49687f70d1201dc241954b109631ac01180c519d101de00980210abe38c42c2402b8082003c13f802a80b704a466d402b804e004c01583650082003c02d84870252330a02dc05b0a8a00842af85851296490493c8cc480570104007827f0055016e0208013001e09fc6674053801e09e4020c0130042001402983a1015601dc02088f12482016c680927919c902ae00282dc80ef009c169801300ee122c167407780a6004c010805b0d9e340202dc0210742004c2af80271c620f02029c0270042157c009805300b2333c1278cca80a7003c13b82d30057004c0294019800a045c63540138042157c0028027001e004c02d8275003200ac56380cd11de48dc94480b10046001406688f7125a23bc91b83a100ee121c07c40778abe1614065854306e632d40558ce6805700842af805b07420014007802704ea010447792370fee1a2447b892d00561614245817b0f6a16bc011402b800a016c01083a1001e09d402088ef00320f0c1cb85590f961f240aa857d0a46150c6518cb506e20684146802311c615c4103853f132e204200cc027000a008402d800f04ea02b456380cd00ee121c47b892d11de48dc1d083c301f2008c00c802b195503e62af87f70d1205341ac81708057189401540cd8742523c640965718e101de007827500b600840028077015a2b1c002800f04ea008402d83a10786157c020808f11de23dc2a19237125a00ac2c3814d00450106a478041079501de63882572341016e02d827d001d016e0078077001e009c010848b015a016c0c58cb1074e03340118cc50a86238434488ba819b32c41d38743242a150c66240cb990231cc44482a318f102b602c800f1ffe032c2648fff015a003c2ac87cb02aa076419983b504464f4429f813727025a0425840ad801e004c2be8843295e066c05680cb83a2008a056c57d0336003c2ac87cb02aa1324111928327a101de13d8cca8043003c009807718da0084aa58d02804302b400980211a12151403b8c6d000a003c06582d306ca32141a281d107a1032e013801300423424007855d05b60332010c01300ee31b40658013004e02b400287cb00ee31b468180f9004604bc1e88131004104be07c80230026003c03b81d118d903e601380131a06003c13a8c85015a0014657818119d5033613a8c84815b004c1e9807782ea016e2be819b00b309ec0074053800a0aec64f404186e231c2013c00f04f6004c5fb8be70742009c5fa854500a60b4c5ef950700822fc2013c013004e2fdc5f383a10abe014c1698bed17be2b1c5f8948f11de23dc91b892d17d61fdc0d186890b5e2fa2029cbe717d6004c5fb830f07420dc40294027804e004c5fb8bf3061e2fd42af837d0439009e013830e805733144c38ce6804f00ac020882f004d010600786a104a22fb2013c027025d00ae097802b031601045f68beb00b62f742a1858d075a539c34480c3258901065f58bf317ba150c0a5402b825e0a7c2ac8155002615f442194af295a17bc01387d717d9009e0cb8be6801f0334020802b004e003c0568059187a323c938882f19310166066802b002601641698077193502b605680cd8056323c013818b0a8600ac0138013193601040078c8b019607c464c40538a86157c46e40418082157c015805300b203e406682d281f331bc64a82671879033602980ad8056009c0078c3d015a323a03bcc6f187a2034645405980562f82029c0410056009c64a818b0056009c5f0848b001e322c155808e80830104015c02b050e01da015c059019a01dc0158053004e003c07c85470946339493880ad1a020b4c2aa94fb065a31fa07ccc4d01f2311a02cc0cd00ee00ac02983ab004e003c0af805902c60b4c41783350cd649c4ad38c7882c7151c17d80ad19cd01666238c4f0a8635cc17d85b3237a0b4c62483350d1201620afc0cd0056014c013800f05be128c2a381da825b074c62840cd80ee00ac0298027001e2f6c1bd94a9053e0a745f5816324e222445fa9237096e20bc5f8407796a600ae013818b019a014c1d5855f004e003c015854506fa128c03b8023025a2aac12588ef090610fa096c55f198a332c93c8495087e267a03bc027001e00ac391821700a615146738cc5034232d4a4a858f1c6a1cb4279815f0df21e02015c027019a014c1d5855f001e00ac011812d06e2189c55588ef11ee48dc49687f70d1216bc0bd80cb19d201dc66e417b99ca01dc66c412d999e331406585430946332a015c4c9004e014c2af800f00560dc43138aab11ee24b43128ce5019633a2015c57d199e0f9c065802a819b04b4013800f02f60df42a280530abe2f9c3138bf1019a07240118bf3018e0d72066c027001e03340bd4197930e2fca0bdc0270316009c0bd80cb17e905ee029855f004e003c5f382cd17e104b60c5802680a7009c0078013025a05ec0298c5282f7004c0968c531a12009c0078ceb036a) (ReplayFast.packedGroup 6 0x1e8466e41c781f21a140e380bd2171071e07c90170b3e1a141ca854f0446119a0bcc37507421e3c07c403581f2071c107803502df074463b4035839203e41078d330742523c47888c311de232491b837301f205542a7800b0786124c029816f1a7600d406192d082df0e5c0aa800b003e05bc23486590d02027c05d822d040e072c65988730332035c0bc41cb876a0db43be82990396099a0e8c3a1037603e20e3ccdd1be223bc07c81c70393063407c41c78622317a0ddc855291d068e9fb941482e70634622416b840203e20afc19104c904fe297956a820f20bc1f640d18cf6209c9d68107105e034437384a1033903463188637020e209c07a95e70e260d540684119825e05c408881a0820f209c07a87130e3206aa06ac81d271d031e18a914281431f1c34e409d8df204240dd408f8a9a0dd41e588cb11e21be44498ee90fe1008609880cb0252009c417817b02e20dc40a5808f025e08cc5638137022e1e544778021061a06c2047c82f275500c611a824b0062093c83840858b6e1af2029c54f00a501c6026819880c71774885405584e601360068495020e155c02c80c70aea055c0058291089214fc34c869b0956020c021828d1109003602c81070316032c2ba8157009a00143e683bf010a00342ab844909be07d40b4964f095602ec05b400d80b2041c0c580cb009a00143a984ed027e06d4a5082c7036205ec0e3808509d61a2400685751b0a139c121852f00aa0dbc1aa83930b5a4c640be84830796027447888f501aa490442d83fb011e576c0af82090cb20a9436081a280ab05041df8157081605cc038910c809b003408387b700b215643e580cb012a15d40ab80b5283a02ec22480d502564b4422f83df11621e4c276400d819600341df8107031615d402680050306580a026c00d00b2041c065804d012a02840c186e8809b016400681070776062c4138254801b0164083818b019615d4006804700aa013403180c708a6361404a863b065e1e9c3cd85fb023221041218900823315d40b5406381f201340068055008e018c08c804d0196025402c879b0f4e041c0c585751b0a13b431a863d0e82010c002816b82fa098c4584119809a003402a804700b215d46c280630c6e06ac3718478809b0164287800b020e055c02693c909ba05aca0e404d820e05ac02c850f001a015402381070196013404a87b10f52038c0c5828901f205fc23b91510f3a2102026c0590a1e003424a804d098900360da8bb100b2041c2ba8157043a00340b581190a7e143c0054119836a4d741084059820e062c0da81c902321f2c9ac81d100b10726083818b036a0aac19e855703aa032c2ba81570a3a0a5c7ca941d0956072486b95f304aa01da0e4c1c9053a125415082a28557041c0c580cb036a050428e82970c3a072424a829d0cf60a8e00f8e0e853b20fc0e892c6820f041c14e81a124e204ba150c6770e3d0a760da8170820f04bc0ce810701960a140ec4107837e0a7409486b302ae1f2c2aa941d094a06d40658095023e05c40d0854b282a044444a8929033a20ac08b82f30e02186c0a584c709e60a5c08383eb09220234227429d825204c4417819c851b0fec3b542678d020be212ec37512ae2aaa12dc39d04122454426425782e249c40d0424d8d060932127c24b083241fa126c3f508e1092e11a8031085e105c8394031886610c4018423d903a06a211ac2ad1b6610d420f91e0844f132c266913e82ff089c0bf87fd07d1089e0bf8227084e103c8394227a0ce106c8e14223a44e4e94b4f4069874245d44d9928f055213e42b184a70e6a13540348859136211844d688df09821e3418d93c70c06104c36a41bb8f9a06ec5d785c2843b12b40904219904a456210bc55108b1082e0ba87b88403337c1eb8cda83e3144424e80ac83df0e7c403954083d71bf42a48994826704cc1b6416386361cdc96a40c58a16125c062415f9952057c3a3816283cf0e04acb41e583b2032a0dac0270195012613d8287009207640da404984f6235c13d80491932015c13d8c9b0aa220c40ba828104f60eb42b3938f03220c0c0618dd92cd6463c45289b70ec6181c28582730d12233c3fc41df86222242024c28104f6012463741dd8926153cb4390b88093063c0c8856b07b607743308281050e09ec2a7849303be012485c90250a7e59ac96841df8fa6077c96090b304e5077e04f909f18790776143827b1929076e1d480c9043256b20ecc3db012907560bd811701960c74013817083a703241d494b72ac24daa002c0050bb10746002825a839b00141f941c9800a26120b0c00502c102560028094838f0014abb41c5800a31920dfc00518f906d60028c0c8363001464941a7800a123a0d1c0051d2106860028ce2832f00147394195800a39d20c0c0051ced05ee0028cc882e300146534163800a382a0afc0051c2905360028cec8297001465c4137800a33f2098c00519ed04be0028c4a8253001467d4117800a33e207cc00519ad0336002848c819700145f740c58ace1722058c50d271d02b62a888290b4102ae3e787d10085023e0028d8f1b6e49e46d3408991da131a03bc00509d1016e2a49506807b0e6c01e40598e4a40ba029c56b0a7d01062b281530f8e152447c403d86fa0f1c4c18523055d00ae1d09174804f001401e4021863221c200cc39d1daa))) (q (ReplayFast.packedGroup 6 0x103499f40cd881a033201ac42b0069083e2148034840f141401a4201891200d20fbc427006907ce2128034839710c401a41c989fe00d20e1c421006906ce20f80348313107401a4185883600d20bfc419006905e620b803482e7105401a416f882600d20b5c4110069059e207803482cb10d401a415f886600d20adc42f006901fe311803480f701fc03d40018832000207ac00f01e904f62b882a08247138c3f64115842e06d2086c23b0369042e08a81b4815702ac0f940f38332015c1b240d5884600d2059c0d5009a22da044c0d11026025201ec03102e206fc0d0814b0e0e00f203fc2272276134c908407ba25247a426791f0808f0564029403f807e144409e403f81f6048c07d803f0666011a01fc0fb007e011e0c69654807f00fc3ad818d2a5100fe0c680fb008e048403793610ad214443df86f902ca20cc40e882901f6011c016807b02be04240938777053e0e3c08582c909ce14dc252815b007e453c1cc8289043e02cc1098247018619642cf884b089a1a249b383eb0bfa01fc04480c5021a05a46174089980205a4601407f89921034079816702d604346aa8d811ac6351403f9237119248ac2d5851f011101fe47789251556131c1a0851f00fd04360bb80c5114648ec729810d1bd905ae0b4816b018a39240708ddc82d7354469e8d6506ee1dcc46541698a921f542634167819a247448d892125864c244b5930d0c5a4574854803b036503ce079887b10fa220c91d9241130205dc3608d53262635ea0adc15b03c20bf410d884682cb01bc07d8511024606340a29361066659120afc511106e4e3a09ec49d0041033e41b85690a1a17e2041c4af036d01ae03594f6800303340e6891d00020fc202cc3fd010500c60a5831702e1008622a8031006900763e986b300420edc02c801d002204f40b4409988a205fc01a40598cf60e5caa280d10ab2055c0da87cb00b215d422492f90b5a52f4393405981a206d41cb95450b6a533c3e986b30042156ca2783972a8a0edc2ac81570f96033c02c81890a7e4be425880ff020a1edc137836d062609ac04c40598a6a01642d6816722bd016633d85592ba611bc24f801e801b01640d8954b02f601640d88275037e057c09b83a1116a23bc006857901c648dc011856303ee1fda0afc0592be606c202cc0590492095202cc17b036a05c42ad80d1026e045c4c38059004503e627c80638a9a0e0c37e8c11094e26944d48929113213040b283eb093500d601a8cc301f2063c03140b186fe02a4a5b93bf0a3e2d6c4604063816232840b78c4500c652d466940b180c603e4058883102de31146698be9202e505463b40b198be02c40b78c4500c6334c5f4941518ee09dc646963b050a3362058cc5f01620cdc07c816f188a018c66e92b3013e5984084838519be334c5f4854f0ada16a48f18751282a31dc11881e30f060a3c23740b182de31140318cdd2cc204241c280f9016232cc1498329086e16942d48cde8163336c0b78c4519ba0e0c05892092806334a058ccdb02de31140318cdd2566027c07c8cdf19a62fa42d490e1282a19d430c8c7719aa1d740f190b880c703e40b98063194203e4058855100ae224491b8893117e336c66f94f303861cdc65940b1816233740b78c450706336c44d89ab1822334a058c891247603e441b818f18be4e3c286816a80c7224491d80630162057c0bc816b81f21ddc0b78c4519aa33749108cb30c0a05aa0bcc0f902e7063c62f415f912248ec07c818f18be03e402b8cdf231e030c18180f8816303e40318cdb0162337402b8cdf112248dc0c78c5f29263352058c89b135605bc9318c4480c7226c4d580f902de311403188371062336c9318cdc80c705bc6228063196602c466d82f319a502c605880f880c703e405880f9031e317c07c829f0432224466f816f023e03e40af8cdb02e61c940314173875e506c48785ef0e4e0a6c1ea85a282df03e40c880351985023e3578272806b00d466f80f902e60e740b7817901f206340b78173011e2fa466e8c5f01c2196433084932c2a31da0b7c0f9102e405c047816f0d660f0c144408f81f2023c2ea8cd882e705bc64640d58a1a03520b7c16f092603e20b7c759011f337c01ac16f18be06145f48173011e0e8407c854d245e00d43688d82806b05bc047817317d20e842a6922f1a6600d4aa58da282df023c0b7418583923112047c08f02e7061466e408f81f2023c62280bf02e6349c3b1417381f2023c622818d06ee05cc5f480351c06351c13c85670cca36fa047c283039632cc1008cdb02e600d41d0808f1951080607c81d18f5e02ba0e5c28302e600d465481ad865619f20b9c17306e22fa401a8cd918be09e42b38665191905ce0c28cdd01f2559c0b94185830a0dd40e88c44830b072c07c81d1188a080466d818501eb42ec250867b0a6620b407a85510ad606b20c2c03501f230946ae8567030a19946598dd3062223bcb2b83e31951080601a80d119b1074601a80f9001e33620e5c0f9031a311407c8551006a124c15880bd087230946e98da32bd6395a0e3c1dd060502f6342839508da119c05e822282f3311469183cb039623c201ac035188a05e42fb88f11126071c0e88bff1a6650546ab41d181f20ac40e8854b1f4e31dc0548be883a30dd46108da105c637320e3cc450bee23c407c81c70397) (q (ReplayFast.packedGroup 6 0x135c04487a4814b1bec37884db096100562b687cd0a9e055c29f9155257a136c30c86f10ee2153c0c68493026a036405b851907ea4e0432d801503c60302044c031007a02fc12686730d6a15b42fc850b01e613cc0c8826f02aa1fbc00c87cd202e153c29f92a5094a03fc96e84b1052a4be418180c322860c540448c5d18d2318409d81eb18d502262b286dd199a0e9465840318112127401882770326055405f8325049a09cc181874d01050226018849302725132018d017271e022427980250a22142c1b28303018600c4633966319fd00c60188c6918d631842688063128900c681188ff207d009e14083230325006601280270032197401840959976319c6778e2f19c900c63a780310113124c09c803d8502064a018c031076606442b6881d0a9e06a424993192cd611ea018c5d5051100660138025016607140a68095037e02940d880cb011204a41c0803d014e05ec0da801903b6214c01840a7838a06c4065808902520e0415e803c814b555c08d80b3029a07140bd81b502e23abc117814a812b009401380a504f2032c7478094814b2eac09480b3029a07140d880a507660ee40bd814b244248ec4779198814b06c45d58129038a032c0da817106fa583c01ec0b3029a159404a8665103e05ea013c025007a2eacb088275014a04a40d880cb012a207c0bd9199004e23c40b8924124f20682052c03d077e055c05987cd0a9e207411e849300a6053c98c9381020a08fa050d07723ce47cc2cd816523dd00f601e80a1037d00f601e80a1877e1d3c2a7818d047a124c0e393190c7a17c41828098807b58440658089025206d40b88131012a198440f817b007a1abc0d8919904b60e7448b403d8196025440f817b011204a40da857b122600f2012c0a501de030c5fb8137014231b42b780251a1206340f886db18a6033c64280a7245900960508c6d026e1adc5fb80251a0654cc64280b1045223c2058c0b101763342012c0f1195e029409b80a118da15bc01288a9031a33d42798ceb0582314a078c0b119a204dc07880a118da06346298375014a042c684815701ea3214092838d1936171433640f5814a042c6848137014231b40c68c530a9a03bc5fb80b119a248c408940a597ee028463681371a0e03d4684811f190a06340528c52823f341c05880f51a1203c40508c6d19a204dc0c68c5307f206b4657411381c6326a07ac0b119a202846368137031a314c1ba80ef01c6044c64d8aab11e2224c0538fa6819f2fdc09b8201019d03c607780a118da038c66080ef01862fdc0588cd11936047c07a8d030402054c6298375037a32140f788f111ea21fc078822902263422114c7a1026d07be0588cd1026e46643c48d090db6341a0dec151015248b4078852110ba1cc20a9c0a118da063409b40f5814231b409b86b701ea34243e38c9b198203bc0618bf7016233440a88283190a54d444c873081eb03d409b411f9936028463680b119a204dc08f8d0906ee063455587af18a5047e09b80b119a20e6c0508c6d0ade07c4683818d0636314c08980a7057d044e5fb8137013e02a485c8685190903be18181368177466413a8c9a814f152c67540a182ea02c40c980a71a1202842e78c84814f02c466880a1190a04dc1bb8de511e2490424987a118a6585432c88b30a9233aa050c0bb1a1202c4668839f0142340c02d8cea8143028413e8c9a814302c409b80bb1a1233445fb8ceb073e097c68380250332190c419854909420dcc0a982090192076c00c95ad01421a2418a889f19821b9c46192410cb2044c11487dd014e0ada05dc1370176033e07a8d0281772fdc0588cd1026e124c2b580cf19360dcc1cf8175291e23d443f885b017606640f780c308f502ee09b80bb1a0e02c4249856b0a9e044435686a703260554077806725f21f5c13382c48223124c2b5847f0b5e030c1008231063e03c2067c0b119a20e7c09b8bf7019215ac249948f11de2324b20936a816302c413b80b104fe340c0888c84816302c41438d028163326c5fb813709260644629854f0162321423a81bd1a12095463683a90192033c04f90b926324b041818dd90f42227c0bb81272876043e249884b0a161c340fe938e819f04dc0c88c531a124acc1e7889b040226ac67580cf021d02c65fb81370322314c1bf80a9023e3424a0d818f0cb231b49df958b0161047e104877a82232fdc09b856b0322314c2a795331a12506c48788310cde098c133806725f232bc08f81111e49098e3568272837b33d412a8c6d0aca04dc0c88c5308ea09dc6848bf718da04dc64d81bd259d09560c78136817709544148deb0aaa1f2c13184930c0e064c0aa801f00a611a496880bb0105098e12a86db01a20a2212ac18f032209ec12a411199d6044462942558db620a42aa8607037308d41814039837200e426784cb2249036e06d8255099e134c86d4255a18a430a06dd0e321ce1334863408381b6014c0418272849f04e40c9424ba112422c0c4907684331aec0e640cd843203344b3406b8c2201aa123c13f0801069e99681a684771b640e3401b85aa006c3b24235acd61d12119c82f025108c6100807f0d89081637d8729040a07d2113c817202d044e32c86d9022654e4878422380fe47f2066c91f01990876267909684374be41334219881a18a20d3c40d034d085e206930e8427) (ReplayFast.packedGroup 6 0x1fbc00c83bf0092005c15e8733017207540bd8117009a1cb40a6886d034101263f780190d66013c00d804900ee032a024c0470fde00640c6804f003657cc024805519990126af987ef0032013c00d818d0332015c0248c4280af57cc3f78019009e006c0c6819901f201243f78019009e006c6624055992e1b44627404980920e7461e80f9191d013e0268493009e4e3c9fe817d09da1fec02a404f809a124c9fe859d002901261bb825f07961ebc62340478fde00640948d05008e32b40c695f3031e326466782a711e2224c0964047808e01246418129031a31443f780191a0a034c65f8bf5031e333c18d826d11e2224ca0a8ce880932fd409487ef0032341402380d3197e063c667831b031a31441ba815700ae526c4788893009e556c094854f0f9a507402486a90685013e027804700ae1fec2d74057809e011c0698cbf0fde0064094818f199e341418d818d18a20dd4a4d88f510b621fc4108017040201fc36186890221013e3f780191a0a011c0698cbf0252063c667831b031a31442bd92bd22aa013c5fa872d0d12005c05788f511e6216c42c80570bf2080403f86c280af13cc285807f0f21013e4578128808f006c66787ef003234145fa81290af60efc0ab8733031a57cc00b8c511932011c1ba8aab11e2224c024801b199e31441ba8aab11e2224c094854f19d204b42a59415195a0974641838d052a042434182371c210126094849d0a9e11b4af28ce8808f04a40c68c5106ea01fc10095f319322aac47a885b0d861a241394027804e030c18181c4804f006c01381c5008e01246358c5d18ae0e743f7801918d2097c6304049844e0a22023c047038a12743ac4047804e1fbc00c8017038a15b4634807f008e1abc13981c4808f2f7410081c50036315c249964118ba1b0c4bc89811192217c2d54027838a22ac4108869004e061a00dc01b019600a614381d88037153c0c8801b106e181c024818f04f606e200dc02900924e3c279818f0322011c0e3804f00362f7c61d8c7b18aa31e463780630192320cb3180570049006e32c818f032201a400d8c3917ba31840338c5680d331245f68c9119c2019e05482090a96039a00dc659271e13cc0c7856b0322153c0348bdb17d6018c485867517ea2f8c5f2890f020e19bc033829506520ebc00d81e1061101a60c88069187a323c80f94151932224402b8311004901a606481db2cc61a248708024809f33c46348c4f17e6325c67381a3190101260c781910079011e12480488053209401280fd1072063c00b8831032200a402394f31362013c3d08bdb2c7609ec61e404f97ea58ec13d8c98808f063c41c80171062064461c8bdd18d231ac19d9533246e31548ba827710cd00a643288770e6a1814634401b83ca153c00d87cb121e15ac941815928ca0c0a00dc1e5031e06442a784930052266ca3282770206077400d80470b221f4434340298606079200bc017009e34040148ccb0262029400b8029009e34046658131031a0252027c04f0052332c00b83a10262124c2a7882919fe0204626808918fe1a148a8846721721be404f8051013a05d405e8ce50a960afc034831b19de32ec0a0934b0a16084204ec0810052064a044cbf1010231340148ccb002e0e84917854b19c9020609880291996005c1d085cf031a31fc0dd8c66809f04c42a7809d0102029c1cb804f0111029e098809d0102153c249938f014e436423387e507221e5c058c6eb2d51029e626809d202e31fc098802919961964181809b192a1c840548bf0813b027401480171a0204c4665818d014b116c633409d8052005c6808131199602563e28c4c810304c480b8081295a071a040c13104e60204a578c4d02a20454654813123b60d441a9866f202e31fc0148ccb002e0e843f787c90d120254061809b192a59bc161936b1976233418588f5033d026e0718192812b0c0c09840818262020418180890fc61a0480b8c7f0f9604c401480c301360254a848052812b1a240148ccb06e6005c1d087c90a7a1bb41b681b705163254104936b039e233429489b50fed022613981308103405c63f87cb0262005c249835f00a64b44061818318ce463c45188cd04e6030c0148ccb002e0e84344827126d6325200bc1310ad600a42a78025002e205c1ab8089029e02041a886a92532086cb4d408982620094014801701121f341ab805309261c24279881700321cb426d8123012a00547e74089902e124c2a794ef023a06bc09a402999ca00a40988191189a152c5f8808918ce00f463f81df296d02260c78130805304c40c88c4d0a9600940c7813121c21a245f88191189a319c01e8c7f03a603dc64a40179a02332c014801718cd00a66808ccb073e1fbc00c8cff04be339200bc7ef003233fc098818d189a0fe46548bf106ee00a465d808911e22aac00b40898a9a224c92095352cc2582404e8c7e80531fbc00c8cff026206340e88c4c804f153c6ec8493004e0224a0685d5005207d405280a7010212ac91382430bce0262014c5d51bb2503424987ef003215b41af815506ae00a4216803d21660262044c027092615b43e6854f0a16022405880a70a7e05541ab80292cd642cc98340b18a9e1ccc1af8204811319fc0444027a8da009c0ee81910511029e3f78019002a02942d481930a7a124c37d856d0a9e146425892f9100a)))) (q (q (ReplayFast.packedGroup 6 0x2c7fc85eb023e185402481c3025e016426d94212902482c05890af0506000c112929f1902320c63c86fd2419010e0af801d030a04ec00585eb1fce047c06780530366072c0d5403780360662000c001020e44e2000c001224600dc02185eb226605e40c2913d263a410a021c037228205fc89940378002448c030813a800300041f58483035d0006073800107d6120c7a28f4900f2410c01b913303a2451c3098125033a014c2f38f5b008602ac376914b229218342f0947d27a6085a0e8c0010c1251f4484929703f6343488a40798002112c09d400187d6029c241914100021acc35d86b9228a451c120812508f60744abf4001a282000489940618886410c8998061087644e4220914100f203b484e84650432451203cc443088210ec821913300c245043018079227106360978129033505ae10181670152059c079816b01e606320b3c16700cd070e0ed8495024a11ec036804ba81a012c0e141db892a076c07381252b6e1b1c23694690339076e24a81d5004101ae03591a4822f045c0cd41d9a8d200ba0eac11f0a31074e47e8d0c82f7047c0bd4181823e06020e8c18f021a028414082692cd50136227804c835b061c4d841a98252069a058c1a9035a02c20e7c049036655920b5c16b23dd072e08f84ab0a31071e092853e838b4ba40dc4117822e064a0dec1bd038a07b485341c5899608720ded09b216a133485541198232067e08f813a83130e7c3dd416b82d606248eb416fa3f6483c0c29092815b047c056412d82be4c740b3411f815206f4096811f0f5a1ec40da80cf02de07a4a5786510306064a0b7c11f037a06d406780a70482040208fc1bd0132047c03680ae823f047ca1981bd033d059e0b3816e838750cc053416f816605ba0dec0b30152047c0de815f037f012c04041bd823e518c02881bd176a060c0678651026d06f608f812d110e518c0288193003e09bc0678101026d04b6096801a835f06bc89941b9825e04a407a418f824a11e20b3c0b30372059c0f991f282df063c0b7920683770da4012415f837a057c0dd8185211506f690391e7038641f20ddc17f02bd06e60c791c502fe47620dbccc7036233320b7c16f23cd06d6073810708cd057e8f9815f20ed06ce3098068835f448c0b3913881ab049407a406781aa019a022c04d008a0134040d40d015d0136040804d010206bc832816720e106c639a8024835f02040c281f72381056e40d92b081ab03540ad81ae81ab06c40bc80d5238506c60d891c8831b06340b5820f23e505ae0b7816b242506368e2818d031306248ec41b182d647820d7c0670312083c8df41698dfa05a2033c067238e47040bf91d080cf019c8ef816f23f9019e0b381f323d10016033800480ef01dc00241ada53600120d4d3af000900d601a8004834f091c00241a3847600120d0c2350009020e0418004802b0054002403180620012047c08f000903e607c8004807f00fc002419fa53a00120ced37d0009066e2fc8004827f04fc002405380a600120cbc1dd000903160628004832b07c400240ad815a0012007c00f000906463028004831f3b94002418d8d3e00120c5c7630009061e3d0800483070ac4002418188c600120bdc8a9000905ce3ff800482e31c3400241658b5200120b0c4b50009054e19d8004829f0c44002414d8e1200120a5d55500090506a5f800482774e3c0024137a1720012098c945000904be2b48004825b143400241298a160012092c56b0009047e2888004823b20b4002411b902e001208cc8330009045e2b78004822b0634002411390720012088c8310009043e4128004821b063c002410b893a0012083c49300090416414800481ef20dc00240f58b420012079c59f000903c62cb800481df154400240e78a9e0012069c37501a31cd404e40cf84e60012065c4af0485030600284930a9e1a043c240bb800a124c2b5847b04d209ca05cc005107a00c2059c59d000902be18180048153166c00240a7a5820012052c0050b3a013e00280210906013a050c191000901a603486488053423c905818523ed00160658029000a0712014c029120d01e60d3821280cf0634285868b01be038c0be810f0142019c85c81dd00a201e2050c4ad080101360e5817901aa4182024c06924ed00760318048801b0efc0864005800a011c026800d0141001600e8005014301340ce409d8ac60e8491a9288809b013400d401d836a00740978257013900760c5801c813b08cc00e407180e2311a044cc6b18d231842688c5c80e3132400d8c5118861344627401d836a05c40bd81b50336007404e8071025204dc068800d03aa04bc08c854080e302740cd801d032a03440448070813b068400e81370e0e02562a48e34811306044c38196803b0af40cd82bd008e00740ce40058196062c006800480ef153c236406980d201dc31c849302c101a603b863900d2058203bc0770b3e179c2f5937d00ef18e431e83db00ed012602491ce806b022404a81b3006a471204ad07702d641b2044c7050d3e05cc8f740818102471c83181b3237d0206040803502e6477a040d06f02d641e203bc8450b4e0672034c5eb0bce4df2033c49326f9018e0318167030a41b2031d07703ee471202bc56706361cdca4b405586ea0dcc61d404f8042167c12580a10366070c9094049a0fa05cc8f34047808e) (q (ReplayFast.packedGroup 6 0x24083814d00562fc408a8bdd073e2fac02d8bf4801b041c00680510b9a011602280a680a3001c07381070302033c0d98020801b06d409b9469009e04dc0da80510101000e092819b000500260068009004a015400e826f04ea1f7c057405580ae00aa006c00900560094006805500af01a45ee405580560f0c0c980bf1a4e2f74031818a8013001c0068009000200ac1e180e7020e04ec0028183107a02f4144400980020024015811517b62fd40c388f1030646645f0401da7d600aa006c025000e04940838bed00562fc41d08563003a045400680550c4e2f84071847f0d121fdc4dc885f291e2f7a006c007003a04545f6856300562fc4006805717fa09d41bb862717f1015e0038bed0ac600ac5f883750c4e0d82006c125020e007408a8bed005602b4006401d97ba00ac1e18193000e00ac5f883a1029e23bca47899f003a2f7c2e7812f0cb202bc06190230d1e302c3c38c0e803b00ac1d0814f11de523c13a8bde801b2fcc01280d317b500065f58007020e047c00081d5001a060c9fe80cf036600749af812c803b02cc00a400d800200ac1e1800d2a1200460ea810701ce05ac9fe84ab011e02dc2f9801126b5003601583c30002041c5ee824f004a047c5f9802b0002002c07381d5020e2f7c1b9805717ca00740a1840709bd00060068001000e02cc015803117ba0094034c14f04a62f7a000c00d024a04a4083802b078602cca848d9102d600049c086fb08f5000609480b300560f0ca84816b00d256a4980800080d3052409195a8801b04a45f68115023e00ac5ed8bf306ea242c5f180f917ea0034068802480c306b4b12402b80562f9c030805f0035018600d80610252002c05980a90006050c26e840700a5018609d810d004a04440508bdb17ea06445ee402b80562f9c012810f00c2063400d4061821e04ec00d8165021e13840014049824a063409480e70d1616bc00284492d1a056a015cbe7018a1fbc086801b00560f6c007402ba70e033c05782f52d1a035c2568049001649bc06e400f831a000a004c1050275001ea368007001e03f4030802b06ee0094068811917e60184a3680250742001c00780fd0ac600ac1bb87c70d660274b45873f0e7623bc47892370fee01a4634811510ee05442a6922f0012339a034d46d004a001c030802b06ee046400780fd013a170413e88ce80570184003800f01fa0474a368119004a34141d0802b1372217ca47892680c3001c0898119199a0184003800f01fa0474089946d004a2f9c6679639136226dc45281872b5a04c2030c27d000e044c645400f800e1b4c128400784fa0184007812500c2028424a80750aae06e40cc800713360454093946d0232009404481d72bb901861438007032601760be80ae800f04ec05280750c8a1254141828704fa54240cc819d08860fd4030800723ce47cc02e806923f5017603a946d004a04640dd88d302b2233c30080ed01321c82003c28700ea0004030805d033a0fd409d8443014a0664a848645092a1acc26980690346001a030c28700ea04ec0ce8443014a0664a848061023251b4042806883470734907419d892a0674365818e830b04941b3879882bf049414a82ca814b01d424a81a880eb0a1c05280750325029608a8283014a0c1406786cb026d029605281150506068a096c0b30259029624a80a502bd04b6054812c802b047c00a4057874e015a041c083015d05fe248847c82f7039c3a54159803606da049c0e70125035e07380d6816f041c05b404382b2010a0bcc11f0f0105be248840280cf1134033416b81ce07d209ec10b064904be083961481ef041c98c40f5820e11b206ec12926ed01260ac804881971bb4a414095823e1efa03ac125014205ec007946d004a01d45f58bf317ce2fd437e809480eb51b4012800f01420454065807518ba31ac1d0948f2332315413c8c5680eb003c050946d004a032c1d68075113e03d492080dc81eb125409c40dd824a05ec06e8ccd199e31d4ab18cc481bb04940bd948f19061a346404075824a0eb4007817b0142463c13080c300ea322c64b80cd9932097c64740cb824a003c0bd80a1022a23bc4789241029e31746308c6b256e31a2062c0f7033d002692083770a921e1cb0481a50e060022058c125015902ae8fe80f32425026635d85d3019901a606780e7024a02c430c94dd0155018606e8060802300442558129031601a40599469020e057a034c129023e033c08380990c2601a2058d3810de2041c092847b019e02c408f90212732364400a86fa8163033c083813b00421e6c9cc4069820e067404c813d00d1025e1ed813a811b0e4c0c9408b999e198463a407980a2025a035c08d011600b201ac397295e52b401a84650a26560201ac12f01de01ac07a94ad072e000c22f9581265e00d2035c155000603bc3e584de80c70eb4062405981ce0582024c7cf095e014a021c0e7019607d2014c239048900760598003803a05ac001401d837e000e09d80a9000618840af40038006422c09d811f000200740348ecf20fa002c0e18063025e01642f58049290251a401480b1050641348198225253e32046418c790dfa424200ec6170c2a415483b816f05d6134c03540038276002c00080431ff2481c00e8887220a479c001920f0092185c96d91888093047c4a381c3025e01640ec84f08007) (ReplayFast.packedGroup 6 0x31c2010c0290006159401680a1000200c400f802b00420e7c01980c300ae050435780cc80670bbc110923e804300a4001802d0142005c000803118ea333c1c0808b02aa007c0058053094a331402884f90a92010437e89a5134e24a446284c1010a0fac053809f004208b2018c02900060554050801f0016014c252813d0aae05d42e780ad04de04bc05f800d021203fc0658659014e008c0bd818502420fac2b28031198a05a4667403180060e7c06680c70149007e00180a1092205540ba81c500b2008c279801f0b9e00c40978d9102d6196434184a5026a0e946448cb1011232fa00fc0a102ea12440e28023003e364401a401f80060094b3180c3015d0006001802d002e01fc00080a1020e04e40088035011e481c014801f0055004601480108013000c000807f015602cc004402d802e00b4019817504f6064a019c215006500f60b18002806705d4012878b003600f400ec281003900b6016815d02ea00cc0c9815d02ea0076057827b0341001e014800700120072019c20b006600ec00d40338066006c01ec12909224ff4087805f133a069a017c0030002088a016c15d02ea00f2014c7770005008610688e703a608aa00ad2bd02ae04ec00a816b1f9e1bc48b64011816e033a001c0030306004200cc02f18850046008811f0006043400c819f01e6005c0008021015e05f406781fd007100860cf80f1023e03d40da802128d2013a010c0af01be012a00cc0110006124405880470922004408f80030032008404c817d01be03640d38769005a1e6c3d540198022000c0868175005204c40cc8019002e1244058802f999e01846454029800604340cc8011092202c40148375002e00642b1968b0c4e23c40c38c988053004400c8003021a06640088491016204542b18017187a0d8c6284011800604540088c4e804305c40be80988023000c0088183192d00460108375155623c467381871a0a224c01095e300ea027c0088c808043000c0868ccc800700a41e18003032500463428136801f0824010400380060044007802f003d00ee0318024803f02cc083801f008900be00880c100520f0c3e585cf006a04f4009c1550105003e3e5815500a6041c07394af295a04ec2f780650e4e4b448b68d27001e12c404186fa8023004c00180290786004405680031a0a00a40018189002e0ddc6f288ef029e36ec02d8e7c8027000c01480110312005c6be80131a6e016c63040118022000c6344013800600a409782750cb2318443a85d6802300a41e18003001a06646828565000600a41bb82ef0026030c0a086af192d00360aa804300220032010c68f246e2324b1287f304b2066439680c3025205ba005c7cd0f9600aa001c0b9023e00a4005800301e600fc0338021023e06fc0274021823e002c00180f3004200ec3b4802f016a01aa017c11f00ce0fd427685e925620234017403b823e002c00180f300ce0fd408283c300760f0c024826f009901261e1804d023e000c3c9879f02aa155c13a80af0df61f7c0c291428077066408f802102aa155c01c803b037a05b4a1481f903fe057c05180948077047c0cc807b0092036c03681f90c5e00ec026c0bb006900ee01d815d043e09d403e80e5115a0244427403f8c8e00a400b80b90016047c1e1800301e61e6c0008039807213b40cc400b82aa00fc005810700de047c026816721ea013a026c203023e02c40268139019e02bc080807300f201da037c10300a500fe01f80fb0206191c08581550aae047c03383f500de052419980a90fa20bfc075809481530554029406f8382071a01fc11f0216191c03780a902aa155c0a381450b5a1d6c03383f502f2028c01f817280df01bc01040b9a7d600a2003c007039d02de00381b2815b001c05c4031800e00c2000c201000102a609281948027004c00040a585a20002051c1252d610266003817e811b04947ad408981c20002042c0a300010206b1d800080eb50540004069824a11ea032c12525f1015e0648000809303a40004035800e0a22015c0071079005e00380168053001c00b802901423174014802b006a006400080a12c76322a01ac029014200ac0248275006a053c4cf8051999e022c63a81e71989012600c802a806b049408f81550aae1f2c082814b032a000c01a9282808704940aa816b0f9a155c0248767089212ac28d8170805700a40508ccc8053001c0c9802900561a9408880308057064c0628c69032603146278051032200ac02180330049010e0628c96805700040a9923b032203241d495ad02ee0d94093800f021e0092014c193005200ac0218051818a3412021c001018a54cc640402b818a313a014c0290002044435287cb01de006c0128063001e04ec08382011ff2137a014c0c518d1007600381cf24250026054920680030024000802b0786003401481b507ea0fdc00e812f0326014402180ce80a3049408388d4803b00040048107029a2f7c0288047003900a601583c3000200240148bdf00a2064c0838055829a011a014c683005200ac1e1800100120034083813b0f9a02bc067804d1006090c02183f7025654240c9816b07261bd4099402980560f0c0008009001a041c0a6813b0f9a02bc06794b100da1abc401840702d6015434181e300861bd401480a707ee0194095808d06d9015600381012166019a028c0070002))) (q (ReplayFast.packedGroup 4 0x400d8029001a041c004800b00a600149cc80ce800f000400b8007008d00360ab8001800200a4007801f001a009a00fc0011872006c3dc4007800603bc08d814d02c2120c03f81c9000d003e08380290036007c3968009004206640948025038a00ac007801b00420664004801f0e5a05c2010c0030362007a008c0112401007e000801b18ba007c34480ce803f007c00080250042523c1e58df106ea315463585cf1871007e00f80218742009200fc8ef246e1fcc01240118006000400884f918c2045402a8025003b000c00d8735188e33141ba809c8023002401b8005002200dc00480250b5e0374255852f02de0bdc12187e101ed004601b802900361fbc004803926ee04fc015800f80ba000400d93770a76005c62e8193027a0e842e7809318aa315c45a800f11dd00260088003000200740048017005e081c630401d8052006c004801f01ce035400e802a803f002402a401d830602f401a40098022005c27980088037043400d80970252028400e401380d2033c8a880e30ca2065a000c029000200b40ba80130046003401d40138052000c01680a1002e0004018801f001604f4010811b018200941d69493136a23340198c750026322c02b868f26d500ce00194931372217c1d68565130e00f41e688b5010231cc18a8c6f0cd2) (q (ReplayFast.packedGroup 2 0x1a2404d89511372217c01a901700e217dc00c40078052000c000801b020e00240028199002e045408b8007004a00ac39a801d09f2002c00880cf0d1225444d9928f10b20aa409393d1001a1aec043868500690036014801b000600040838009022a045c00580050332009439a802b24221e3437c80128017) (ReplayFast.packedGroup 0 0x400180290036041c00480050332001c0598015004a005c08a818f00d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41359 : (runProg 6 (evenMask 217) (s41359,get4 s41359 0) p41359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h84 h88 h99 h102 h103 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s41359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3245,Z6640,(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z4035 u72 72),Z7801,(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1774,(R (R Z4777 u72 72) u106 106),Z1774,Z1774⟩,⟨(R u49 Z2577 49),Z5612,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3397,Z6864,(R Z163 u12 12)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4148,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u103 (R (R Z2029 u99 99) u101 101) 103),(R (R Z4963 u12 12) u76 76),(R u103 (R (R Z2029 u99 99) u101 101) 103),(R u103 (R (R Z2029 u99 99) u101 101) 103)⟩,⟨(R u102 Z2777 102),Z5853,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3635,(R Z7258 u99 99),(R u65 Z446 65)⟩,⟨Z1402,(R Z4396 u106 106),Z1402,Z1402⟩,⟨Z2253,(R (R Z5052 u12 12) u76 76),Z2253,Z2253⟩,⟨Z2962,(R Z6168 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u80 Z757 80),Z3832,Z7590,(R u80 Z757 80)⟩,⟨(R u29 Z1509 29),(R Z4659 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2457 u16 16),Z5312,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3061,Z6432,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3298,Z6683,(R u65 Z27 65)⟩,⟨Z1101,(R (R Z4062 u12 12) u76 76),(R Z7836 u64 64),Z1101⟩,⟨Z1828,(R (R Z4861 u72 72) u106 106),Z1828,Z1828⟩,⟨Z2628,Z5668,Z2628,Z2628⟩⟩,⟨⟨Z249,Z3463,Z6960,Z249⟩,⟨Z1309,Z4199,Z1309,Z1309⟩,⟨(R u102 Z2070 102),(R (R Z4981 u12 12) u76 76),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u103 Z2823 103),Z5958,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3694,Z7355,(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1435 u20 20),Z4451,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u45 Z2300 45),Z5132,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2993 u106 106),Z6224,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3874,Z7705,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z4684,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2482,(R Z5466 u106 106),Z2482,Z2482⟩,⟨Z3086,Z6524,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3314,(R Z6770 u99 99),(R u1 Z44 1)⟩,⟨(R u88 Z1137 88),(R (R Z4082 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1858,(R (R Z4909 u12 12) u76 76),Z1858,Z1858⟩,⟨Z2671,(R Z5733 u106 106),Z2671,Z2671⟩⟩,⟨⟨(R Z294 u72 72),Z3527,(R Z7052 u64 64),(R Z294 u72 72)⟩,⟨Z1346,Z4248,Z1346,Z1346⟩,⟨Z2157,(R (R Z5001 u12 12) u76 76),Z2157,Z2157⟩,⟨(R (R Z2864 u24 24) u64 64),Z6008,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z557,Z3737,(R Z7387 u64 64),Z557⟩,⟨(R u29 Z1470 29),Z4508,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z5230,Z2329,Z2329⟩,⟨Z3017,Z6288,Z3017,Z3017⟩⟩,⟨⟨(R u84 Z924 84),Z3955,(R Z7734 u99 99),(R u84 Z924 84)⟩,⟨Z1604,Z4710,Z1604,Z1604⟩,⟨(R u113 Z2513 113),Z5516,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3103,Z6548,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3341,(R Z6839 u99 99),(R u1 Z92 1)⟩,⟨(R u88 Z1180 88),(R (R Z4111 u12 12) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u102 Z1967 102),(R (R (R Z4930 u12 12) u76 76) u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2749,Z5781,Z2749,Z2749⟩⟩,⟨⟨(R u103 Z345 103),Z3585,(R Z7141 u99 99),(R u103 Z345 103)⟩,⟨Z1370,Z4347,Z1370,Z1370⟩,⟨Z2225,(R (R (R Z5036 u12 12) u76 76) u106 106),Z2225,Z2225⟩,⟨(R u88 Z2884 88),Z6080,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z692 u16 16),Z3774,(R (R Z7538 u64 64) u99 99),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),Z4548,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),(R Z5293 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3041,Z6382,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z971 84),(R Z3998 u72 72),(R Z7770 u99 99),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z5575,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3199,(R Z6592 u99 99),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3258,(R Z6652 u64 64),(R u1 Z11 1)⟩,⟨(R u29 Z1044 29),(R Z4042 u72 72),Z7810,(R u29 Z1044 29)⟩,⟨Z1789,(R Z4814 u72 72),Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z5616,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3417,(R Z6868 u64 64),(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4168,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2049,(R (R Z4967 u12 12) u76 76),Z2049,Z2049⟩,⟨Z2787,Z5857,Z2787,Z2787⟩⟩,⟨⟨Z459,Z3644,Z7285,Z459⟩,⟨Z1407,Z4406,Z1407,Z1407⟩,⟨(R Z2266 u12 12),(R (R Z5056 u12 12) u76 76),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2967,Z6182,Z2967,Z2967⟩⟩,⟨⟨Z776,Z3850,(R Z7611 u64 64),Z776⟩,⟨(R u93 Z1529 93),(R Z4666 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5430,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3068,(R Z6446 u64 64),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3302,(R Z6700 u64 64),(R u65 Z31 65)⟩,⟨(R Z1117 u24 24),(R (R Z4066 u12 12) u76 76),Z7846,(R Z1117 u24 24)⟩,⟨Z1832,(R (R Z4885 u72 72) u106 106),Z1832,Z1832⟩,⟨(R Z2651 u20 20),(R Z5688 u106 106),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z261,Z3488,(R Z7003 u99 99),Z261⟩,⟨Z1322,Z4211,Z1322,Z1322⟩,⟨Z2107,(R (R Z4987 u12 12) u76 76),Z2107,Z2107⟩,⟨(R u103 Z2830 103),Z5988,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z524,Z3710,(R Z7364 u99 99),Z524⟩,⟨Z1440,Z4464,Z1440,Z1440⟩,⟨(R u45 Z2305 45),(R Z5176 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2997 u106 106),Z6238,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3878,Z7714,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z4691,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),(R Z5490 u106 106),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3090,(R Z6530 u64 64),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,Z6798,(R u65 Z64 65)⟩,⟨Z1148,(R (R (R Z4095 u12 12) u76 76) u106 106),Z1148,Z1148⟩,⟨Z1863,(R (R Z4915 u12 12) u76 76),Z1863,Z1863⟩,⟨Z2675,(R Z5737 u106 106),Z2675,Z2675⟩⟩,⟨⟨Z308,Z3536,(R Z7067 u64 64),Z308⟩,⟨Z1353,Z4314,Z1353,Z1353⟩,⟨Z2189,(R (R Z5007 u12 12) u76 76),Z2189,Z2189⟩,⟨Z2868,Z6020,Z2868,Z2868⟩⟩,⟨⟨(R Z561 u76 76),Z3758,(R Z7396 u64 64),(R Z561 u76 76)⟩,⟨(R u29 Z1475 29),(R Z4527 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2335 45),Z5242,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3023,(R Z6292 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z929,(R (R (R Z3976 u12 12) u72 72) u76 76),Z7742,Z929⟩,⟨(R (R Z1629 u16 16) u64 64),Z4715,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z5531,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6564,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3355,Z6845,(R u1 Z103 1)⟩,⟨(R u88 Z1184 88),(R (R Z4116 u12 12) u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R Z4934 u12 12) u76 76),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2762,Z5788,Z2762,Z2762⟩⟩,⟨⟨Z357,Z3595,(R Z7157 u64 64),Z357⟩,⟨Z1378,Z4354,Z1378,Z1378⟩,⟨(R Z2237 u99 99),(R (R (R Z5040 u12 12) u76 76) u106 106),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u49 Z2895 49),Z6096,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z709 80),Z3797,Z7542,(R u80 Z709 80)⟩,⟨(R u93 Z1496 93),Z4568,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),Z5299,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3045,Z6396,Z3045,Z3045⟩⟩,⟨⟨Z988,(R Z4009 u72 72),(R Z7776 u99 99),Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z5579,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3207,(R (R Z6599 u64 64) u99 99),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,Z6664,(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R Z4047 u72 72),Z7821,(R u93 Z1070 93)⟩,⟨Z1820,(R Z4827 u72 72),Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z5643,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z3451,(R Z6882 u64 64),Z194⟩,⟨Z1278,Z4179,Z1278,Z1278⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z4973 u12 12) u76 76),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2802,Z5864,Z2802,Z2802⟩⟩,⟨⟨Z478,Z3652,Z7313,Z478⟩,⟨Z1411,Z4418,Z1411,Z1411⟩,⟨Z2285,Z5110,Z2285,Z2285⟩,⟨Z2972,Z6196,Z2972,Z2972⟩⟩,⟨⟨(R u80 Z819 80),Z3856,(R Z7631 u64 64),(R u80 Z819 80)⟩,⟨(R u93 Z1533 93),(R Z4672 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2473,Z5441,Z2473,Z2473⟩,⟨(R Z3077 u64 64),Z6504,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3306,(R Z6712 u64 64),(R u1 Z36 1)⟩,⟨(R u88 Z1122 88),(R (R Z4071 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1836,(R Z4898 u72 72),Z1836,Z1836⟩,⟨Z2659,Z5698,Z2659,Z2659⟩⟩,⟨⟨(R Z272 u38 38),Z3495,Z7016,(R Z272 u38 38)⟩,⟨Z1330,(R Z4228 u106 106),Z1330,Z1330⟩,⟨(R Z2133 u106 106),(R (R Z4991 u12 12) u76 76),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2835,(R Z5996 u99 99),Z2835,Z2835⟩⟩,⟨⟨(R Z533 u12 12),Z3716,(R Z7368 u99 99),(R Z533 u12 12)⟩,⟨Z1446,(R Z4488 u106 106),Z1446,Z1446⟩,⟨(R u109 Z2316 109),Z5186,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3002,Z6252,Z3002,Z3002⟩⟩,⟨⟨Z883,Z3882,Z7724,Z883⟩,⟨(R u93 Z1582 93),Z4696,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z5498,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3095,(R Z6536 u99 99),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3323,(R Z6809 u99 99),(R u65 Z68 65)⟩,⟨Z1167,(R (R Z4100 u12 12) u76 76),Z1167,Z1167⟩,⟨(R Z1867 u99 99),(R (R Z4919 u12 12) u76 76),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2708 113),Z5750,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3559,(R Z7098 u99 99),(R Z322 u39 39)⟩,⟨Z1357,Z4322,Z1357,Z1357⟩,⟨Z2206,(R (R Z5011 u12 12) u76 76),Z2206,Z2206⟩,⟨Z2874,(R Z6027 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3762,Z7514,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z4535,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R Z5261 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3030,Z6360,Z3030,Z3030⟩⟩,⟨⟨(R Z958 u20 20),(R Z3983 u72 72),Z7748,(R Z958 u20 20)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z4724,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2522,Z5546,Z2522,Z2522⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6572 u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3373,(R Z6849 u99 99),(R u65 Z117 65)⟩,⟨Z1194,Z4122,Z1194,Z1194⟩,⟨(R u102 Z1976 102),(R (R Z4953 u12 12) u76 76),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2769,(R Z5843 u106 106),Z2769,Z2769⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3615,(R Z7169 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨Z1386,Z4367,Z1386,Z1386⟩,⟨(R Z2241 u99 99),(R (R Z5044 u12 12) u76 76),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u113 Z2933 113),Z6120,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z713 80),Z3820,Z7550,(R u80 Z713 80)⟩,⟨(R u29 Z1501 29),Z4584,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5303,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3049,Z6408,Z3049,Z3049⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4022 u72 72) u106 106),(R Z7785 u99 99),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R Z1735 u38 38),(R (R (R Z4747 u12 12) u72 72) u76 76),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2554 113),Z5593,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3232 u64 64),Z6608,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3294,Z6678,(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R (R Z4052 u12 12) u76 76),(R Z7829 u64 64),(R u93 Z1083 93)⟩,⟨Z1824,(R Z4837 u72 72),Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z5647,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3456,Z6925,(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z4186,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2062 103),(R (R Z4977 u12 12) u76 76),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2816 103),Z5868,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z502,Z3668,(R Z7331 u64 64),Z502⟩,⟨Z1417,Z4430,Z1417,Z1417⟩,⟨(R (R Z2292 u76 76) u106 106),Z5121,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2983,Z6212,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z3864,(R Z7697 u99 99),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1553,Z4678,Z1553,Z1553⟩,⟨Z2478,Z5452,Z2478,Z2478⟩,⟨Z3082,Z6514,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3310,Z6756,(R u1 Z40 1)⟩,⟨Z1131,(R (R Z4076 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1840,(R (R Z4904 u12 12) u76 76),Z1840,Z1840⟩,⟨(R u84 Z2667 84),Z5702,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z290,Z3501,Z7024,Z290⟩,⟨Z1341,Z4236,Z1341,Z1341⟩,⟨Z2151,(R (R Z4997 u12 12) u76 76),Z2151,Z2151⟩,⟨Z2846,Z6002,Z2846,Z2846⟩⟩,⟨⟨Z551,Z3724,(R Z7376 u64 64),Z551⟩,⟨(R u84 Z1454 84),Z4498,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2321 109),Z5223,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3009,Z6272,Z3009,Z3009⟩⟩,⟨⟨(R Z907 u20 20),Z3886,(R Z7729 u64 64),(R Z907 u20 20)⟩,⟨(R u93 Z1592 93),Z4704,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z5502,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3099,Z6542,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z88,Z3333,(R Z6830 u99 99),Z88⟩,⟨(R Z1172 u24 24),(R (R Z4106 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z1961 102),(R (R Z4924 u12 12) u76 76),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2734,(R Z5772 u106 106),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z341 103),Z3572,(R Z7137 u99 99),(R u103 Z341 103)⟩,⟨Z1362,Z4332,Z1362,Z1362⟩,⟨Z2212,(R (R Z5017 u12 12) u76 76),Z2212,Z2212⟩,⟨(R u88 Z2879 88),Z6052,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3767,(R Z7531 u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z4542,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2365 109),Z5271,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3034,Z6370,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z967 84),(R Z3992 u72 72),(R Z7758 u64 64),(R u84 Z967 84)⟩,⟨(R u80 Z1651 80),Z4732,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2526 49),(R Z5567 u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3181 u64 64),(R Z6580 u99 99),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3385,Z6856,(R Z139 u99 99)⟩,⟨(R u88 Z1231 88),Z4134,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u103 (R (R Z2024 u99 99) u101 101) 103),(R (R (R Z4959 u12 12) u76 76) u106 106),(R u103 (R (R Z2024 u99 99) u101 101) 103),(R u103 (R (R Z2024 u99 99) u101 101) 103)⟩,⟨Z2773,(R Z5848 u106 106),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z414 1),Z3619,(R Z7248 u99 99),(R u1 Z414 1)⟩,⟨Z1395,Z4378,Z1395,Z1395⟩,⟨Z2245,(R (R Z5048 u12 12) u76 76),Z2245,Z2245⟩,⟨Z2946,Z6140,Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),Z3826,Z7583,(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),(R Z4654 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5307,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3054,Z6420,Z3054,Z3054⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z4028 u72 72),(R (R Z7795 u64 64) u99 99),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1754,(R Z4754 u72 72),Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z5605,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3237,(R Z6626 u64 64),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3246,Z6644,(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z4036 u72 72),(R Z7802 u64 64),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z1786 u39 39),(R Z4782 u72 72),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2578 49),Z5613,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3399,Z6865,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4152,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2030,(R (R Z4964 u12 12) u76 76),Z2030,Z2030⟩,⟨(R u102 Z2779 102),Z5854,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3639,(R (R Z7264 u64 64) u99 99),(R u65 Z447 65)⟩,⟨Z1403,Z4399,Z1403,Z1403⟩,⟨Z2254,(R (R Z5053 u12 12) u76 76),Z2254,Z2254⟩,⟨Z2963,Z6170,Z2963,Z2963⟩⟩,⟨⟨(R u80 Z758 80),Z3842,(R Z7597 u99 99),(R u80 Z758 80)⟩,⟨(R u29 Z1510 29),(R Z4660 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5421,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3062,Z6436,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3299,Z6684,(R u65 Z28 65)⟩,⟨Z1102,(R (R Z4063 u12 12) u76 76),(R Z7841 u64 64),Z1102⟩,⟨Z1829,(R Z4862 u72 72),Z1829,Z1829⟩,⟨Z2645,Z5669,Z2645,Z2645⟩⟩,⟨⟨Z250,Z3464,(R Z6970 u64 64),Z250⟩,⟨Z1315,Z4200,Z1315,Z1315⟩,⟨Z2073,(R (R (R Z4984 u12 12) u76 76) u106 106),Z2073,Z2073⟩,⟨(R u103 Z2827 103),Z5968,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z510 u106 106),Z3706,(R Z7361 u64 64),(R Z510 u106 106)⟩,⟨(R (R Z1437 u12 12) u20 20),Z4452,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2301 45),Z5155,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2994,Z6228,Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3875,Z7706,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z4686,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z5469,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3087,Z6526,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3315,(R Z6778 u64 64),(R u1 Z45 1)⟩,⟨Z1139,(R (R Z4083 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1859,(R (R Z4910 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u84 Z2672 84),(R Z5734 u106 106),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z300,Z3528,(R Z7059 u99 99),Z300⟩,⟨Z1347,Z4250,Z1347,Z1347⟩,⟨Z2158,(R (R Z5002 u12 12) u76 76),Z2158,Z2158⟩,⟨(R (R Z2865 u24 24) u64 64),Z6010,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z558,Z3739,Z7390,Z558⟩,⟨(R u29 Z1471 29),Z4510,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z5232,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3018,(R Z6289 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u84 Z925 84),(R (R (R Z3973 u12 12) u72 72) u76 76),(R Z7735 u99 99),(R u84 Z925 84)⟩,⟨Z1606,Z4711,Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z5522,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3104,Z6550,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,Z6840,(R u1 Z100 1)⟩,⟨(R u88 Z1181 88),(R (R Z4112 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u102 Z1968 102),(R (R Z4931 u12 12) u76 76),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2752,Z5784,Z2752,Z2752⟩⟩,⟨⟨(R u103 Z346 103),Z3589,(R Z7143 u99 99),(R u103 Z346 103)⟩,⟨Z1374,Z4350,Z1374,Z1374⟩,⟨Z2231,(R (R (R Z5037 u12 12) u76 76) u106 106),Z2231,Z2231⟩,⟨(R u88 Z2885 88),Z6082,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z694 u16 16),Z3793,Z7539,(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),Z4550,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),(R Z5296 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3042,Z6384,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z972 84),(R Z4002 u72 72),(R Z7772 u99 99),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z5576,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3202,(R Z6596 u99 99),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3259,Z6654,(R u1 Z12 1)⟩,⟨(R u29 Z1050 29),(R Z4043 u72 72),(R Z7811 u64 64),(R u29 Z1050 29)⟩,⟨(R Z1791 u39 39),(R (R Z4819 u72 72) u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2588 49),(R Z5633 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3422,(R Z6873 u64 64),(R u84 Z177 84)⟩,⟨Z1254,Z4170,Z1254,Z1254⟩,⟨Z2050,(R (R Z4968 u12 12) u76 76),Z2050,Z2050⟩,⟨Z2789,Z5858,Z2789,Z2789⟩⟩,⟨⟨Z465,Z3647,(R Z7291 u64 64),Z465⟩,⟨Z1408,Z4407,Z1408,Z1408⟩,⟨Z2273,Z5067,Z2273,Z2273⟩,⟨Z2968,Z6184,Z2968,Z2968⟩⟩,⟨⟨(R u80 Z806 80),Z3852,(R Z7617 u64 64),(R u80 Z806 80)⟩,⟨(R u93 Z1530 93),(R Z4668 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2468 80),Z5433,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3072,(R Z6448 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3303,Z6704,(R u65 Z32 65)⟩,⟨(R Z1118 u24 24),(R (R Z4067 u12 12) u76 76),(R Z7848 u64 64),(R Z1118 u24 24)⟩,⟨Z1833,(R (R Z4886 u72 72) u106 106),Z1833,Z1833⟩,⟨(R Z2652 u20 20),Z5693,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z268,Z3489,(R Z7007 u99 99),Z268⟩,⟨Z1323,Z4216,Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R (R Z4988 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,Z5990,Z2831,Z2831⟩⟩,⟨⟨Z525,Z3712,(R Z7365 u99 99),Z525⟩,⟨(R u84 Z1441 84),Z4466,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2312 45),Z5180,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2998 u106 106),Z6240,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3879,Z7715,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),Z4692,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),(R Z5492 u106 106),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3091,(R Z6532 u64 64),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,Z6799,(R u65 Z65 65)⟩,⟨Z1160,(R (R (R Z4096 u12 12) u76 76) u106 106),Z1160,Z1160⟩,⟨Z1864,(R (R Z4916 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u49 Z2682 49),Z5738,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,Z3538,(R Z7086 u99 99),Z314⟩,⟨Z1354,Z4315,Z1354,Z1354⟩,⟨Z2197,(R (R Z5008 u12 12) u76 76),Z2197,Z2197⟩,⟨(R u88 Z2870 88),Z6024,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z562 u76 76),Z3759,(R Z7397 u64 64),(R Z562 u76 76)⟩,⟨(R u29 Z1476 29),Z4530,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2336 45),Z5253,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3026,Z6350,Z3026,Z3026⟩⟩,⟨⟨Z934,(R Z3978 u72 72),Z7745,Z934⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4716,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z5532,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6566 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3357,Z6846,(R u1 Z104 1)⟩,⟨Z1186,(R (R Z4118 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z4935 u12 12) u76 76),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u102 Z2763 102),(R Z5838 u106 106),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z360,Z3596,(R Z7162 u64 64),Z360⟩,⟨Z1380,Z4362,Z1380,Z1380⟩,⟨Z2238,(R (R (R Z5041 u12 12) u76 76) u106 106),Z2238,Z2238⟩,⟨(R u113 Z2921 113),(R Z6098 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z710 80),Z3799,Z7543,(R u80 Z710 80)⟩,⟨(R u93 Z1497 93),Z4576,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5300,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3046,(R Z6398 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z4010 u72 72),(R Z7779 u99 99),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1712,(R (R (R (R Z4744 u12 12) u72 72) u76 76) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z5580,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3208,(R (R Z6600 u64 64) u99 99),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3291,Z6668,(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R Z4048 u72 72),(R Z7822 u64 64),(R u93 Z1076 93)⟩,⟨Z1821,(R Z4828 u72 72),Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z5644,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3452,(R Z6883 u64 64),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z4180,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z4974 u12 12) u76 76),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2805,Z5865,Z2805,Z2805⟩⟩,⟨⟨(R Z480 u12 12),Z3656,Z7318,(R Z480 u12 12)⟩,⟨Z1412,Z4420,Z1412,Z1412⟩,⟨(R Z2289 u106 106),Z5113,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z2973,(R Z6200 u99 99),Z2973,Z2973⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z3857,Z7689,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1534 93),Z4674,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2474 80),(R Z5447 u106 106),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3079,Z6505,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3307,(R Z6730 u64 64),(R u1 Z37 1)⟩,⟨(R u88 Z1124 88),(R (R Z4072 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1837,(R Z4899 u72 72),Z1837,Z1837⟩,⟨Z2662,Z5699,Z2662,Z2662⟩⟩,⟨⟨Z281,Z3496,Z7019,Z281⟩,⟨Z1333,Z4231,Z1333,Z1333⟩,⟨Z2144,(R (R Z4992 u12 12) u76 76),Z2144,Z2144⟩,⟨Z2840,Z5998,Z2840,Z2840⟩⟩,⟨⟨(R Z534 u12 12),Z3718,(R (R Z7369 u64 64) u99 99),(R Z534 u12 12)⟩,⟨(R u84 Z1448 84),Z4490,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2317 109),Z5212,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3003,Z6256,Z3003,Z3003⟩⟩,⟨⟨(R Z904 u20 20),Z3883,Z7725,(R Z904 u20 20)⟩,⟨(R u93 Z1583 93),Z4698,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),Z5499,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3096,Z6538,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3324,Z6811,(R u65 Z69 65)⟩,⟨(R Z1169 u24 24),(R (R Z4102 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1868 u99 99),(R (R Z4920 u12 12) u76 76),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u113 Z2714 113),Z5752,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3561,(R Z7119 u99 99),(R Z323 u39 39)⟩,⟨Z1358,Z4326,Z1358,Z1358⟩,⟨Z2209,(R (R (R Z5014 u12 12) u76 76) u106 106),Z2209,Z2209⟩,⟨(R u88 Z2875 88),(R Z6028 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3763,(R Z7521 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z4536,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),Z5264,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3031,Z6364,Z3031,Z3031⟩⟩,⟨⟨(R Z959 u20 20),(R Z3984 u72 72),Z7751,(R Z959 u20 20)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z4726,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2523 49),Z5547,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3158,(R Z6574 u99 99),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3375,(R Z6850 u99 99),(R u65 Z125 65)⟩,⟨Z1200,Z4124,Z1200,Z1200⟩,⟨(R u103 Z2011 103),(R (R Z4954 u12 12) u76 76),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u102 Z2770 102),(R Z5844 u106 106),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3616,(R Z7171 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨Z1390,Z4368,Z1390,Z1390⟩,⟨Z2242,(R (R Z5045 u12 12) u76 76),Z2242,Z2242⟩,⟨(R u113 Z2934 113),Z6128,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z722,Z3823,(R Z7551 u64 64),Z722⟩,⟨(R u29 Z1502 29),Z4588,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),Z5304,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3050,Z6412,Z3050,Z3050⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4023 u72 72) u106 106),(R (R Z7786 u64 64) u99 99),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1736,(R (R (R Z4748 u12 12) u72 72) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z5595,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3233 u64 64),Z6610,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3295,Z6680,(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),(R (R Z4054 u12 12) u76 76),(R Z7831 u64 64),(R u93 Z1088 93)⟩,⟨Z1825,(R Z4839 u72 72),Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z5650,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3458,Z6930,(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z4188,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2064 103),(R (R Z4978 u12 12) u76 76),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2819 103),Z5938,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z506 u76 76),Z3689,(R Z7344 u99 99),(R Z506 u76 76)⟩,⟨Z1420,(R Z4442 u106 106),Z1420,Z1420⟩,⟨(R Z2293 u76 76),Z5123,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2985,Z6214,Z2985,Z2985⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3866,(R Z7698 u99 99),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),Z4679,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2479 80),(R Z5457 u106 106),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3083,Z6516,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3311,Z6757,(R u1 Z41 1)⟩,⟨(R u88 Z1133 88),(R (R Z4078 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1855,(R (R Z4906 u12 12) u76 76),Z1855,Z1855⟩,⟨Z2668,Z5705,Z2668,Z2668⟩⟩,⟨⟨(R u102 Z291 102),Z3503,Z7029,(R u102 Z291 102)⟩,⟨Z1342,Z4239,Z1342,Z1342⟩,⟨Z2152,(R (R Z4998 u12 12) u76 76),Z2152,Z2152⟩,⟨Z2852,Z6003,Z2852,Z2852⟩⟩,⟨⟨Z554,Z3729,Z7377,Z554⟩,⟨(R u84 Z1457 84),Z4499,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2323 109),Z5225,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3011,Z6274,Z3011,Z3011⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z3899 u12 12) u76 76),(R Z7731 u64 64),(R u84 Z920 84)⟩,⟨(R u93 Z1593 93),Z4706,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z5507,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3100,Z6543,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3335,Z6832,(R u1 Z89 1)⟩,⟨(R u88 Z1175 88),(R (R Z4107 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u102 Z1962 102),(R (R Z4925 u12 12) u76 76),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2736,Z5776,Z2736,Z2736⟩⟩,⟨⟨(R u103 Z342 103),Z3575,(R Z7138 u99 99),(R u103 Z342 103)⟩,⟨Z1365,(R Z4342 u106 106),Z1365,Z1365⟩,⟨Z2218,(R (R Z5018 u12 12) u76 76),Z2218,Z2218⟩,⟨(R u88 Z2881 88),Z6060,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3769,(R Z7532 u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z4544,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,Z5272,Z2382,Z2382⟩,⟨Z3035,Z6372,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z968 84),(R Z3994 u72 72),Z7761,(R u84 Z968 84)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2527 49),(R Z5570 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3182 u64 64),(R Z6582 u99 99),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3392,Z6857,Z141⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4136,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u103 (R (R Z2025 u99 99) u101 101) 103),(R (R Z4960 u12 12) u76 76),(R u103 (R (R Z2025 u99 99) u101 101) 103),(R u103 (R (R Z2025 u99 99) u101 101) 103)⟩,⟨(R u102 Z2774 102),(R Z5849 u106 106),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3620,Z7249,(R u65 Z434 65)⟩,⟨Z1396,Z4380,Z1396,Z1396⟩,⟨Z2247,(R (R Z5049 u12 12) u76 76),Z2247,Z2247⟩,⟨Z2953,Z6148,Z2953,Z2953⟩⟩,⟨⟨(R Z748 u16 16),Z3827,Z7584,(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),(R Z4655 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2424 109),Z5308,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3055,Z6424,Z3055,Z3055⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R Z4030 u72 72),(R (R Z7796 u64 64) u99 99),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u102 Z1757 102),(R Z4758 u72 72),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2574,Z5606,Z2574,Z2574⟩,⟨Z3242,(R Z6628 u64 64),Z3242,Z3242⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3254,Z6648,(R u1 Z8 1)⟩,⟨(R u84 Z1039 84),(R Z4038 u72 72),Z7805,(R u84 Z1039 84)⟩,⟨(R Z1787 u39 39),(R (R Z4806 u72 72) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2579 49),Z5614,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3412,Z6866,(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 Z1242 88),(R Z4163 u106 106),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2047,(R (R Z4965 u12 12) u76 76),Z2047,Z2047⟩,⟨(R u102 Z2780 102),Z5855,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3641,(R Z7271 u64 64),(R u65 Z452 65)⟩,⟨Z1404,Z4402,Z1404,Z1404⟩,⟨Z2256,(R (R Z5054 u12 12) u76 76),Z2256,Z2256⟩,⟨Z2964,Z6172,Z2964,Z2964⟩⟩,⟨⟨(R u80 Z759 80),Z3843,(R Z7598 u99 99),(R u80 Z759 80)⟩,⟨(R u93 Z1527 93),(R Z4662 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5426,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3066,Z6440,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3300,(R Z6688 u64 64),(R u65 Z29 65)⟩,⟨Z1114,(R (R Z4064 u12 12) u76 76),(R Z7842 u64 64),Z1114⟩,⟨Z1830,(R Z4864 u72 72),Z1830,Z1830⟩,⟨Z2649,Z5670,Z2649,Z2649⟩⟩,⟨⟨Z255,Z3465,(R Z6991 u64 64),Z255⟩,⟨Z1316,Z4206,Z1316,Z1316⟩,⟨Z2083,(R (R Z4985 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2828,Z5976,Z2828,Z2828⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3707,(R Z7362 u99 99),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1438 u12 12) u20 20),Z4456,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2302 45),(R Z5172 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2995 u106 106),(R Z6230 u64 64),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3876,Z7709,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),Z4687,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),Z5472,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3088,Z6528,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3316,Z6796,(R u65 Z62 65)⟩,⟨Z1141,(R (R Z4084 u12 12) u76 76),Z1141,Z1141⟩,⟨Z1861,(R (R Z4911 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u84 Z2673 84),(R Z5735 u106 106),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z302,Z3531,Z7061,Z302⟩,⟨Z1349,Z4251,Z1349,Z1349⟩,⟨Z2159,(R (R (R Z5005 u12 12) u76 76) u106 106),Z2159,Z2159⟩,⟨(R (R Z2866 u24 24) u64 64),Z6012,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z3741,(R Z7391 u64 64),(R Z559 u76 76)⟩,⟨(R u29 Z1472 29),Z4516,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2332 45),Z5233,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3020,(R Z6290 u64 64),Z3020,Z3020⟩⟩,⟨⟨Z926,(R (R (R Z3974 u12 12) u72 72) u76 76),(R (R Z7740 u64 64) u99 99),Z926⟩,⟨(R (R Z1627 u16 16) u24 24),Z4712,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2515 113),Z5526,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3105,Z6552,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,Z6841,(R u1 Z101 1)⟩,⟨(R u88 Z1182 88),(R (R Z4114 u12 12) u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u102 Z1969 102),(R (R Z4932 u12 12) u76 76),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2755 u38 38),Z5785,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R Z347 u72 72),Z3591,(R (R Z7144 u64 64) u99 99),(R Z347 u72 72)⟩,⟨Z1375,Z4351,Z1375,Z1375⟩,⟨Z2234,(R (R (R Z5038 u12 12) u76 76) u106 106),Z2234,Z2234⟩,⟨(R u88 Z2886 88),Z6084,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z695 u16 16),Z3794,Z7540,(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),Z4551,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),(R Z5297 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3043,Z6388,Z3043,Z3043⟩⟩,⟨⟨Z979,(R Z4006 u72 72),(R Z7774 u99 99),Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z5577,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3205,(R (R Z6597 u64 64) u99 99),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3260,Z6656,(R u1 Z16 1)⟩,⟨(R u29 Z1051 29),(R Z4044 u72 72),(R Z7816 u64 64),(R u29 Z1051 29)⟩,⟨Z1818,(R Z4821 u72 72),Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R Z5635 u106 106),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3427,Z6876,(R u84 Z183 84)⟩,⟨(R u29 Z1255 29),Z4174,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2051 u38 38) u39 39),(R (R Z4969 u12 12) u76 76),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2791,Z5859,Z2791,Z2791⟩⟩,⟨⟨Z466,Z3649,(R Z7311 u99 99),Z466⟩,⟨Z1409,Z4414,Z1409,Z1409⟩,⟨Z2274,Z5068,Z2274,Z2274⟩,⟨Z2969,Z6190,Z2969,Z2969⟩⟩,⟨⟨(R u80 Z807 80),Z3854,Z7625,(R u80 Z807 80)⟩,⟨(R u93 Z1531 93),(R Z4670 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2470 80),(R Z5436 u106 106),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3073 u64 64),Z6496,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3304,(R Z6706 u64 64),(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),(R (R Z4068 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1834,(R (R Z4887 u72 72) u106 106),Z1834,Z1834⟩,⟨(R Z2653 u20 20),Z5694,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R Z269 u38 38),Z3491,(R (R Z7008 u64 64) u99 99),(R Z269 u38 38)⟩,⟨Z1327,(R Z4226 u106 106),Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R (R Z4989 u12 12) u76 76),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),Z5992,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z530,Z3713,(R Z7366 u99 99),Z530⟩,⟨Z1443,Z4470,Z1443,Z1443⟩,⟨(R u109 Z2313 109),Z5182,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,Z6244,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3880,(R Z7717 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),Z4694,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2497 49),Z5495,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3092,(R Z6533 u99 99),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,(R Z6805 u64 64),(R u65 Z66 65)⟩,⟨Z1161,(R (R Z4098 u12 12) u76 76),Z1161,Z1161⟩,⟨(R Z1865 u99 99),(R (R Z4917 u12 12) u76 76),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u49 Z2687 49),Z5743,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z317,Z3540,Z7087,Z317⟩,⟨Z1355,Z4316,Z1355,Z1355⟩,⟨Z2198,(R (R Z5009 u12 12) u76 76),Z2198,Z2198⟩,⟨Z2871,(R Z6025 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z563 u76 76),Z3760,Z7490,(R Z563 u76 76)⟩,⟨(R u29 Z1477 29),Z4531,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),Z5254,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3028,Z6352,Z3028,Z3028⟩⟩,⟨⟨Z936,(R Z3980 u72 72),Z7746,Z936⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4718,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R Z5544 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6568 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3359,(R Z6847 u64 64),(R u65 Z115 65)⟩,⟨Z1190,(R (R Z4119 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z4936 u12 12) u76 76),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z2764,(R Z5839 u106 106),Z2764,Z2764⟩⟩,⟨⟨Z366,Z3613,Z7165,Z366⟩,⟨Z1382,Z4364,Z1382,Z1382⟩,⟨(R Z2239 u99 99),(R (R Z5042 u12 12) u76 76),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u113 Z2927 113),(R Z6100 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z711 80),Z3800,Z7544,(R u80 Z711 80)⟩,⟨(R u93 Z1499 93),Z4578,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z5301,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3047,(R Z6400 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4011 u72 72),(R Z7780 u99 99),(R u84 Z1019 84)⟩,⟨Z1727,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1727,Z1727⟩,⟨(R u113 Z2552 113),Z5586,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3209,Z6602,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3292,(R Z6672 u64 64),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R (R Z4050 u12 12) u76 76),Z7825,(R u93 Z1077 93)⟩,⟨Z1822,(R Z4834 u72 72),Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z5645,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3454,Z6890,(R u1 Z206 1)⟩,⟨(R u93 Z1286 93),Z4182,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R Z4975 u12 12) u76 76),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R Z2808 u39 39),Z5866,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z483 u12 12),Z3661,(R Z7319 u64 64),(R Z483 u12 12)⟩,⟨Z1413,Z4422,Z1413,Z1413⟩,⟨(R (R Z2290 u76 76) u106 106),Z5114,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2976,Z6204,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3860,Z7690,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),Z4675,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2476 80),Z5449,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3080,Z6508,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3308,Z6754,(R u1 Z38 1)⟩,⟨(R u88 Z1125 88),(R (R Z4074 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1838,(R Z4900 u72 72),Z1838,Z1838⟩,⟨(R u84 Z2663 84),Z5700,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u102 Z282 102),Z3498,Z7020,(R u102 Z282 102)⟩,⟨Z1336,Z4234,Z1336,Z1336⟩,⟨Z2147,(R (R (R Z4995 u12 12) u76 76) u106 106),Z2147,Z2147⟩,⟨Z2841,Z6000,Z2841,Z2841⟩⟩,⟨⟨(R Z536 u12 12),Z3719,Z7370,(R Z536 u12 12)⟩,⟨(R u84 Z1450 84),Z4494,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2318 109),Z5217,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3005,(R Z6260 u99 99),Z3005,Z3005⟩⟩,⟨⟨(R Z905 u20 20),Z3884,(R Z7726 u64 64),(R Z905 u20 20)⟩,⟨(R u93 Z1590 93),Z4700,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z5500,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3097,Z6540,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,(R Z6817 u64 64),(R u65 Z70 65)⟩,⟨(R Z1170 u24 24),(R (R Z4103 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1869 u99 99),(R (R Z4922 u12 12) u76 76),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2720 113),(R Z5768 u106 106),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3564,(R Z7127 u64 64),(R Z326 u39 39)⟩,⟨Z1359,Z4327,Z1359,Z1359⟩,⟨Z2210,(R (R Z5015 u12 12) u76 76),Z2210,Z2210⟩,⟨(R u88 Z2876 88),Z6030,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3764,Z7523,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z4538,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5266,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3032,(R Z6366 u99 99),Z3032,Z3032⟩⟩,⟨⟨(R Z960 u20 20),(R Z3990 u72 72),Z7752,(R Z960 u20 20)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z4728,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2524 49),Z5550,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3179 u64 64),(R Z6576 u99 99),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3382,(R Z6853 u99 99),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4130,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u103 Z2012 103),(R (R Z4955 u12 12) u76 76),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2771,(R Z5845 u106 106),Z2771,Z2771⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3617,Z7207,(R (R Z379 u16 16) u24 24)⟩,⟨Z1393,Z4374,Z1393,Z1393⟩,⟨Z2243,(R (R Z5046 u12 12) u76 76),Z2243,Z2243⟩,⟨(R u113 Z2939 113),(R Z6136 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z724,Z3824,Z7559,Z724⟩,⟨(R u29 Z1503 29),(R Z4651 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),Z5305,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3051,(R Z6414 u99 99),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4026 u72 72),(R Z7789 u99 99),(R u84 Z1023 84)⟩,⟨(R u102 Z1750 102),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2556 113),Z5598,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3234 u64 64),Z6616,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3296,Z6681,(R u65 Z25 65)⟩,⟨Z1091,(R (R Z4055 u12 12) u76 76),(R Z7832 u64 64),Z1091⟩,⟨Z1826,(R (R Z4852 u72 72) u106 106),Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z5658,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z244 u101 101),Z3460,(R Z6931 u64 64),(R Z244 u101 101)⟩,⟨Z1304,Z4194,Z1304,Z1304⟩,⟨(R u102 Z2067 102),(R (R Z4979 u12 12) u76 76),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u103 Z2821 103),Z5942,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3690,(R Z7352 u64 64),(R (R Z507 u76 76) u106 106)⟩,⟨Z1426,Z4446,Z1426,Z1426⟩,⟨(R (R Z2294 u76 76) u106 106),Z5124,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2987,Z6216,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3868,(R Z7702 u99 99),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),Z4680,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2480 80),Z5459,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3084,Z6520,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3312,(R Z6763 u64 64),(R u1 Z42 1)⟩,⟨(R u88 Z1134 88),(R (R Z4079 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1856,(R (R Z4907 u12 12) u76 76),Z1856,Z1856⟩,⟨(R u84 Z2669 84),Z5713,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u102 Z292 102),Z3505,(R Z7035 u64 64),(R u102 Z292 102)⟩,⟨Z1343,Z4244,Z1343,Z1343⟩,⟨Z2153,(R (R Z4999 u12 12) u76 76),Z2153,Z2153⟩,⟨(R Z2861 u64 64),Z6004,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z555,Z3733,(R Z7382 u64 64),Z555⟩,⟨(R Z1462 u76 76),Z4502,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2324 109),(R Z5228 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3012,Z6276,Z3012,Z3012⟩⟩,⟨⟨(R u84 Z922 84),(R Z3946 u106 106),(R Z7732 u64 64),(R u84 Z922 84)⟩,⟨(R u93 Z1594 93),Z4707,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z5508,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3101,Z6544,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3337,Z6833,(R u1 Z90 1)⟩,⟨(R u88 Z1177 88),(R (R Z4108 u12 12) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u102 Z1963 102),(R (R Z4926 u12 12) u76 76),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2743,Z5777,Z2743,Z2743⟩⟩,⟨⟨Z343,Z3581,(R Z7139 u99 99),Z343⟩,⟨Z1368,(R Z4343 u106 106),Z1368,Z1368⟩,⟨Z2219,(R (R Z5019 u12 12) u76 76),Z2219,Z2219⟩,⟨(R u88 Z2882 88),(R Z6068 u99 99),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z671,Z3771,(R Z7533 u99 99),Z671⟩,⟨(R u93 Z1490 93),Z4546,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z5273,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3037,Z6376,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z969 84),(R Z3995 u72 72),(R Z7762 u64 64),(R u84 Z969 84)⟩,⟨Z1659,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1659,Z1659⟩,⟨(R u49 Z2528 49),(R Z5571 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3183,(R Z6584 u99 99),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z148,Z3393,(R Z6862 u64 64),Z148⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4140,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u103 (R (R Z2026 u99 99) u101 101) 103),(R (R Z4961 u12 12) u76 76),(R u103 (R (R Z2026 u99 99) u101 101) 103),(R u103 (R (R Z2026 u99 99) u101 101) 103)⟩,⟨Z2775,(R Z5851 u106 106),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z440 65),Z3632,Z7250,(R u65 Z440 65)⟩,⟨Z1400,Z4384,Z1400,Z1400⟩,⟨Z2248,(R (R Z5050 u12 12) u76 76),Z2248,Z2248⟩,⟨Z2958,Z6150,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z755 80),Z3829,Z7585,(R u80 Z755 80)⟩,⟨(R u29 Z1507 29),(R Z4656 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z5310,Z2435,Z2435⟩,⟨Z3056,Z6428,Z3056,Z3056⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4032 u72 72),Z7797,(R u84 Z1029 84)⟩,⟨(R Z1762 u106 106),(R Z4766 u72 72),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2575,(R Z5610 u106 106),Z2575,Z2575⟩,⟨Z3243,Z6632,Z3243,Z3243⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3255,(R Z6650 u64 64),(R u1 Z10 1)⟩,⟨Z1042,(R Z4039 u72 72),(R Z7807 u64 64),Z1042⟩,⟨(R Z1788 u39 39),(R Z4811 u72 72),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),Z5615,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3413,Z6867,(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z4164 u106 106),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2048,(R (R Z4966 u12 12) u76 76),Z2048,Z2048⟩,⟨Z2782,Z5856,Z2782,Z2782⟩⟩,⟨⟨Z455,Z3642,(R Z7277 u64 64),Z455⟩,⟨Z1406,Z4404,Z1406,Z1406⟩,⟨Z2259,(R (R Z5055 u12 12) u76 76),Z2259,Z2259⟩,⟨Z2965,Z6180,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z760 80),Z3847,(R (R Z7604 u64 64) u99 99),(R u80 Z760 80)⟩,⟨(R u93 Z1528 93),(R Z4664 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5429,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3067,Z6444,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3301,Z6692,(R u65 Z30 65)⟩,⟨(R Z1116 u24 24),(R (R Z4065 u12 12) u76 76),Z7844,(R Z1116 u24 24)⟩,⟨Z1831,(R Z4867 u72 72),Z1831,Z1831⟩,⟨(R Z2650 u20 20),Z5671,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z259,Z3467,(R Z7002 u99 99),Z259⟩,⟨Z1321,Z4210,Z1321,Z1321⟩,⟨(R u45 Z2084 45),(R (R Z4986 u12 12) u76 76),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2829 103),Z5980,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z512,Z3708,(R Z7363 u99 99),Z512⟩,⟨(R (R Z1439 u12 12) u20 20),Z4458,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2304 45),(R Z5173 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2996 u106 106),(R Z6232 u64 64),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3877,(R Z7711 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),Z4688,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),(R Z5489 u106 106),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3089,(R Z6529 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R Z6797 u99 99),(R u65 Z63 65)⟩,⟨Z1146,(R (R (R Z4094 u12 12) u76 76) u106 106),Z1146,Z1146⟩,⟨Z1862,(R (R (R Z4914 u12 12) u76 76) u106 106),Z1862,Z1862⟩,⟨(R u84 Z2674 84),(R Z5736 u106 106),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z306,Z3533,Z7066,Z306⟩,⟨Z1350,Z4252,Z1350,Z1350⟩,⟨Z2161,(R (R Z5006 u12 12) u76 76),Z2161,Z2161⟩,⟨Z2867,Z6016,Z2867,Z2867⟩⟩,⟨⟨(R Z560 u76 76),Z3756,(R Z7394 u64 64),(R Z560 u76 76)⟩,⟨(R u29 Z1474 29),(R Z4526 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z5237,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3021,(R Z6291 u64 64),Z3021,Z3021⟩⟩,⟨⟨Z927,(R (R (R Z3975 u12 12) u72 72) u76 76),Z7741,Z927⟩,⟨(R (R Z1628 u24 24) u64 64),Z4714,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),Z5527,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6560,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3353,Z6842,(R u1 Z102 1)⟩,⟨(R u88 Z1183 88),(R (R Z4115 u12 12) u76 76),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z4933 u12 12) u76 76),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R Z2757 u38 38),Z5787,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z354,Z3594,Z7156,Z354⟩,⟨Z1376,Z4352,Z1376,Z1376⟩,⟨(R Z2236 u99 99),(R (R (R Z5039 u12 12) u76 76) u106 106),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2887,Z6092,Z2887,Z2887⟩⟩,⟨⟨(R u80 Z708 80),Z3795,Z7541,(R u80 Z708 80)⟩,⟨(R u93 Z1495 93),Z4552,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2398 45),Z5298,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3044,Z6392,Z3044,Z3044⟩⟩,⟨⟨Z980,(R Z4007 u72 72),(R (R Z7775 u64 64) u99 99),Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z5578,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3206,(R (R Z6598 u64 64) u99 99),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3261,Z6660,(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),(R Z4046 u72 72),(R Z7817 u64 64),(R u29 Z1057 29)⟩,⟨Z1819,(R Z4824 u72 72),Z1819,Z1819⟩,⟨(R u49 Z2590 49),Z5638,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3428,(R Z6877 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1261 29),Z4176,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2052 u38 38) u39 39),(R (R (R Z4972 u12 12) u76 76) u106 106),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2796,Z5863,Z2796,Z2796⟩⟩,⟨⟨Z477,Z3651,Z7312,Z477⟩,⟨Z1410,Z4416,Z1410,Z1410⟩,⟨Z2276,Z5109,Z2276,Z2276⟩,⟨Z2970,Z6192,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z813 80),Z3855,(R Z7626 u64 64),(R u80 Z813 80)⟩,⟨(R u93 Z1532 93),(R Z4671 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2471 80),Z5438,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3075 u64 64),(R Z6500 u99 99),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3305,(R Z6708 u64 64),Z35⟩,⟨(R Z1121 u24 24),(R (R Z4070 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1835,(R (R Z4888 u72 72) u106 106),Z1835,Z1835⟩,⟨(R Z2654 u20 20),Z5697,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z270 u38 38),Z3493,(R Z7015 u64 64),(R Z270 u38 38)⟩,⟨Z1329,(R Z4227 u106 106),Z1329,Z1329⟩,⟨(R u109 Z2128 109),(R (R Z4990 u12 12) u76 76),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),(R Z5994 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z531,Z3715,(R Z7367 u99 99),Z531⟩,⟨(R u84 Z1444 84),Z4474,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2314 109),Z5183,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3000,Z6250,Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3881,(R Z7722 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z4695,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2502 49),Z5496,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3094,(R Z6534 u99 99),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3322,Z6808,(R u65 Z67 65)⟩,⟨Z1165,(R (R Z4099 u12 12) u76 76),Z1165,Z1165⟩,⟨(R Z1866 u99 99),(R (R Z4918 u12 12) u76 76),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u49 Z2693 49),Z5748,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z321,Z3542,(R Z7094 u64 64),Z321⟩,⟨Z1356,Z4318,Z1356,Z1356⟩,⟨Z2199,(R (R Z5010 u12 12) u76 76),Z2199,Z2199⟩,⟨(R u88 Z2873 88),(R Z6026 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z564,Z3761,Z7493,Z564⟩,⟨(R u29 Z1483 29),Z4534,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5255,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3029,Z6358,Z3029,Z3029⟩⟩,⟨⟨(R Z957 u20 20),(R Z3982 u72 72),(R Z7747 u64 64),(R Z957 u20 20)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4719,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z5545,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6570 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3372,(R Z6848 u99 99),(R u65 Z116 65)⟩,⟨Z1193,(R (R Z4120 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z4952 u12 12) u76 76),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u102 Z2768 102),(R Z5840 u106 106),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3614,(R Z7166 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨Z1383,Z4366,Z1383,Z1383⟩,⟨(R Z2240 u99 99),(R (R Z5043 u12 12) u76 76),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u113 Z2928 113),Z6116,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z712 80),Z3813,(R Z7545 u64 64),(R u80 Z712 80)⟩,⟨Z1500,Z4580,Z1500,Z1500⟩,⟨(R u109 Z2412 109),Z5302,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3048,Z6406,Z3048,Z3048⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R Z4012 u72 72),(R (R Z7781 u64 64) u99 99),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R Z1734 u38 38),(R (R (R Z4746 u12 12) u72 72) u76 76),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2553 113),Z5588,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3211,Z6604,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3293,Z6674,(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),(R (R Z4051 u12 12) u76 76),(R Z7826 u64 64),(R u93 Z1082 93)⟩,⟨Z1823,(R Z4835 u72 72),Z1823,Z1823⟩,⟨(R u113 Z2605 113),Z5646,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3455,(R Z6923 u99 99),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z4184,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2061 103),(R (R Z4976 u12 12) u76 76),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2810 u39 39),Z5867,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z491,Z3666,(R Z7323 u99 99),Z491⟩,⟨Z1414,Z4426,Z1414,Z1414⟩,⟨(R (R Z2291 u76 76) u106 106),Z5117,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2979,Z6208,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3861,(R Z7696 u64 64),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1536 93),Z4676,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2477 80),Z5451,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3081,Z6512,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3309,(R Z6755 u99 99),(R u1 Z39 1)⟩,⟨Z1128,(R (R Z4075 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1839,(R Z4903 u72 72),Z1839,Z1839⟩,⟨Z2665,Z5701,Z2665,Z2665⟩⟩,⟨⟨(R u102 Z283 102),Z3500,(R Z7021 u64 64),(R u102 Z283 102)⟩,⟨Z1337,Z4235,Z1337,Z1337⟩,⟨Z2150,(R (R Z4996 u12 12) u76 76),Z2150,Z2150⟩,⟨Z2843,Z6001,Z2843,Z2843⟩⟩,⟨⟨Z550,Z3722,Z7375,Z550⟩,⟨Z1452,Z4496,Z1452,Z1452⟩,⟨(R u109 Z2320 109),Z5219,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3006,Z6268,Z3006,Z3006⟩⟩,⟨⟨(R Z906 u20 20),Z3885,Z7727,(R Z906 u20 20)⟩,⟨(R u93 Z1591 93),Z4702,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),Z5501,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3098,Z6541,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3331,Z6829,(R u65 Z71 65)⟩,⟨(R Z1171 u24 24),(R (R Z4104 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z4923 u12 12) u76 76),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2731 u101 101),(R Z5770 u106 106),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z340,Z3566,(R Z7128 u99 99),Z340⟩,⟨Z1360,Z4328,Z1360,Z1360⟩,⟨Z2211,(R (R Z5016 u12 12) u76 76),Z2211,Z2211⟩,⟨Z2877,Z6036,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3765,Z7524,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z4539,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z5270 u106 106),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3033,(R Z6368 u99 99),Z3033,Z3033⟩⟩,⟨⟨Z962,(R Z3991 u72 72),(R Z7753 u64 64),Z962⟩,⟨(R u88 Z1650 88),Z4730,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2525 49),(R Z5566 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3180 u64 64),(R Z6578 u99 99),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3384,(R (R Z6855 u64 64) u99 99),(R u65 Z128 65)⟩,⟨(R u88 Z1229 88),Z4132,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2013 103),(R (R Z4956 u12 12) u76 76),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u102 Z2772 102),(R Z5846 u106 106),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3618,(R Z7247 u64 64),(R u1 Z408 1)⟩,⟨Z1394,Z4375,Z1394,Z1394⟩,⟨Z2244,(R (R Z5047 u12 12) u76 76),Z2244,Z2244⟩,⟨Z2942,Z6138,Z2942,Z2942⟩⟩,⟨⟨(R Z745 u16 16),Z3825,(R Z7565 u64 64),(R Z745 u16 16)⟩,⟨(R u29 Z1504 29),(R Z4652 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5306,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3052,(R Z6416 u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z4027 u72 72),(R (R Z7790 u64 64) u99 99),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u102 Z1751 102),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2557 113),(R Z5601 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3235 u64 64),Z6620,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3297,Z6682,(R u65 Z26 65)⟩,⟨Z1095,(R (R Z4056 u12 12) u76 76),Z7835,Z1095⟩,⟨Z1827,(R Z4857 u72 72),Z1827,Z1827⟩,⟨(R Z2626 u99 99),Z5666,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z247,Z3462,Z6951,Z247⟩,⟨Z1307,Z4196,Z1307,Z1307⟩,⟨(R u102 Z2068 102),(R (R Z4980 u12 12) u76 76),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2822,Z5954,Z2822,Z2822⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3691,(R Z7353 u99 99),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1434 u12 12) u20 20),Z4450,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2297 45),Z5125,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,Z6220,Z2990,Z2990⟩⟩,⟨⟨Z830,Z3873,(R (R Z7704 u64 64) u99 99),Z830⟩,⟨(R u29 Z1556 29),Z4682,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2481 80),Z5462,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3085,Z6522,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3313,Z6766,(R u1 Z43 1)⟩,⟨(R u88 Z1135 88),(R (R Z4080 u12 12) u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1857,(R (R Z4908 u12 12) u76 76),Z1857,Z1857⟩,⟨(R u84 Z2670 84),Z5716,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u102 Z293 102),Z3506,(R Z7044 u99 99),(R u102 Z293 102)⟩,⟨Z1345,Z4246,Z1345,Z1345⟩,⟨Z2156,(R (R Z5000 u12 12) u76 76),Z2156,Z2156⟩,⟨(R (R Z2862 u24 24) u64 64),Z6006,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z556,Z3735,Z7386,Z556⟩,⟨(R u29 Z1468 29),Z4506,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z5229,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3016,Z6284,Z3016,Z3016⟩⟩,⟨⟨(R u84 Z923 84),Z3950,(R Z7733 u99 99),(R u84 Z923 84)⟩,⟨(R u93 Z1595 93),Z4708,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),Z5511,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3102,Z6546,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3339,(R Z6838 u64 64),(R u1 Z91 1)⟩,⟨(R u88 Z1178 88),(R (R Z4110 u12 12) u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u102 Z1966 102),(R (R Z4927 u12 12) u76 76),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2745,Z5779,Z2745,Z2745⟩⟩,⟨⟨(R u103 Z344 103),Z3582,(R Z7140 u99 99),(R u103 Z344 103)⟩,⟨Z1369,Z4346,Z1369,Z1369⟩,⟨Z2222,(R (R Z5020 u12 12) u76 76),Z2222,Z2222⟩,⟨Z2883,Z6070,Z2883,Z2883⟩⟩,⟨⟨Z688,Z3773,(R Z7537 u99 99),Z688⟩,⟨(R u93 Z1491 93),Z4547,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),(R Z5292 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3038,Z6380,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z970 84),(R Z3996 u72 72),(R Z7769 u99 99),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z5572,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3195,(R Z6588 u99 99),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3395,Z6863,(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 Z1236 88),Z4146,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z4962 u12 12) u76 76),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u102 Z2776 102),(R Z5852 u106 106),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3633,(R Z7257 u99 99),(R u65 Z441 65)⟩,⟨Z1401,(R Z4394 u106 106),Z1401,Z1401⟩,⟨Z2250,(R (R Z5051 u12 12) u76 76),Z2250,Z2250⟩,⟨Z2959,(R Z6166 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u80 Z756 80),Z3830,(R Z7587 u64 64),(R u80 Z756 80)⟩,⟨(R u29 Z1508 29),(R Z4658 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u64 64),Z5311,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3060,Z6430,Z3060,Z3060⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R Z4034 u72 72),Z7800,(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1773,(R Z4774 u72 72),Z1773,Z1773⟩,⟨(R u49 Z2576 49),Z5611,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3244,Z6634,Z3244,Z3244⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41359 ok41359)
