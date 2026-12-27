import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s39759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852565098911132447113276) (lf 1071964473856475204) (lf 57349)) (node (lf 6509813777) (lf 900803493190197272) (lf 8707755005684329529380) (lf 6509813777)) (node (lf 9224227824150015983770) (lf 1144030862041055248) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 123157382692916) (lf 1810635) (lf 1810635))) (node (node (lf 1138699) (lf 3162391) (lf 6493929530858903093260) (lf 1138699)) (node (lf 3154485291) (lf 963864884029186092) (lf 9445669811227397324848) (lf 3154485291)) (node (lf 680003) (lf 139648178307096) (lf 680003) (lf 680003)) (node (lf 843877) (lf 138552693194836) (lf 843877) (lf 843877))) (node (node (lf 12013707411) (lf 3178821) (lf 9076536752677232869390) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 1144024264971190339) (lf 9445795929609149972560) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 7084360459103108497438) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 1130493676355878932) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985488007) (lf 3391869) (lf 6493992586751244533782) (lf 100615985488007)) (node (lf 101717107957911) (lf 10603446288) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309182611) (lf 9298167914032467279916) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 792724804284579878) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1204363) (lf 141304358887647) (lf 1153059506604736582) (lf 1204363)) (node (lf 1351843) (lf 878297595318222876) (lf 7231916401692590342182) (lf 1351843)) (node (lf 12685058205) (lf 7526983234382605828120) (lf 12685058205) (lf 12685058205)) (node (lf 8389402717) (lf 116560447045686) (lf 8389402717) (lf 8389402717))) (node (node (lf 42333143965709) (lf 3277089) (lf 9002803818478277361676) (lf 42333143965709)) (node (lf 33538393350157) (lf 819754099167117364) (lf 9002902921859335503928) (lf 33538393350157)) (node (lf 117111747289221) (lf 94568469331996) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 1130493675819008012) (lf 1892515) (lf 1892515))) (node (node (lf 99516071190675) (lf 3408207) (lf 7674737325460087685134) (lf 99516071190675)) (node (lf 3691421747) (lf 1135024762163740739) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 8265060166213724373022) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133265261412394) (lf 1071941933398343700) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3825410069) (lf 109962102112323) (lf 7231952421693516349462) (lf 3825410069)) (node (lf 31339772813337) (lf 864786790262095888) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098995421161226388) (lf 7527136368864564609070) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975260727) (lf 1130537658029604902) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1613957) (lf 1729453183732547648) (lf 1130534363923857512) (lf 1613957)) (node (lf 99517413499013) (lf 13087506460) (lf 9445669805729839185958) (lf 99517413499013)) (node (lf 8523341855) (lf 95667712540696) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 7896161332227578953792) (lf 14832738461) (lf 14832738461))) (node (node (lf 918828891447050372) (lf 3506477) (lf 8781541968785162420236) (lf 918828891447050372)) (node (lf 130303739076749) (lf 954863182198366262) (lf 8707755023276515573828) (lf 130303739076749)) (node (lf 1035945575395639430) (lf 7379562406379015110684) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 1071941932861472780) (lf 7852564517) (lf 7852564517))) (node (node (lf 7822122132367603810436) (lf 3391835) (lf 9445408587055846572052) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 819738698689216528) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436399631) (lf 8264925065921484406828) (lf 5436399631) (lf 5436399631)) (node (lf 130307900154029) (lf 936833944711200790) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1286173) (lf 105557613084688) (lf 9076861016248450646038) (lf 1286173)) (node (lf 1515703) (lf 1135006070465789968) (lf 1515703) (lf 1515703)) (node (lf 122609976533143) (lf 117659421818926) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372058511608756486326) (lf 1062946279485440048) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1368199) (lf 3227907) (lf 1130538762775740532) (lf 1368199)) (node (lf 127005875364007) (lf 963857187447791646) (lf 8560172052492199690288) (lf 127005875364007)) (node (lf 8657575985) (lf 9298023787849274884120) (lf 8657575985) (lf 8657575985)) (node (lf 17114587351) (lf 123158724870216) (lf 17114587351) (lf 17114587351))) (node (node (lf 95668115988614) (lf 3178809) (lf 6051207674188580175886) (lf 95668115988614)) (node (lf 91276186993368266130636814) (lf 963877535526600768) (lf 8560226107782356140102) (lf 91276186993368266130636814)) (node (lf 14027399367) (lf 117658213859356) (lf 14027399367) (lf 14027399367)) (node (lf 7047274567) (lf 1130504671069667342) (lf 7047274567) (lf 7047274567))) (node (node (lf 84022336846697872777953286) (lf 3506539) (lf 9445561709443177447444) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 918820090991050768) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223377) (lf 7822284272944942678060) (lf 6510223377) (lf 6510223377)) (node (lf 140203773452463) (lf 1130511269615927332) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86441664369572064459407374) (lf 548880) (lf 9002803831672416895012) (lf 86441664369572064459407374)) (node (lf 94905178124558540946620442) (lf 1135012667535654928) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510256153) (lf 8265006135112823734324) (lf 6510256153) (lf 6510256153)) (node (lf 2056315) (lf 1130531062167699512) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 548871) (lf 9445872513900345131228) (lf 1153059506470518852) (lf 548871)) (node (lf 6509797401) (lf 954846689523949592) (lf 8560226089090658467876) (lf 6509797401)) (node (lf 8389140541) (lf 1144037459110920208) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 9372080995515052818484) (lf 1827019) (lf 1827019))) (node (node (lf 2885804043) (lf 3375389) (lf 8707538819708075819020) (lf 2885804043)) (node (lf 11611234443) (lf 11543273516) (lf 9076861030542101807152) (lf 11611234443)) (node (lf 1728707) (lf 7526983236581629083676) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 138552827412566) (lf 876647) (lf 876647))) (node (node (lf 14161436819) (lf 3293509) (lf 7674638246268285353998) (lf 14161436819)) (node (lf 35737416622125) (lf 1008918479804039244) (lf 9076861061328427384936) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 9371756724247253647390) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621353597059760200) (lf 1130500273425743892) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7895918115861830975622) (lf 3506557) (lf 7674584207470803320854) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 810742494416699408) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704818709) (lf 9372080991117006307372) (lf 5704818709) (lf 5704818709)) (node (lf 16980549875) (lf 882796796832153638) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1597587) (lf 9445881521099734106334) (lf 1130533262801600592) (lf 1597587)) (node (lf 1351717) (lf 878307490923020316) (lf 7231952430489609371686) (lf 1351717)) (node (lf 16980091037) (lf 6641602569237720039448) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 9371954895824997842998) (lf 6241820701) (lf 6241820701))) (node (node (lf 80999653353768227677749252) (lf 3260709) (lf 7674674273965792755724) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651620) (lf 954870335466537012) (lf 8781587028970692018232) (lf 90673421238059478307651620)) (node (lf 8412670172895966150788) (lf 7895990175650529263644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 1130500272888872972) (lf 1990851) (lf 1990851))) (node (node (lf 117110136283283) (lf 3424597) (lf 9445624756539425865742) (lf 117110136283283)) (node (lf 16308936883) (lf 15033983072) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 9298113863140357341214) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 1153059503249293332) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893333) (lf 89620666875920) (lf 7305793441184017317910) (lf 10268893333)) (node (lf 1405158271937331252) (lf 963865983540641808) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 5839151127) (lf 9298023799943902789678) (lf 5839151127) (lf 5839151127)) (node (lf 13798732086116386258998) (lf 828759092217905179) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 11074183301) (lf 17249067233) (lf 1071986464089030764) (lf 11074183301)) (node (lf 30239724199943) (lf 774708756708950046) (lf 9445795906519405789222) (lf 30239724199943)) (node (lf 17114341567) (lf 8264952076524132401176) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 8265105220901695832128) (lf 794719) (lf 794719))) (node (node (lf 25840603766799) (lf 3522863) (lf 9002947933666353479692) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 1135007172595253302) (lf 8560226106682844512324) (lf 8707655931444491223180)) (node (lf 57729259987013) (lf 8265006121918684200988) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1153059502712422412) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957885309060) (lf 3318163) (lf 7674584206371291693076) (lf 7822230220957885309060)) (node (lf 101716973740181) (lf 954846689523597328) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920488879407054918) (lf 7379508371979579588652) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104127393965) (lf 1130533258909286422) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85837127663780156267462668) (lf 109964249595920) (lf 6789149506826970382372) (lf 85837127663780156267462668)) (node (lf 12953526453) (lf 954863182198259728) (lf 12953526453) (lf 12953526453)) (node (lf 999917328870719638) (lf 138550143057966) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249001705) (lf 1130534360165761072) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 5534662810227242549260) (lf 13355835527)) (node (lf 1450151) (lf 13087522846) (lf 7674737344151785357360) (lf 1450151)) (node (lf 141300197744817) (lf 7822338305145354944536) (lf 141300197744817) (lf 141300197744817)) (node (lf 794719) (lf 9298113888429124780108) (lf 794719) (lf 794719))) (node (node (lf 44531361898509) (lf 3326265) (lf 9076473702282449567758) (lf 44531361898509)) (node (lf 97318524477583) (lf 12886237248) (lf 8707908146763358076998) (lf 97318524477583)) (node (lf 15638012101) (lf 139648446742556) (lf 15638012101) (lf 15638012101)) (node (lf 7449927719) (lf 1130512367651176462) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517546408279848181766) (lf 3482023) (lf 7674737328758622568468) (lf 84023517546408279848181766)) (node (lf 34638441930791) (lf 1134992876326060048) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027423944) (lf 9298023798844391161900) (lf 14027423944) (lf 14027423944)) (node (lf 139654017663150) (lf 936838892849070116) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 999886538786652302) (lf 702645109250031640) (lf 7305739405685070168100) (lf 999886538786652302)) (node (lf 1548443) (lf 963880277192015888) (lf 1548443) (lf 1548443)) (node (lf 1549291054145634328) (lf 7822320306140008218676) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2089211) (lf 1107986673805738040) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138821) (lf 9335178535360133824700) (lf 1130531063107223622) (lf 1138821)) (node (lf 4362280977) (lf 10939990040) (lf 9076734923155465437220) (lf 4362280977)) (node (lf 4094009373) (lf 5829873772398985314328) (lf 4094009373) (lf 4094009373)) (node (lf 2056403) (lf 9371810780636921724982) (lf 2056403) (lf 2056403))) (node (node (lf 13624254603) (lf 3490077) (lf 7305649320498383061004) (lf 13624254603)) (node (lf 15771984011) (lf 864786796906020910) (lf 7674728341350577111096) (lf 15771984011)) (node (lf 97926681079912863791333380) (lf 9297870667660967264284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 9372081019704308629600) (lf 1892581) (lf 1892581))) (node (node (lf 46731190542357) (lf 3260743) (lf 9002803819577788989454) (lf 46731190542357)) (node (lf 1369121227842879504) (lf 1144026463994478659) (lf 9445831973799331790956) (lf 1369121227842879504)) (node (lf 100344827939107644646129676) (lf 9371765731446508404766) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 197919140266056) (lf 1130511268542185492) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 7896026205551422750854) (lf 3408255) (lf 7231871356900223533078) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 918828887084204048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319301) (lf 7379517380278345973806) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549845) (lf 936839992360697894) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2483134469) (lf 9408965512754617893054) (lf 1130537660848177232) (lf 2483134469)) (node (lf 10773348927599370608674) (lf 918841536836894748) (lf 9076680881059448520742) (lf 10773348927599370608674)) (node (lf 4362592303) (lf 8264916047727113371672) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 7896107289032050409536) (lf 15101305045) (lf 15101305045))) (node (node (lf 95118293049483) (lf 3211559) (lf 9445561705045130936332) (lf 95118293049483)) (node (lf 95119232770189) (lf 1135006073083625524) (lf 8707908139066776682552) (lf 95119232770189)) (node (lf 5839052807) (lf 7084360458003596869660) (lf 5839052807) (lf 5839052807)) (node (lf 7315726437) (lf 1130511268005314572) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516071190661) (lf 3424599) (lf 9076734911060837531662) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 17046986878) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 9298167906335885885470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478797) (lf 792718756635082774) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 101165338640532) (lf 107212987154448) (lf 8560181045397803286550) (lf 101165338640532)) (node (lf 106115288719541) (lf 1144009971319816208) (lf 106115288719541) (lf 106115288719541)) (node (lf 7986667543) (lf 109962840309806) (lf 7986667543) (lf 7986667543)) (node (lf 16577880279) (lf 882802294390292528) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1543626759) (lf 17249050817) (lf 1108015258624950299) (lf 1543626759)) (node (lf 10847144907794593103878) (lf 810734798842003486) (lf 7674674293757002055728) (lf 10847144907794593103878)) (node (lf 12819226783) (lf 8264961083723387158552) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 9371954901322555981888) (lf 8523604055) (lf 8523604055))) (node (node (lf 3154370575) (lf 3260721) (lf 9445795892225754628108) (lf 3154370575)) (node (lf 1433647) (lf 918839888039215168) (lf 9076734940747651481668) (lf 1433647)) (node (lf 5436416069) (lf 8265042150715703230492) (lf 5436416069) (lf 5436416069)) (node (lf 15906676901) (lf 738668406630473742) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830836387863) (lf 3309923) (lf 6789194534027151147028) (lf 47830836387863)) (node (lf 134702591025301) (lf 1134990677302771728) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322920488879407022094) (lf 9297969755648862617644) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1135037413930401964) (lf 1130538756467507222) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 121508719730829) (lf 112163272884240) (lf 9445480653445977653284) (lf 121508719730829)) (node (lf 12953526425) (lf 1135007169977434128) (lf 12953526425) (lf 12953526425)) (node (lf 9076798001593970114710) (lf 7896026217641687826484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985273) (lf 1130538758212337712) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1253511) (lf 3195149) (lf 7305550241306580729868) (lf 1253511)) (node (lf 1450149) (lf 878297596391964716) (lf 9002902917461288992816) (lf 1450149)) (node (lf 9445602264933595545776) (lf 8265096191712208519192) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490641) (lf 9298167931624653324364) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 3288473613) (lf 3506491) (lf 6789140487533087719438) (lf 3288473613)) (node (lf 96218744414351) (lf 1144019866924638272) (lf 9076861042636729712710) (lf 96218744414351)) (node (lf 15772262603) (lf 7527046288075924013086) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 1130531059349127182) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301511) (lf 3252619) (lf 8560226080294565445652) (lf 87421443301511)) (node (lf 30239992635415) (lf 810734797835190288) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 7822338316140471222316) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 1130531060825522212) (lf 7986896947) (lf 7986896947))) (node (node (lf 2080612377) (lf 774708756306296856) (lf 9445561718239270469668) (lf 2080612377)) (node (lf 1564827) (lf 954875276826345488) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 9298059832039456702516) (lf 761939) (lf 761939)) (node (lf 70926889558125) (lf 891820488761327684) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1138823) (lf 115457138711704186634616894) (lf 1130534361642156102) (lf 1138823)) (node (lf 10625756967207314849808) (lf 711654507528044572) (lf 9076861023945032040484) (lf 10625756967207314849808)) (node (lf 12953559213) (lf 8264843990133075312664) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 9371846809433940754486) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1155085) (lf 3440927) (lf 7674593209172499939340) (lf 1155085)) (node (lf 59926672416811) (lf 954870335063883822) (lf 9076680890955053170744) (lf 59926672416811)) (node (lf 125907840344261) (lf 7379472334386467536924) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 698136016963354636) (lf 1876131) (lf 1876131))) (node (node (lf 83418980840616371656237074) (lf 3391821) (lf 7305793436785970806798) (lf 83418980840616371656237074)) (node (lf 12953460911) (lf 14227767363) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082829) (lf 105563719991326) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241481) (lf 1130517865612050452) (lf 15638241481) (lf 15638241481))) (node (node (lf 1677910037) (lf 3539327) (lf 7674638250666331865110) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 1135001672419213328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 100067235512366) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443416757) (lf 1062940781927301158) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630814725) (lf 70927023611969) (lf 1153035864219058256) (lf 4630814725)) (node (lf 11611185285) (lf 1008895937198424092) (lf 9445624769733565399078) (lf 11611185285)) (node (lf 4228309023) (lf 7084333434206809341976) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 8265060184905422045248) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479093893) (lf 3326247) (lf 8781532961585907662860) (lf 112710479093893)) (node (lf 130304812916909) (lf 878307492667850806) (lf 9445804923614265196600) (lf 130304812916909)) (node (lf 1035945575462789314) (lf 9297969746852769595420) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852630117) (lf 1044920335097200652) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108525670533) (lf 3277145) (lf 8781713106670514438158) (lf 117108525670533)) (node (lf 33538930286613) (lf 711652306021711888) (lf 33538930286613) (lf 33538930286613)) (node (lf 8707854109071898083468) (lf 9372080983420424912926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 882790749182656534) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1286299) (lf 95668450738192) (lf 9445669796933746163734) (lf 1286299)) (node (lf 12953526455) (lf 918833285130780688) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164807) (lf 8265096203806836424750) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783927) (lf 936845489918836784) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4764917767) (lf 3162371) (lf 1153059509154873452) (lf 4764917767)) (node (lf 15503581351) (lf 900806791725080606) (lf 9076626843361478115376) (lf 15503581351)) (node (lf 1581121) (lf 7822284261949826400280) (lf 1581121) (lf 1581121)) (node (lf 8523603999) (lf 116561655005256) (lf 8523603999) (lf 8523603999))) (node (node (lf 783713206178758790) (lf 3473717) (lf 6493920524759159963662) (lf 783713206178758790)) (node (lf 26941189316623) (lf 954868679756505152) (lf 9445777908613570691140) (lf 26941189316623)) (node (lf 114912455614661) (lf 112160655638556) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074085041038983332) (lf 747682759824424974) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 30238650327047) (lf 3228009) (lf 8707655917696434176020) (lf 30238650327047)) (node (lf 6936804533563976614036) (lf 783712100156669968) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223437) (lf 8264961094718503436332) (lf 6510223437) (lf 6510223437)) (node (lf 8523735147) (lf 792723704772952100) (lf 8523735147) (lf 8523735147))) (node (node (lf 990895282651873420) (lf 117660831105040) (lf 7674638258362913259556) (lf 990895282651873420)) (node (lf 499739) (lf 954868679756480528) (lf 499739) (lf 499739)) (node (lf 6510272585) (lf 7379562419573154644020) (lf 6510272585) (lf 6510272585)) (node (lf 140753999134904) (lf 891813891691561016) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 13490135173) (lf 3244303) (lf 6789068428839538032652) (lf 13490135173)) (node (lf 1515697) (lf 900827139401121836) (lf 8707800048277673082928) (lf 1515697)) (node (lf 1153027620096901296) (lf 123155503644696) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589668572) (lf 9298122900026426048596) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10035389090457605750796) (lf 3408193) (lf 8560027918612425900046) (lf 10035389090457605750796)) (node (lf 131404458745999) (lf 963880277192015939) (lf 8781695128555888640080) (lf 131404458745999)) (node (lf 1679437) (lf 7084333437505344225310) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 1130538755930636302) (lf 16577847527) (lf 16577847527))) (node (node (lf 118207768879239) (lf 3449251) (lf 8707908119275567382548) (lf 118207768879239)) (node (lf 93694038668630720082395158) (lf 918821190502694928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309199059) (lf 116559775957036) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 1130534359360454692) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080579601) (lf 864780748853870616) (lf 9076680879959936892964) (lf 2080579601)) (node (lf 2056371) (lf 1144026463994478608) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 112162266251316) (lf 680011) (lf 680011)) (node (lf 114852675792889672658419804) (lf 1044942876092203076) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))))) (node (node (node (node (node (lf 155653) (lf 141304224719085) (lf 1130534361507938372) (lf 155653)) (node (lf 6510092319) (lf 918817891968114712) (lf 8781541981979301953572) (lf 6510092319)) (node (lf 1548349) (lf 14362001424) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 9371954894725486215220) (lf 2056413) (lf 2056413))) (node (node (lf 1006739467) (lf 3277079) (lf 6789077436038792790028) (lf 1006739467)) (node (lf 3020251147) (lf 963877534184423468) (lf 9445777897618454413360) (lf 3020251147)) (node (lf 1614019) (lf 9372080980121890029592) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 139652204838996) (lf 942181) (lf 942181))) (node (node (lf 14161191059) (lf 3195205) (lf 9445471634152094990350) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 954875276826345539) (lf 9445804936808404729936) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 7527082316872943042590) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 747682760227078164) (lf 15503777959) (lf 15503777959))) (node (node (lf 118208171532423) (lf 3416479) (lf 6789140491931134230550) (lf 118208171532423)) (node (lf 135802102669491) (lf 1134993975837704208) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929188018558074372242) (lf 9371954890327439704108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 1130500274633703462) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1335435) (lf 141304358887615) (lf 1044949473161969744) (lf 1335435)) (node (lf 1368227) (lf 819740898585133084) (lf 7305703377987562766374) (lf 1368227)) (node (lf 16980091061) (lf 7895918115857467949080) (lf 16980091061) (lf 16980091061)) (node (lf 6510321693) (lf 117659958689846) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217707533) (lf 3178789) (lf 9076590794773249785868) (lf 42334217707533)) (node (lf 59926672416781) (lf 864790088998453300) (lf 9445624779629170049080) (lf 59926672416781)) (node (lf 7822338331541218279556) (lf 9297933718055750565916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 747682759690207244) (lf 1990891) (lf 1990891))) (node (node (lf 117108257235091) (lf 3457359) (lf 8560181040999756775438) (lf 117108257235091)) (node (lf 7717969971) (lf 1144031961552699459) (lf 7717969971) (lf 7717969971)) (node (lf 114912724033677) (lf 112160789856286) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 1130534358286712852) (lf 16040960235) (lf 16040960235))) (node (node (lf 204821) (lf 89620398407696) (lf 7674674279463350894614) (lf 204821)) (node (lf 35737953558553) (lf 900815587817930768) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269653250196) (lf 7822284274044454305838) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975162455) (lf 1107976778201088038) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 10000375941) (lf 17249067261) (lf 1130537662458789992) (lf 10000375941)) (node (lf 125906229502117) (lf 1134996726765027356) (lf 8707908129171172032550) (lf 125906229502117)) (node (lf 12953575607) (lf 6715425574329711493144) (lf 12953575607) (lf 12953575607)) (node (lf 16980353181) (lf 8265096213702441074752) (lf 16980353181) (lf 16980353181))) (node (node (lf 918828892453707914) (lf 3359023) (lf 9445624755439914237964) (lf 918828892453707914)) (node (lf 130304812884109) (lf 12214255651) (lf 9002902928456405270596) (lf 130304812884109)) (node (lf 1646665) (lf 7527136358968959959068) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1130534357749841932) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822230220957885309074) (lf 3473755) (lf 6493992585651732906004) (lf 7822230220957885309074)) (node (lf 93091568025198314593337380) (lf 864774695634010128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449747471) (lf 95669054717996) (lf 7449747471) (lf 7449747471)) (node (lf 139104127590605) (lf 1130517865746268182) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1946329101) (lf 107215269134352) (lf 9445831926520331796502) (lf 1946329101)) (node (lf 12416639129) (lf 1144013269854748688) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068439) (lf 123156980039726) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249001717) (lf 1130533260654116912) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1630343) (lf 3285391) (lf 1153059509691744372) (lf 1630343)) (node (lf 8486322024707295297670) (lf 1008895937332641822) (lf 9002893910262034235440) (lf 8486322024707295297670)) (node (lf 96718788228421268288241712) (lf 9371810764144247308312) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 14967038111) (lf 138551887888456) (lf 14967038111) (lf 14967038111))) (node (node (lf 783713206178758790) (lf 3211577) (lf 6789077437138304417806) (lf 783713206178758790)) (node (lf 91277957943850287122169870) (lf 1008911880586788928) (lf 9002947965552190685254) (lf 91277957943850287122169870)) (node (lf 15638012103) (lf 9371909845535072895004) (lf 15638012103) (lf 15638012103)) (node (lf 7047274535) (lf 882790748645785614) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517438318590189256710) (lf 3195245) (lf 7305793440084505690132) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 954848888546885648) (lf 1499191) (lf 1499191)) (node (lf 44535388905489) (lf 7896071249239915102252) (lf 44535388905489) (lf 44535388905489)) (node (lf 139654017663206) (lf 891802896575283236) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 105014031999119) (lf 1597456) (lf 9076590807967389319204) (lf 105014031999119)) (node (lf 1564861) (lf 1144019866924613648) (lf 1564861) (lf 1564861)) (node (lf 5704851481) (lf 105565196386356) (lf 5704851481) (lf 5704851481)) (node (lf 1024123) (lf 1130533261190987832) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 155659) (lf 9445872513900345131196) (lf 936857584546742342) (lf 155659)) (node (lf 4362313745) (lf 954870333587488792) (lf 8707800041680603316260) (lf 4362313745)) (node (lf 4094074925) (lf 16912449552) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 7896071254737473241142) (lf 2056415) (lf 2056415))) (node (node (lf 5033287691) (lf 3391773) (lf 8781325796003048243212) (lf 5033287691)) (node (lf 15772000427) (lf 13087637548) (lf 9445795912016963928112) (lf 15772000427)) (node (lf 1613893) (lf 7822131141761518780444) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 139652339056726) (lf 942183) (lf 942183))) (node (node (lf 7748434236364146507923) (lf 3342661) (lf 8560081961807954444302) (lf 7748434236364146507923)) (node (lf 26941189365777) (lf 13690830915) (lf 9445795942803289505896) (lf 26941189365777)) (node (lf 100344237589254090412032012) (lf 7084369466302363254814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 197919140266084) (lf 1130504671472320532) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 7896026205551489900690) (lf 3539325) (lf 8560027923010472411158) (lf 7896026205551489900690)) (node (lf 135801968418967) (lf 819749693805658128) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852433429) (lf 8264952088618760306734) (lf 7852433429) (lf 7852433429)) (node (lf 16443662549) (lf 1130511269750145062) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 7158066364012550996100) (lf 9445881521099734106302) (lf 1071971070926241872) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 900809546141335580) (lf 9445561719338782097446) (lf 29140078338053)) (node (lf 9298023808193998979228) (lf 7084324427007554584600) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369933) (lf 138550679928886) (lf 8389369933) (lf 8389369933))) (node (node (lf 81000833945388945089052676) (lf 3309861) (lf 8707691942095406694412) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651596) (lf 963869282075697204) (lf 9002947957855609290808) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 95667980976156) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 828747552983023628) (lf 1990819) (lf 1990819))) (node (node (lf 86321931657349) (lf 3490133) (lf 8560226076996030562318) (lf 86321931657349)) (node (lf 12282388627) (lf 16912769148) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 9371900839435329765406) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 1130493676490096662) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715094462613) (lf 107212852920336) (lf 8560172038198548529174) (lf 101715094462613)) (node (lf 1405154423445291032) (lf 1008901980485435408) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6376054807) (lf 9371810776238875213870) (lf 6376054807) (lf 6376054807)) (node (lf 13798700558169410289718) (lf 828759098861748272) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221666949) (lf 17249067201) (lf 1130534364192292972) (lf 13221666949)) (node (lf 56628540203047) (lf 774706001822973982) (lf 9445831935316424818726) (lf 56628540203047)) (node (lf 12819292335) (lf 98966247473176) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 117660629778496) (lf 8523620447) (lf 8523620447))) (node (node (lf 2080514063) (lf 3178801) (lf 9445777877827245113356) (lf 2080514063)) (node (lf 8707709976289488486540) (lf 1144014371850010678) (lf 8707800059272789360708) (lf 8707709976289488486540)) (node (lf 5436416071) (lf 105563585773596) (lf 5436416071) (lf 5436416071)) (node (lf 15638241445) (lf 698139315632504846) (lf 15638241445) (lf 15638241445))) (node (node (lf 1237015) (lf 3514795) (lf 9076536755975767752724) (lf 1237015)) (node (lf 99517816152213) (lf 963853888912556048) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322848423588385046542) (lf 7822230229749414133804) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1135037413930598604) (lf 1130534358420930582) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 103914386137229) (lf 112155286593552) (lf 7305658340891777351716) (lf 103914386137229)) (node (lf 12416622745) (lf 963870381587218448) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553951382) (lf 139649654702126) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249001657) (lf 1098975076504469552) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 6051171644292049518604) (lf 11208417415)) (node (lf 15637815463) (lf 1144001175226966046) (lf 8560181059691454447664) (lf 15637815463)) (node (lf 141300197728433) (lf 8265060162915189489688) (lf 141300197728433) (lf 141300197728433)) (node (lf 8657838161) (lf 9371900864724097204300) (lf 8657838161) (lf 8657838161))) (node (node (lf 3288473615) (lf 3359035) (lf 9445408583757311688718) (lf 3288473615)) (node (lf 131403519221927) (lf 12885450816) (lf 9003056051943247773766) (lf 131403519221927)) (node (lf 15638077641) (lf 6420241643651337650206) (lf 15638077641) (lf 15638077641)) (node (lf 7986798663) (lf 936833944174329870) (lf 7986798663) (lf 7986798663))) (node (node (lf 87421443301523) (lf 3195253) (lf 8560181044298291658772) (lf 87421443301523)) (node (lf 31339772698647) (lf 1144000075715018768) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034097868) (lf 9371810775139363586092) (lf 15034097868) (lf 15034097868)) (node (lf 139654017630382) (lf 936838890701586468) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 999903581552459926) (lf 878287699444989976) (lf 7674674287159932289060) (lf 999903581552459926)) (node (lf 2056381) (lf 1008916274136809488) (lf 2056381) (lf 2056381)) (node (lf 1549285556453179416) (lf 7896107282434980642868) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 2056435) (lf 1130538758749208632) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 1062958374113345606) (lf 1204357)) (node (lf 6509764625) (lf 10201096216) (lf 9445669804630327558180) (lf 6509764625)) (node (lf 8389107757) (lf 6641530511643681980440) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 7896107283534492270646) (lf 1728667) (lf 1728667))) (node (node (lf 11476787339) (lf 3522845) (lf 7674584201973245181964) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 918829992434565166) (lf 8560172056890246201400) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 6420241642551826022428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 139654889193596) (lf 1925349) (lf 1925349))) (node (node (lf 46732801155093) (lf 3293511) (lf 9076590795872761413646) (lf 46732801155093)) (node (lf 1369129474381430800) (lf 963886874261880899) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 100344827939109294114897932) (lf 7527136360068471586846) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 197919140249672) (lf 891797948303196180) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1253401) (lf 3441023) (lf 9445480645749396258838) (lf 1253401)) (node (lf 9076653869361651925158) (lf 954857684640038928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 7822239238048180518958) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549813) (lf 1130517866820010022) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4630618117) (lf 2105473) (lf 1107999867945271376) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 954848888547205148) (lf 9445615762534310641702) (lf 10773348923200854310916)) (node (lf 4362592287) (lf 94568200896536) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 109964048269376) (lf 15101305037) (lf 15101305037))) (node (node (lf 112710479093899) (lf 3227943) (lf 7305793435686459179020) (lf 112710479093899)) (node (lf 130303739125925) (lf 1144013272338382900) (lf 8781713129760258621496) (lf 130303739125925)) (node (lf 98531217821732469624815622) (lf 7527082315773431414812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 891797947766325260) (lf 7852597349) (lf 7852597349))) (node (node (lf 117108257235077) (lf 3473751) (lf 8707908115977032499214) (lf 117108257235077)) (node (lf 1482805) (lf 17046683715) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 9371954882630858309662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478765) (lf 1130500273559961622) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1269787) (lf 94568939094032) (lf 9445624760937472376854) (lf 1269787)) (node (lf 12416639157) (lf 819754091852234768) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 7822338317239982850094) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880247) (lf 1130511270421233712) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617368583) (lf 141304224555201) (lf 1108015261108060268) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 864777994370547742) (lf 8707691961886615994416) (lf 10847144912192639614982)) (node (lf 17114325167) (lf 100065759117336) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 138551351017536) (lf 6376054815) (lf 6376054815))) (node (node (lf 81604190059559036492267526) (lf 3375413) (lf 9445831921022773657612) (lf 81604190059559036492267526)) (node (lf 26941189349415) (lf 918839882200670272) (lf 9445669822222513602628) (lf 26941189349415)) (node (lf 57729796874309) (lf 109961632350236) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 738675560569667598) (lf 16443547845) (lf 16443547845))) (node (node (lf 47832447000599) (lf 3342691) (lf 7231916391796985692180) (lf 47832447000599)) (node (lf 134702859460773) (lf 1143997876691730448) (lf 134702859460773) (lf 134702859460773)) (node (lf 12322920488879004368910) (lf 7084369473998944649260) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 9298226494919463764140) (lf 1153059503383511062) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 846763051944411276) (lf 116559171977232) (lf 6789194542823244169252) (lf 846763051944411276)) (node (lf 1581241) (lf 1144014369366392848) (lf 1581241) (lf 1581241)) (node (lf 6510272597) (lf 8264961099116549947444) (lf 6510272597) (lf 6510272597)) (node (lf 16443580601) (lf 1153018272033013808) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13490135175) (lf 3244301) (lf 7674485122781442850828) (lf 13490135175)) (node (lf 15637815461) (lf 864785690951942188) (lf 9076689893756261417008) (lf 15637815461)) (node (lf 1153027620231151800) (lf 116558433779736) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474257) (lf 9371954907919625748556) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5435957261) (lf 3522875) (lf 7231862345302922264590) (lf 5435957261)) (node (lf 131403384971407) (lf 918844286085726280) (lf 9445795924111591833670) (lf 131403384971407)) (node (lf 13758980235) (lf 7822194193255813709854) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 1062934733740933134) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985504407) (lf 3277175) (lf 8707800032884510294036) (lf 100615985504407)) (node (lf 65424633258023) (lf 819741997224149008) (lf 65424633258023) (lf 65424633258023)) (node (lf 5839167571) (lf 8265060173910305767468) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1062939682415673380) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080612369) (lf 774702703288090648) (lf 7305793448880598712356) (lf 2080612369)) (node (lf 2056383) (lf 1008918473160097808) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 9371846808334429126708) (lf 761931) (lf 761931)) (node (lf 70926889558109) (lf 1130512371275055172) (lf 70926889558109) (lf 70926889558109))))) (node (node (node (node (lf 1204359) (lf 115457138711704186097745982) (lf 1130537660177088582) (lf 1204359)) (node (lf 10625756967207180632080) (lf 878288799225069596) (lf 9445795905419894161444) (lf 10625756967207180632080)) (node (lf 12953559197) (lf 85772107743256) (lf 12953559197) (lf 12953559197)) (node (lf 1810525) (lf 8265060179407863906358) (lf 1810525) (lf 1810525))) (node (node (lf 24740957888523) (lf 3473695) (lf 9445480640251838119948) (lf 24740957888523)) (node (lf 59926403964965) (lf 11678277678) (lf 9445615772429915291704) (lf 59926403964965)) (node (lf 125908377215173) (lf 7527046286976412385308) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 698139315498287116) (lf 1925351) (lf 1925351))) (node (node (lf 83418980840614172431630340) (lf 3457357) (lf 7674728318260832927758) (lf 83418980840614172431630340)) (node (lf 12953460909) (lf 1144030862041055299) (lf 12953460909) (lf 12953460909)) (node (lf 130305886871749) (lf 9371810767442782191646) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908965) (lf 1130531059751780372) (lf 1908965) (lf 1908965))) (node (node (lf 3825410071) (lf 3178881) (lf 8707655918795945803798) (lf 3825410071)) (node (lf 9076653868811560468630) (lf 1144008871808172048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364932) (lf 9297978763947629002798) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298262528114529304756) (lf 1130533259983028262) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1155205) (lf 70926889394241) (lf 1153059507275825232) (lf 1155205)) (node (lf 15369347237) (lf 1008913529384468508) (lf 8560226090190170095654) (lf 15369347237)) (node (lf 8523341879) (lf 7379481339386699038744) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 112163071557696) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552966797) (lf 3375405) (lf 7674737324360576057356) (lf 112711552966797)) (node (lf 130304007577741) (lf 900819991971561526) (lf 9445831945212029468728) (lf 130304007577741)) (node (lf 963880284776317062) (lf 7084369465202851627036) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 1130531059214909452) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136348821) (lf 3293529) (lf 9076861011850404134926) (lf 117110136348821)) (node (lf 31339638464533) (lf 774702701744422928) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436432455) (lf 6641611587432091074604) (lf 5436432455) (lf 5436432455)) (node (lf 13429720636300764741676) (lf 1130511268676403222) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1302683) (lf 107214061027344) (lf 8707908120375079010326) (lf 1302683)) (node (lf 106115288719513) (lf 954862082686615568) (lf 106115288719513) (lf 106115288719513)) (node (lf 118211661586583) (lf 116559910174766) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 1130517867491098672) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 1130537662861443182) (lf 4765048839)) (node (lf 12282290311) (lf 918821190502998046) (lf 9445561724836340236336) (lf 12282290311)) (node (lf 4362543153) (lf 7896071238244798824472) (lf 4362543153) (lf 4362543153)) (node (lf 15101321431) (lf 9298113886230101524552) (lf 15101321431) (lf 15101321431))) (node (node (lf 86871016292486) (lf 3506485) (lf 6789068429939049660430) (lf 86871016292486)) (node (lf 61026184060967) (lf 954870336271843392) (lf 8781713136357328388164) (lf 61026184060967)) (node (lf 128106595147973) (lf 116558702215196) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 1130494775464869902) (lf 1892455) (lf 1892455))) (node (node (lf 47830836371463) (lf 3260777) (lf 9076590799171296296980) (lf 47830836371463)) (node (lf 9002857885867424759972) (lf 810733698323546128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448785) (lf 100067101294636) (lf 5436448785) (lf 5436448785)) (node (lf 69826438291503) (lf 1130500274499485732) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8117414155484147122316) (lf 123156241842192) (lf 8560081973902582349860) (lf 8117414155484147122316)) (node (lf 1007677) (lf 963875879145439248) (lf 1007677) (lf 1007677)) (node (lf 6510272537) (lf 7527136372163099492404) (lf 6510272537) (lf 6510272537)) (node (lf 135256306679992) (lf 1130512370469748792) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1646725) (lf 3457297) (lf 7674512144379207122956) (lf 1646725)) (node (lf 1908913) (lf 918828892922937388) (lf 8781587024572645507120) (lf 1908913)) (node (lf 565315) (lf 9298167903037351002136) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 123159530176596) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1204243) (lf 3473729) (lf 8707601871202370748430) (lf 1204243)) (node (lf 7010555477762724118670) (lf 13422362691) (lf 9003056057440805912656) (lf 7010555477762724118670)) (node (lf 59928551710789) (lf 8264925058224903012382) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 1153059502846640142) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782161559) (lf 3187075) (lf 9076843000750429503508) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 954849988058529808) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 9371900847131911159852) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 1130537657895387172) (lf 16577880243) (lf 16577880243))) (node (node (lf 4362330137) (lf 864774695835664408) (lf 9445615761434799013924) (lf 4362330137)) (node (lf 1400987) (lf 1008922871206674448) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 116560312827956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672658419772) (lf 1130531062973005892) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))))) (node (node (node (node (node (lf 90119) (lf 141304224653533) (lf 1130537660042870852) (lf 90119)) (node (lf 1946361873) (lf 918841536568459288) (lf 9076689887159191650340) (lf 1946361873)) (node (lf 4362575925) (lf 15033171984) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 138550545711156) (lf 1810587) (lf 1810587))) (node (node (lf 2885787659) (lf 3293463) (lf 7674521151578461880332) (lf 2885787659)) (node (lf 7181017131) (lf 1008913530458210348) (lf 8781713125362212110384) (lf 7181017131)) (node (lf 1630403) (lf 6346391615862070296604) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 9372081013107238862932) (lf 827459) (lf 827459))) (node (node (lf 12013723795) (lf 3227973) (lf 7674593210272011567118) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 954875284275494988) (lf 9445831958406169002064) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 98966650126366) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 1130494775867523092) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118209782210711) (lf 3441021) (lf 7231862349700968775702) (lf 118209782210711)) (node (lf 101717107859607) (lf 1144001175226662928) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 138550008840236) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 828753601303609382) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1597579) (lf 140204310388959) (lf 1130531063778312272) (lf 1597579)) (node (lf 1400995) (lf 864780749122306076) (lf 7674638259462424887334) (lf 1400995)) (node (lf 12684992669) (lf 8264852997332330070040) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 123157516910646) (lf 6241820749) (lf 6241820749))) (node (node (lf 42333143932933) (lf 3195173) (lf 9445525676248111906828) (lf 42333143932933)) (node (lf 59926403915789) (lf 900818886352863267) (lf 8560226100085774745656) (lf 59926403915789)) (node (lf 8412634141899923931268) (lf 7084333436405832597532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 1130494775330652172) (lf 1925315) (lf 1925315))) (node (node (lf 99516339626131) (lf 3539279) (lf 8781541969884674048014) (lf 99516339626131)) (node (lf 12282405043) (lf 15033720928) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301325) (lf 9371864810638310735902) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726091) (lf 1130537656821645332) (lf 15906726091) (lf 15906726091))) (node (node (lf 3825410069) (lf 83567380201488) (lf 8781478923887937257494) (lf 3825410069)) (node (lf 35737953542169) (lf 918829986595848208) (lf 35737953542169) (lf 35737953542169)) (node (lf 1761367) (lf 8265006131814288850990) (lf 1761367) (lf 1761367)) (node (lf 69826975162423) (lf 1130538757541249062) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 11074117765) (lf 141304359002337) (lf 1130538761970434152) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1134992876326379548) (lf 8781713119864653971494) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 7084360455804573614104) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 116561118134336) (lf 1826911) (lf 1826911))) (node (node (lf 918828892453707908) (lf 3408175) (lf 8560226075896518934540) (lf 918828892453707908)) (node (lf 6936768500368374268044) (lf 12215148598) (lf 9076689904751377694788) (lf 6936768500368374268044)) (node (lf 44535120453701) (lf 7822284264148849655836) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 1130538755796418572) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822230218758660702340) (lf 3490139) (lf 6789140490831622602772) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 900803493189845008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449698375) (lf 9297942734051098345516) (lf 7449698375) (lf 7449698375)) (node (lf 139104127590573) (lf 1130531059885998102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 4093878293) (lf 109962102112272) (lf 9445840933719586553878) (lf 4093878293)) (node (lf 12953526453) (lf 864791188308672528) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 9298167915131978907694) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896681) (lf 1071953475719790619) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10134610055) (lf 3293443) (lf 1153059509825962102) (lf 10134610055)) (node (lf 11879637157) (lf 10940039198) (lf 9076680886557006659632) (lf 11879637157)) (node (lf 106115691389105) (lf 7896107267041817853976) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587295) (lf 139651399532616) (lf 17114587295) (lf 17114587295))) (node (node (lf 1140973581) (lf 3277113) (lf 7305586271203111387150) (lf 1140973581)) (node (lf 91277957943850287122137102) (lf 1008913531800387648) (lf 9076734941847163109446) (lf 91277957943850287122137102)) (node (lf 128107132035269) (lf 123155772080156) (lf 128107132035269) (lf 128107132035269)) (node (lf 65427989127239) (lf 1130511268139532302) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 84023517546408279848181778) (lf 3244397) (lf 8560172037099036901396) (lf 84023517546408279848181778)) (node (lf 31339772796967) (lf 1008892084880637968) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395921) (lf 8265006130714777223212) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712696983726) (lf 1130512369127571492) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 122606218043535) (lf 139646432993296) (lf 9445525689442251440164) (lf 122606218043535)) (node (lf 1548467) (lf 918844280247222288) (lf 1548467) (lf 1548467)) (node (lf 6510157849) (lf 9298023803242437673012) (lf 6510157849) (lf 6510157849)) (node (lf 1040507) (lf 1130534360702631992) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345000124) (lf 1130517868967493702) (lf 77978150488493595035746308)) (node (lf 6509797393) (lf 963853888912908312) (lf 8781587017975575740452) (lf 6509797393)) (node (lf 4094074909) (lf 17046683664) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 8265006136212335362102) (lf 1826971) (lf 1826971))) (node (node (lf 9597722763) (lf 3440925) (lf 9445408582657800060940) (lf 9597722763)) (node (lf 11745452171) (lf 1135001675037114412) (lf 9445831940813982957616) (lf 11745452171)) (node (lf 46734412161093) (lf 8264852999531353325596) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 138553498501216) (lf 942187) (lf 942187))) (node (node (lf 1220629) (lf 3162439) (lf 8707655914397899292686) (lf 1220629)) (node (lf 35737416622097) (lf 13691805772) (lf 9076870070726705397868) (lf 35737416622097)) (node (lf 100344827885064449117683724) (lf 8264961087021922041886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621353597059760200) (lf 882786895388696596) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7896026202252887867526) (lf 3359103) (lf 9076536757075279380502) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 864785690750451728) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 98967723868206) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662517) (lf 891803996086911014) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1089541) (lf 9445881521099733975230) (lf 1130534362313244752) (lf 1089541)) (node (lf 55528894341157) (lf 900805692213452828) (lf 7305793449980110340134) (lf 55528894341157)) (node (lf 1564735) (lf 7527046284777389129752) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 139650191573046) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017446539126980612) (lf 3326245) (lf 8781478918390379118604) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 12080930868) (lf 9076734934150581715000) (lf 90673421238057828838834188)) (node (lf 5839069255) (lf 9297942725255005323292) (lf 5839069255) (lf 5839069255)) (node (lf 8929278100447367282850) (lf 1130504670935449612) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516339658901) (lf 3359063) (lf 8781587005880947834894) (lf 99516339658901)) (node (lf 16308953267) (lf 16912449603) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 117658348077086) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 747682760361295894) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12416393367) (lf 89620801110032) (lf 9445615753738217619478) (lf 12416393367)) (node (lf 1405158271937331224) (lf 11677319184) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 7986667591) (lf 7822320302841473335342) (lf 7986667591) (lf 7986667591)) (node (lf 13798732086115580952630) (lf 828759096714264624) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 13221798021) (lf 141304358772929) (lf 1099008061853302892) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 878296495940796446) (lf 7231952435987167510576) (lf 10846928735012479320070)) (node (lf 12819292319) (lf 7379517368183718068248) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 123158187999296) (lf 6510338079) (lf 6510338079))) (node (node (lf 3154255887) (lf 3211569) (lf 9003074034455920082956) (lf 3154255887)) (node (lf 8707709974640019669132) (lf 900825483422752832) (lf 8781587035567761784900) (lf 8707709974640019669132)) (node (lf 57729796874311) (lf 9298023790048298139676) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 698140415144149006) (lf 16443613413) (lf 16443613413))) (node (node (lf 17044108140563) (lf 3162467) (lf 9445471637450629873684) (lf 17044108140563)) (node (lf 134702322573461) (lf 1008889885857349648) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920481182422974478) (lf 8264952087519248678956) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1135037413930598572) (lf 1130537656955863062) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 121506572181645) (lf 112161125400592) (lf 7674593222366639472676) (lf 121506572181645)) (node (lf 1515701) (lf 1008906378532012048) (lf 1515701) (lf 1515701)) (node (lf 1108003719927611542) (lf 9372080992216517935150) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577798329) (lf 1130537658700693552) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 6493893502061884063756) (lf 13355901063)) (node (lf 1515687) (lf 783720904101576748) (lf 8707755012281399296048) (lf 1515687)) (node (lf 141300197695665) (lf 112160387203096) (lf 141300197695665) (lf 141300197695665)) (node (lf 794705) (lf 117661435084876) (lf 794705) (lf 794705))) (node (node (lf 5435957263) (lf 3391803) (lf 6125057700878335901710) (lf 5435957263)) (node (lf 131404458762415) (lf 13087801408) (lf 9076843028238220197958) (lf 131404458762415)) (node (lf 1044949476249747652) (lf 6641602572536254922782) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986798631) (lf 1130517865209397262) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615582834835) (lf 3277173) (lf 9002902902068126203924) (lf 100615582834835)) (node (lf 65424767508519) (lf 774706000279355408) (lf 65424767508519) (lf 65424767508519)) (node (lf 15034097864) (lf 7527172396562072010796) (lf 15034097864) (lf 15034097864)) (node (lf 1144045712696983726) (lf 1130517866685792292) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 999903581552459918) (lf 711652308504789016) (lf 8560118002699601379364) (lf 999903581552459918)) (node (lf 1564851) (lf 13422362640) (lf 1564851) (lf 1564851)) (node (lf 1549291054145536024) (lf 8265042163909842763828) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 2056427) (lf 1153059505665212472) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335429) (lf 70927023792239) (lf 1130533262130511942) (lf 1335429)) (node (lf 6510092313) (lf 13087473688) (lf 8781695104366632828964) (lf 6510092313)) (node (lf 8389107741) (lf 7084252369413516525592) (lf 8389107741) (lf 8389107741)) (node (lf 2056395) (lf 109963377180726) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 3359007) (lf 9445471633052583362572) (lf 13624270987)) (node (lf 1417261) (lf 918841538044854318) (lf 8707746009480191049784) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 6641602571436743295004) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 129752774959212) (lf 1990885) (lf 1990885))) (node (node (lf 46732801187861) (lf 3342663) (lf 8781478919489890746382) (lf 46732801187861)) (node (lf 11879702701) (lf 963886881576763476) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082885) (lf 7822284265248361283614) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 1130512368053829652) (lf 15638257865) (lf 15638257865))) (node (node (lf 1677910037) (lf 3473791) (lf 6789194535126662774806) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 1008900880973791248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 7896026214343152943150) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547861) (lf 1044926383417786406) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483200005) (lf 70927023841377) (lf 1130538760359821392) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 963856087936163868) (lf 7674737338654227218470) (lf 10773348927598900822020)) (node (lf 8523358271) (lf 9297933715856727310360) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 9371846814931498893376) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552835723) (lf 3260711) (lf 7674728317161321299980) (lf 112711552835723)) (node (lf 130303739125901) (lf 1144013269854871604) (lf 9076861034940148318264) (lf 130303739125901)) (node (lf 127008023060679) (lf 7822230220953321111580) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 1130512367516958732) (lf 7047258181) (lf 7047258181))) (node (node (lf 117110136316053) (lf 3178841) (lf 8781695092272004923406) (lf 117110136316053)) (node (lf 31339638579237) (lf 1144052852273938499) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 138549069316126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792429645) (lf 828747553654112278) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 237595) (lf 94562496643088) (lf 8781587010278994346006) (lf 237595)) (node (lf 101717107974297) (lf 864790088797028368) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426780905495) (lf 8265060175009817395246) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 891809493645049904) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4764852231) (lf 17248821441) (lf 1108015258960576620) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 878307491057238046) (lf 8781478938181588418608) (lf 88859811120685952352403462)) (node (lf 17114325151) (lf 7379562404179991855128) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 139650862661696) (lf 1040479) (lf 1040479))) (node (node (lf 96217938911371) (lf 3391797) (lf 5534689832924518449166) (lf 96217938911371)) (node (lf 61026184060971) (lf 918841539252813888) (lf 8707908145663846449220) (lf 61026184060971)) (node (lf 7047028805) (lf 9371846795140289593372) (lf 7047028805) (lf 7047028805)) (node (lf 16443547813) (lf 738668412469018638) (lf 16443547813) (lf 16443547813))) (node (node (lf 30238650327059) (lf 3178857) (lf 7305703368091958116372) (lf 30238650327059)) (node (lf 134702859460757) (lf 711654505045000208) (lf 134702859460757) (lf 134702859460757)) (node (lf 1712209) (lf 7379517379178834346028) (lf 1712209) (lf 1712209)) (node (lf 1135037413527748780) (lf 747687708499165220) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 990878240020267148) (lf 116553870237712) (lf 7231916400593078714404) (lf 990878240020267148)) (node (lf 12953526425) (lf 900825483422728208) (lf 12953526425) (lf 12953526425)) (node (lf 5839167561) (lf 100067638165556) (lf 5839167561) (lf 5839167561)) (node (lf 17248886969) (lf 1153059505128341552) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1646727) (lf 3260685) (lf 8559928838321111941132) (lf 1646727)) (node (lf 1515685) (lf 878307491996762156) (lf 9445624775231123537968) (lf 1515685)) (node (lf 1153027620231151792) (lf 8265105198911463276568) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 138552156323916) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 44533509398541) (lf 3350935) (lf 7305649321597894688782) (lf 44533509398541)) (node (lf 131404458746023) (lf 918844280247222339) (lf 9445831952908610863174) (lf 131404458746023)) (node (lf 15772246155) (lf 94568603549726) (lf 15772246155) (lf 15772246155)) (node (lf 15638257863) (lf 1071941932995690510) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171548823) (lf 3309943) (lf 9002947938064399990804) (lf 118208171548823)) (node (lf 34638307581975) (lf 864777994168942608) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933395) (lf 112161729380396) (lf 5704933395) (lf 5704933395)) (node (lf 16443662547) (lf 1130533259848810532) (lf 16443662547) (lf 16443662547))) (node (node (lf 4362330141) (lf 783709902542848024) (lf 7674728330355460833316) (lf 4362330141)) (node (lf 1466539) (lf 13690830864) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 7822338320538517733428) (lf 761883) (lf 761883)) (node (lf 70926889558077) (lf 936856485035114564) (lf 70926889558077) (lf 70926889558077))))) (node (node (node (node (lf 1335431) (lf 115457101795695841518534718) (lf 1130538759688732742) (lf 1335431)) (node (lf 303139) (lf 878296495806578716) (lf 9445831934216913190948) (lf 303139)) (node (lf 16980123837) (lf 7084261376612771282968) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 112162400469046) (lf 6510321749) (lf 6510321749))) (node (node (lf 42333143932939) (lf 3490079) (lf 7305703363693911605260) (lf 42333143932939)) (node (lf 26941055082509) (lf 11677491246) (lf 7674737348549831868472) (lf 26941055082509)) (node (lf 117111478853765) (lf 7822194192156302082076) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 1130484879725854732) (lf 1990887) (lf 1990887))) (node (node (lf 83418980840616371656237060) (lf 3490125) (lf 8560172033800502018062) (lf 83418980840616371656237060)) (node (lf 105564995961004) (lf 14362632278) (lf 105564995961004) (lf 105564995961004)) (node (lf 112713566560397) (lf 7896107270340352737310) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908937) (lf 1062934734143586324) (lf 1908937) (lf 1908937))) (node (node (lf 204823) (lf 3244417) (lf 9076590800270807924758) (lf 204823)) (node (lf 1515577) (lf 810743593928343568) (lf 1515577) (lf 1515577)) (node (lf 990909030104334484) (lf 9371765740242601426990) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 1071947981182058534) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1220741) (lf 1729453183866994784) (lf 1062977065811017832) (lf 1220741)) (node (lf 12148056197) (lf 10940022812) (lf 8707800042780114944038) (lf 12148056197)) (node (lf 4228243487) (lf 7527055291976643887128) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 9298077853035035983936) (lf 14832803997) (lf 14832803997))) (node (node (lf 774704907278172292) (lf 3391789) (lf 8560181039900245147660) (lf 774704907278172292)) (node (lf 103915460010125) (lf 900819985864613942) (lf 7674737355146901635140) (lf 103915460010125)) (node (lf 1035937878814244998) (lf 7822239228152575868956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 1062934733606715404) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136283269) (lf 3342681) (lf 6493929535256949604372) (lf 117110136283269)) (node (lf 64325255864357) (lf 783709901133381648) (lf 64325255864357) (lf 64325255864357)) (node (lf 6376005703) (lf 7527055302971760164908) (lf 6376005703) (lf 6376005703)) (node (lf 139104127639757) (lf 891797948437413910) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1269907) (lf 98960543219728) (lf 9076843001849941131286) (lf 1269907)) (node (lf 12953526455) (lf 1008905279020367888) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164759) (lf 9298113871936450363438) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 1044931880975925296) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1171591) (lf 3195139) (lf 1130538762373087342) (lf 1171591)) (node (lf 15503646887) (lf 918841536971112478) (lf 7305793455477668479024) (lf 15503646887)) (node (lf 70922862534705) (lf 8265006119719660945432) (lf 70922862534705) (lf 70922862534705)) (node (lf 17114603743) (lf 9298122893429356281928) (lf 17114603743) (lf 17114603743))) (node (node (lf 95667109314694) (lf 3359031) (lf 7674512145478718750734) (lf 95667109314694)) (node (lf 61026184060943) (lf 963875884313002048) (lf 9076861041537218084932) (lf 61026184060943)) (node (lf 13490512069) (lf 9298113862040845713436) (lf 13490512069) (lf 13490512069)) (node (lf 7449944167) (lf 792718756098211854) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447049751) (lf 3309929) (lf 7305739396888977145876) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 864776894657298448) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 9297978762848117375020) (lf 6510223433) (lf 6510223433)) (node (lf 8523735087) (lf 1130504672546062372) (lf 8523735087) (lf 8523735087))) (node (node (lf 1302559) (lf 123158389325840) (lf 8707655926492527198244) (lf 1302559)) (node (lf 417835) (lf 1008911876090232848) (lf 417835) (lf 417835)) (node (lf 5839069209) (lf 7822284277342989189172) (lf 5839069209) (lf 5839069209)) (node (lf 140753999036600) (lf 936849887965347896) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1646745) (lf 3195157) (lf 8707529812508821061644) (lf 1646745)) (node (lf 1908921) (lf 918841537910636588) (lf 9002947953457562779696) (lf 1908921)) (node (lf 581699) (lf 9371954879332323426328) (lf 581699) (lf 581699)) (node (lf 140752589668560) (lf 9298167936022699835476) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1543675923) (lf 3522881) (lf 8781388847497343172622) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 13423370312) (lf 9003074071839315427408) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 95668115193886) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 1130485979774369812) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488019) (lf 3219847) (lf 9076861015148939018260) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 963857187447488528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 117659287601196) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 1130538757407031332) (lf 16309182643) (lf 16309182643))) (node (node (lf 6509813785) (lf 878307490654584856) (lf 7674737337554715590692) (lf 6509813785)) (node (lf 2056363) (lf 14227767312) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 9298113875234985246772) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658288700) (lf 1062957274601717828) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))) (node (node (node (node (node (lf 155655) (lf 141304224653501) (lf 1130538759554515012) (lf 155655)) (node (lf 4362313753) (lf 954852741401444376) (lf 9445624768634053771300) (lf 4362313753)) (node (lf 4362575917) (lf 1135030259721961488) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 139650057355316) (lf 1827027) (lf 1827027))) (node (node (lf 5033271307) (lf 3326231) (lf 8559964867118130970636) (lf 5033271307)) (node (lf 11745468587) (lf 11544059948) (lf 9003074054247129382960) (lf 11745468587)) (node (lf 1663171) (lf 7084261378811794538524) (lf 1663171) (lf 1663171)) (node (lf 827427) (lf 123159664394326) (lf 827427) (lf 827427))) (node (node (lf 14161207443) (lf 3260741) (lf 7305703364793423233038) (lf 14161207443)) (node (lf 1450033) (lf 963882476215304259) (lf 8781713156148537688168) (lf 1450033)) (node (lf 59928551661581) (lf 9297969747952281223198) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 792718756500865044) (lf 1908841) (lf 1908841))) (node (node (lf 6715326495144419672198) (lf 3473789) (lf 7305649325995941199894) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 783720896249823248) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852433477) (lf 139649520484396) (lf 7852433477) (lf 7852433477)) (node (lf 13724904574675183108148) (lf 1130504672680280102) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1335443) (lf 140204310388927) (lf 1062963871671484496) (lf 1335443)) (node (lf 1466531) (lf 864776894858919964) (lf 9445525690541763067942) (lf 1466531)) (node (lf 16980091053) (lf 86871619387416) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 9298167919530025418806) (lf 8389369941) (lf 8389369941))) (node (node (lf 42334217805837) (lf 3227941) (lf 7231952416195958210572) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 954862087988478004) (lf 8707800052675719594040) (lf 90671650296583557193433100)) (node (lf 8412670170696942895236) (lf 7822203199355556839452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 792718755963994124) (lf 1925283) (lf 1925283))) (node (node (lf 117108525670547) (lf 3375445) (lf 9076689875064563744782) (lf 117108525670547)) (node (lf 12148170899) (lf 15033172035) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 116558836432926) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 1130538756333289492) (lf 15906726059) (lf 15906726059))) (node (node (lf 466969) (lf 107212584452112) (lf 9445561710542689075222) (lf 466969)) (node (lf 11511056563710617616408) (lf 954858784151683088) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 5839151175) (lf 105564793733166) (lf 5839151175) (lf 5839151175)) (node (lf 69826975031351) (lf 1153059504457252902) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221601413) (lf 141304359002305) (lf 1153059508886437992) (lf 13221601413)) (node (lf 1368103) (lf 1144000075715338268) (lf 9076861025044543668262) (lf 1368103)) (node (lf 12953575583) (lf 7822230218754297856024) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 9371900858127027437632) (lf 6510338135) (lf 6510338135))) (node (node (lf 1171471) (lf 3457327) (lf 8707800028486463782924) (lf 1171471)) (node (lf 8707709976289488486564) (lf 12214362166) (lf 9445624786226239815748) (lf 8707709976289488486564)) (node (lf 4899528773) (lf 7896071240443822080028) (lf 4899528773) (lf 4899528773)) (node (lf 16443580645) (lf 1153006726154289164) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230220957683957892) (lf 3539291) (lf 7305649324896429572116) (lf 7822230220957683957892)) (node (lf 93091568025196665124454420) (lf 918817891967762448) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7449665551) (lf 7084360466799689891884) (lf 7449665551) (lf 7449665551)) (node (lf 130307497500845) (lf 1062934734277804054) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6241361941) (lf 109955995164688) (lf 6494001601647080685604) (lf 6241361941)) (node (lf 106115288703129) (lf 900819985864507408) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553951430) (lf 9371954891426951331886) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577896633) (lf 1071953478740197424) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 5460875833932270125068) (lf 11208351879)) (node (lf 1368229) (lf 10603749406) (lf 9445615768031868780592) (lf 1368229)) (node (lf 141300197744825) (lf 109961363914776) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 116561923440716) (lf 1843297) (lf 1843297))) (node (node (lf 26939175854093) (lf 3309881) (lf 7674521152677973508110) (lf 26939175854093)) (node (lf 97318524510351) (lf 12885426211) (lf 9445669823322025230406) (lf 97318524510351)) (node (lf 14027399365) (lf 138548935098396) (lf 14027399365) (lf 14027399365)) (node (lf 7986864231) (lf 891797947900542990) (lf 7986864231) (lf 7986864231))) (node (node (lf 84023517546404981246148614) (lf 3285391) (lf 9445615752638705991700) (lf 84023517546404981246148614)) (node (lf 31339772796951) (lf 10469212176) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709085556937) (lf 105564659515436) (lf 123709085556937) (lf 123709085556937)) (node (lf 131407344877742) (lf 936838887815544859) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 855771350710796430) (lf 734172511369134104) (lf 7231952429390097743908) (lf 855771350710796430)) (node (lf 1548459) (lf 954873077803057168) (lf 1548459) (lf 1548459)) (node (lf 1549291054145634376) (lf 9371810779537410097204) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2072827) (lf 1130537659237564472) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1106053) (lf 9445872513899808129212) (lf 1044943975603830854) (lf 1106053)) (node (lf 6510092317) (lf 1008895936929988632) (lf 9002947946860493013028) (lf 6510092317)) (node (lf 8389107765) (lf 1144052852273938448) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 105565330604086) (lf 1728715) (lf 1728715))) (node (node (lf 11476770955) (lf 3473693) (lf 6493992581253686394892) (lf 11476770955)) (node (lf 15772016811) (lf 1144008871808360492) (lf 7305793459875714990136) (lf 15772016811)) (node (lf 97926681115943860034904130) (lf 86871887822876) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 139653010145376) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 29139004497941) (lf 3211591) (lf 8781442890692871716878) (lf 29139004497941)) (node (lf 35737416605713) (lf 1135019264605519939) (lf 9076897092324469669996) (lf 35737416605713)) (node (lf 100344827939109294114947084) (lf 100066161770526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621353597059760200) (lf 882790749048438804) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7896026205551489900678) (lf 3383707) (lf 9445471638550141501462) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 900814488306286608) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726246480931749908) (lf 7084369475098456277038) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549861) (lf 1130512369261789222) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1409392645) (lf 9445881521099197104318) (lf 1098992668690514000) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 918820090991370268) (lf 7674728331454972461094) (lf 10773132750418740527108)) (node (lf 4362592311) (lf 7822194189957278826520) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 7822320312737077985344) (lf 8389369885) (lf 8389369885))) (node (node (lf 81000834017453136196747268) (lf 3162407) (lf 9002839847275296391180) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 12080144436) (lf 9445669815625443835960) (lf 97318390292621)) (node (lf 6912925767) (lf 6715425576528734748700) (lf 6912925767) (lf 6912925767)) (node (lf 1876069) (lf 882790748511567884) (lf 1876069) (lf 1876069))) (node (node (lf 117108525703317) (lf 3408215) (lf 9002947934765865107470) (lf 117108525703317)) (node (lf 16308920467) (lf 16913031292) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132676) (lf 123155906297886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1130494776001740822) (lf 1941613) (lf 1941613))) (node (node (lf 12416393365) (lf 86865915133968) (lf 7674737329858134196246) (lf 12416393365)) (node (lf 1405158271937314840) (lf 1135002771930857488) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 5839052823) (lf 7896107279136445759534) (lf 5839052823) (lf 5839052823)) (node (lf 17114783987) (lf 1130504673351368752) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1105927) (lf 17249050849) (lf 1130537662727225452) (lf 1105927)) (node (lf 10847144912193109418018) (lf 878297595452440606) (lf 7305739412282139934768) (lf 10847144912193109418018)) (node (lf 17114325175) (lf 7896026202248525037592) (lf 17114325175) (lf 17114325175)) (node (lf 778327) (lf 9298167925027583557696) (lf 778327) (lf 778327))) (node (node (lf 3154239499) (lf 3244337) (lf 9076861010750892507148) (lf 3154239499)) (node (lf 8707709976289488437388) (lf 900827140743299136) (lf 9002947964452679057476) (lf 8707709976289488437388)) (node (lf 7047028807) (lf 9371810766343270563868) (lf 7047028807) (lf 7047028807)) (node (lf 15906676933) (lf 1130485979371716622) (lf 15906676933) (lf 15906676933))) (node (node (lf 30238650343447) (lf 3195235) (lf 7674593213570546450452) (lf 30238650343447)) (node (lf 103916265447573) (lf 10200743952) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322920488879407054862) (lf 98967589650476) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1067481769849749676) (lf 1107970730551590934) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 121508719730837) (lf 112155286855696) (lf 8781397866791225835556) (lf 121508719730837)) (node (lf 12416622745) (lf 12214255632) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553853078) (lf 7379517383576880857140) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248985321) (lf 1107982275759226928) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 7231763265011608305676) (lf 13356032135)) (node (lf 1908903) (lf 783720897659125804) (lf 8781541988576371720240) (lf 1908903)) (node (lf 869299194305118384) (lf 9298077831044803428376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1056865) (lf 123158993305676) (lf 1056865) (lf 1056865))) (node (node (lf 44533509398543) (lf 3473723) (lf 6493992582353198022670) (lf 44533509398543)) (node (lf 131403519221903) (lf 1144019869408149568) (lf 9445777909713082318918) (lf 131403519221903)) (node (lf 630859) (lf 7084324430306089467934) (lf 630859) (lf 630859)) (node (lf 6912794663) (lf 1044920335231418382) (lf 6912794663) (lf 6912794663))) (node (node (lf 118207768879251) (lf 3162487) (lf 9445624759837960749076) (lf 118207768879251)) (node (lf 65424767508503) (lf 783713199668314128) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734856) (lf 109962706092076) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913395) (lf 1044925283906158628) (lf 7986913395) (lf 7986913395))) (node (node (lf 8191210140077751713934) (lf 878288798956634136) (lf 9076626836764408348708) (lf 8191210140077751713934)) (node (lf 1564843) (lf 1144024264971190288) (lf 1564843) (lf 1564843)) (node (lf 1549291054011318296) (lf 109963242962996) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 2072701) (lf 891820483057057819) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597573) (lf 115457138711704186634747966) (lf 1071965573368102982) (lf 1597573)) (node (lf 6510092305) (lf 1143997876692082712) (lf 9445777891021384646692) (lf 6510092305)) (node (lf 12953559221) (lf 7526974227183351070744) (lf 12953559221) (lf 12953559221)) (node (lf 1663131) (lf 9298059833138968330294) (lf 1663131) (lf 1663131))) (node (node (lf 7453250302387237781643) (lf 3408159) (lf 7231871351402665394188) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 954858784151855150) (lf 9002893914660080746552) (lf 26941055131661)) (node (lf 117111747322053) (lf 7084324429206577840156) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 138004682096667) (lf 1876163) (lf 1876163))) (node (node (lf 83418980732527781374738436) (lf 3375437) (lf 9445561706144642564110) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 14228414548) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323595) (lf 8265006123018195828766) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908967) (lf 936833944576983060) (lf 1908967) (lf 1908967))) (node (node (lf 31337759301653) (lf 3506559) (lf 7305703369191469744150) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 11543085072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 8264961095818015064110) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547829) (lf 1130531060959739942) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 70927023841345) (lf 1153035862406725659) (lf 4630683653)) (node (lf 12148121765) (lf 963877533110681628) (lf 8560181054193896308774) (lf 12148121765)) (node (lf 4228309039) (lf 6715398552731947221016) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 7822338327135587500096) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293049477) (lf 3309863) (lf 8560172032700990390284) (lf 95118293049477)) (node (lf 103915728511117) (lf 864791194952532022) (lf 9445795916415010439224) (lf 103915728511117)) (node (lf 118210990497927) (lf 98966515908636) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 936833944040112140) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516339626117) (lf 3211609) (lf 9445777878926756741134) (lf 99516339626117)) (node (lf 31339638579221) (lf 702645106632753168) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854107422429315212) (lf 139648580960286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792429613) (lf 1130504671606538262) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 253979) (lf 107213926793232) (lf 9076734915458884042774) (lf 253979)) (node (lf 12416639157) (lf 900818886352863248) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038389123694614) (lf 112161863598126) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783959) (lf 1130512369932877872) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2617434119) (lf 1157564759124213952) (lf 1130538762238869612) (lf 2617434119)) (node (lf 12282355879) (lf 900809546275553310) (lf 9002839867066505691184) (lf 12282355879)) (node (lf 9371810785588483047582) (lf 7527136356769936703512) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 778271) (lf 9372081002112122585152) (lf 778271) (lf 778271))) (node (node (lf 96217938911367) (lf 3424565) (lf 6051198666989325418510) (lf 96217938911367)) (node (lf 34637904994343) (lf 954868685058244672) (lf 9076843027138708570180) (lf 34637904994343)) (node (lf 7047094345) (lf 7896125283639350624284) (lf 7047094345) (lf 7047094345)) (node (lf 15369543845) (lf 1130493675953225742) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832446984211) (lf 3211625) (lf 7674638249566820237332) (lf 47832446984211)) (node (lf 134702322458773) (lf 774704900767711248) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448841) (lf 7822239236948668891180) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 1130494776941264932) (lf 1957999) (lf 1957999))) (node (node (lf 990895282651873428) (lf 117653516083216) (lf 7305703376888051138596) (lf 990895282651873428)) (node (lf 1515673) (lf 918839882200645648) (lf 1515673) (lf 1515673)) (node (lf 5839167513) (lf 9297978767246163886132) (lf 5839167513) (lf 5839167513)) (node (lf 140753999134952) (lf 1130511270958104632) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1253509) (lf 3293453) (lf 5534689831825006821388) (lf 1253509)) (node (lf 1908901) (lf 900814494413422636) (lf 8560226095687728234544) (lf 1908901)) (node (lf 1153027620231119024) (lf 117657945423896) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709958095056) (lf 139651667968076) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5436219409) (lf 3375425) (lf 7674584203072756809742) (lf 5436219409)) (node (lf 131403384938639) (lf 954873077803057219) (lf 8707908152260916215888) (lf 131403384938639)) (node (lf 1053954476615417994) (lf 9371720695450234617886) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257831) (lf 1130534357884059662) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615582834823) (lf 3342711) (lf 9445669795834234535956) (lf 100615582834823)) (node (lf 65424633159703) (lf 900806791724777488) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 8265096202707324796972) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 1071946881670430756) (lf 16443662515) (lf 16443662515))) (node (node (lf 6509813789) (lf 819738699561877528) (lf 8560172045895129923620) (lf 6509813789)) (node (lf 1466523) (lf 1135019264605519888) (lf 1466523) (lf 1466523)) (node (lf 778315) (lf 8265060178308352278580) (lf 778315) (lf 778315)) (node (lf 70926889361469) (lf 1130517868833275972) (lf 70926889361469) (lf 70926889361469))))) (node (node (node (node (lf 1597575) (lf 141304358953199) (lf 1153030366660919366) (lf 1597575)) (node (lf 319523) (lf 783715955829489692) (lf 6789194543922755797030) (lf 319523)) (node (lf 12685058221) (lf 7379409281792660979736) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 9298077847537477845046) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957921293) (lf 3522847) (lf 7674638245168773726220) (lf 24740957921293)) (node (lf 59926672416805) (lf 13087653934) (lf 8560181064089500958776) (lf 59926672416805)) (node (lf 125908377247941) (lf 7895981168451274506268) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 738675560435449868) (lf 1892547) (lf 1892547))) (node (node (lf 86321931657363) (lf 3359055) (lf 9445615749340171108366) (lf 86321931657363)) (node (lf 1466419) (lf 14362001475) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 109961766567966) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 1130533258775068692) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825410071) (lf 3277185) (lf 9445525681745670045718) (lf 3825410071)) (node (lf 35737953558581) (lf 819750793317302288) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364884) (lf 7379562416274619760686) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975260759) (lf 1130534359494672422) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1351813) (lf 1729453183866765376) (lf 1130533264412213352) (lf 1351813)) (node (lf 15369412773) (lf 10469531676) (lf 8781587019075087368230) (lf 15369412773)) (node (lf 8523341871) (lf 8264925054926368129048) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 9371864829330008408128) (lf 16980353229) (lf 16980353229))) (node (node (lf 918820095354028164) (lf 3457325) (lf 8707754992490189996044) (lf 918820095354028164)) (node (lf 130304812884133) (lf 918834384642531382) (lf 8560181070686570725444) (lf 130304812884133)) (node (lf 8486466154191170060422) (lf 100066027552796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 1130533258238197772) (lf 7852564549) (lf 7852564549))) (node (node (lf 6641530511650192507012) (lf 3359067) (lf 6789077440436839301140) (lf 6641530511650192507012)) (node (lf 64325255864341) (lf 810731499300257808) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449747527) (lf 7822203208151649861676) (lf 7449747527) (lf 7449747527)) (node (lf 139104127639725) (lf 1130512368188047382) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269899) (lf 105564055535632) (lf 9445777883324803252246) (lf 1269899)) (node (lf 12416639129) (lf 12080021520) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 9371900848231422787630) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577650871) (lf 1130531061630828592) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1237127) (lf 3219847) (lf 1153059509289091182) (lf 1237127)) (node (lf 100617059360903) (lf 954849988058832926) (lf 7674728336952530599984) (lf 100617059360903)) (node (lf 8657575993) (lf 105563317338136) (lf 8657575993) (lf 8657575993)) (node (lf 15101321375) (lf 9371909869724328706120) (lf 15101321375) (lf 15101321375))) (node (node (lf 95668115988618) (lf 3424567) (lf 8781316789903305113614) (lf 95668115988618)) (node (lf 61026049777679) (lf 963875879145463872) (lf 9445831951809099235396) (lf 61026049777679)) (node (lf 128107132035271) (lf 9371900838335818137628) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 1130500273023090702) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832446984199) (lf 3342697) (lf 7674674278363839266836) (lf 47832446984199)) (node (lf 9002839869819446395028) (lf 900805692213133328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436416017) (lf 7379562415175108132908) (lf 5436416017) (lf 5436416017)) (node (lf 140203773485231) (lf 882795697320525860) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080563215) (lf 1335312) (lf 8781442902787499622436) (lf 2080563215)) (node (lf 352283) (lf 12885426192) (lf 352283) (lf 352283)) (node (lf 6510256201) (lf 7896071253637961613364) (lf 6510256201) (lf 6510256201)) (node (lf 140753864818872) (lf 1130517868027969592) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 109961364422788) (lf 3277077) (lf 9002677717688710758412) (lf 109961364422788)) (node (lf 1044936280432230564) (lf 954857684640227372) (lf 9076734929752535203888) (lf 1044936280432230564)) (node (lf 614467) (lf 138548666662936) (lf 614467) (lf 614467)) (node (lf 140752589652176) (lf 9371954912317672259668) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 10134659219) (lf 3547567) (lf 9002749776382260445198) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 1135017065582231619) (lf 9076861048134287851600) (lf 8781442908838841073806)) (node (lf 59928551710733) (lf 6715425577628246376478) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781959) (lf 738675560972320788) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532435) (lf 3375485) (lf 6125057705276382412822) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 1008893184392282128) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134419) (lf 123156845821996) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 1153059504323035172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4362330129) (lf 900809545872900120) (lf 8560181053094384680996) (lf 4362330129)) (node (lf 2056347) (lf 1135023662652096528) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 117659824472116) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672121417788) (lf 1130533261996294212) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))))))
set_option maxRecDepth 524288 in
private def p39759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52343568023004e02fc0c393130b261734a4780ed01ee444488591130dca441aa47d0e701d649fc93b86df291d439e88291312242439c2d6819d06ee313aa46c5790efd0cbe9aa84010d5a0cbc194877d291204fc2cf512f8db61be4888948f01d643dc8959131291a44baa47d10924fe476493e926900aa1dbc2d686c108fa12cc3c2896b121d444607680f721de442c8899111291b1b043b7870f0f0a255c4b5c97d12d5522e04680daa0db03b407980f720d952260589313020200aaa16c81f0ef650b43b25487844a0a2401554858c260fdc9b2881f0efd520e4228762a9030db4129547f888a11baa3ec2d10ecd51ee00e86ac85db0bb44118764a8f311f402d84b2a8ef22a44b6c96712d951d61928400a8e70fa41fd82c4a8e3088c37e86aca8df2084070546d8c325054083805f00560a24a35c275058951a64ac88cf92e2233aa33c70d28cb0944a31c76912a951864bd88caa8bf208c070545d8036008406d545b850e0beaa2ccfe706763c92a2bc985125325e4494545599b6349c0f98bfca8a70104253545197be2d9c0fa8b80a89f1ab43f587790c315136a1d940ca897339460281f31a5d51261f088f7131e23aaa23c43108c5511620487fa892311ec248544392f62432a20c6050c2e14c2a1fcd1f03f6319aa1ec21d046550ee105820518bd1fee3f187faa87303c407b90c4a86f017c03f543585f61d9a3fcc7e30ff150ce5a58b4102ba2ce23bac7eb0ee950c623d86b509a61242a17c873114d50b614384008eeb1dd430c542b86761adc01a8234a8531ad426a870ea84f087c02b836b04a250961d59423915e25ec4705421850e024c06c541f81fe0502a0ed41508aa1144070541b8cca115441740c3818600440625331889a4cc2a0cc4490fd21ebc425882ca82f104c39c87fea82b06ec0f5480f8fd2112432e884d105a1be420e8635101e1c8c0a454138cba504a289c287062e0c02286c50d0be6144aa09c7e9109a5046224882ea81f21a444c540d983607e4647540b842608341008c10a813393474788371d19501ea038c1904163172a03c2050422332223cc63f101d05263f3880d101e1dcc36686ac8287050c009814888ef11e41f1847690bf012c251485d801a217c42e47298e5213daa02c0910a320302a01c06d28054d7618b935ca77f063404681e68013002400093bea80712142e294018dfe13029ffc45310614ff635b8232a7f7113c41545958b22165430c53f98dba1c42431c09305e2036242dc8e111ca216c431896f12b64fde3d586830e1d4f06004800127814fd63cc87daa7e7012c0a253f1a79a238a9f7c97b12a94fb643189390bd521f6003800110fa0eaa9dbc1b9276d4fae07f818c90631fa441853e992b64f9e4b388e4a7cb17b4333856aa7c7120c110804d00554f862bb861890fb046c43e88e2a7bf16142f544db89b64f229eec6cf0a5212a29edc5210ad14f669ea870e90fb25f443e53d78b76186277acef71dea18629ead3cd12ad4f4e36b804d09494f464a48908a79f24dc9e6c97d11494f2e26f93c98dea4eca9e3c10108014f1607f804906ae0512456c95f0466219e43388aca78706fc04b53c18d6a1c3c9b98492a77f17ac9bd8492a77b02840518ca0a777259c49c53b9812a036a9dbc61907d6076a9dac48509754ece24284bca7631c0c17e53ad890a4eb2995c0210321226e2a5886b1135248e9958922a75f1fa413186fd0e0220c29d6c70309794eae1118262a75303fc0c353a78ace19da448c63711214e9621281d6a74704e49d0c12700554e7e09181330055075e31e81d6a73b18e42ce539b8dfe4e6624284c0a72f0f4420c9395863611ba9c9c4850e0613029c1c1b927054e46111870304c54e3e20c8472a71b212442588431c9d21ce4b88872a71718f409785a2a70306e49c0491f931e247a9c4c96710fd25964b88964a70f18cc298499d92e226729c2c7e7101d24c64be8902925b263c496486b90d6248a45ec983117921a64348930a6f306e49bc53838c824e0620d81d8a6ff0c64238537d92122524455537b920625f449b53158c824c529bcc64326dd4dde1e9871d0fb920ae3f4882aa6eb1c3c9b9c90312fa255a9b8c1bb037e036a9b7c42903b14db6391874ca6d70c649ad536991ae25e44c253678df21d8a9b2c69d0d461d8a9b1c6910d261d8a9b0c86d13114d7e4c6897ea6bb1064237535b87a211ba9acc3c7262d4d5e05c81d8a6ab08941138400a6a70a1c165535189e61862999c7e326654cd621793349117260c445534fa67e118a9a6c237083e0b129a5c0d703d94d2608381ea91ab260c46a5347890e122430c5345939227140155343864a4d06143841f08014cfe4c088f8a67b108499dc12d26254ce65f681ff1a3d4cde0ec81d50842051299ac32106f94cce31787fca66306ec0b981eaa65f1b4c253476b91461da64bd88ae81c31da434d876a81bf037c00c80e091fb2664231886f90de23f2464c86f1191253642d894d0d1d4cb6993881aa65725a44ca532985c64c9e4ca88c792d2231a461c98f11854c9607f802aa64706ec0f653218aee167a4c0c98313014c7e02e80da912b263c44a4997932e22764a5889c931b263c4c6531d88de4c6e1f28392a6330f1498bc41708dd4c560dc80bb112310940ec486d90da22420ebc1b9025e075a989c1b903ad) (ReplayFast.packedGroup 6 0x1f2c13f5493811a0372a46c08d01b10bc60e684e9090601d403d807d05e21b3c29684a90182031431e8023011a120c41184f72912523a178d48d1046439c4fc84f703760bc42fe852b03da524604680c085e3120ca4481bb10464c4ca47808d018200ac24c851d02020cbc200866501ba0494178824510ae09fc3e88810a91f06ec0f381ed0cc64d54241931301fe00ac0c680b3011e0f04410840107161f6aa46c47528dd52260dc86030c164c4c0f581ed284303fc046802aa77f00849df540d817a19fc01081bf277d0b0e3058400839b0b0c18d8419039a501e2238822a6934d2463c820d18354d26102821319c90cbe0dd93490c310bb609382ec839b50341618419063601ec03e867f039a0cba289c51318f20804613451383f2084c697432fa62a06e424181d303b2165c9ee84a90dae0b3a0e6c07b0586106403e940d0cfe4c5441081cd09d201d419780b10a260c6c03a9421280e0362289c4190636144c1e987db08de09fc2219485844650b63808262a81b0b0c273940b90aa0ae2a03c44526ba09b417e53a1a81a081460d81f3184d144e2228512a21701f440242c380fa139c1618805900a197c60ccc1918be07e468c4c19842207fc61348058cee18dc40282110416306a402cc5f040a332a2c0c0dd0512023416642c389ba13a4241807500f601f487384f703724c5421285810bfa0b0c9ee84a90dae3064166880507de07b260cc07b090601f4873931500ea13a426e8581058612a436b93dd0bfa10940dc84f70162306416383ef050e501a60cc48300fa27e403a807b21ce02c401584e909ba160498a82c309521a4434a85fd0c86109441081b909ee0c5406e81ed03d2113422a817f221516068738425262a20840dc89f909ee120c0ec9313016200ac2c0812701fe040c25486910d9e30640f585c907e6113422a8811221530668738425262627e40dc81d9016200ac07f84f718320fbc143940a9833439c212860b102213dc331866513f23064226910b8f82215c3eb41cd89ce120c03a807b00fa07343538693285a442c87381b9262a1094254863d03b24c4c05893a0a217120ca3986772216183498a8425112202c498993a1095151ce2419472a85b0734391872b00ea01ec03e831b08320b1c165827508de11dc2228447065e50b433f54738c6218cc254432f81620cba0e6c4e700fa0734a39831b29070f4c23b5473857251be571946d9c9a517e1088c7895c7085c507c21318bd27e65078217042627e2507cae30422283aa05c0dd03cd30660dc842503b202c4989802b291203fc200860b03d519fea058c188cfb0c6c23a42b98cfe17f433e41cd839a0c6c20c82b907de208aa16c84d01c1444e4cc88f387c223fc479511186fa30964c988df92f2237a2c0c4830d2a1604254863d024e167a410c4830da612a431e859926250ae60e6841906360ae41638275104130668888c1903e63092888c1f9040a3232410c41908de1114a2f432f8dae120c98a84a910420bb631e9312839b0ae4273848300ea01ec03e81cd221606e498a842526260764058832f10420b1c18a9111291200ac09384a90d220bb43b287e90801444635082ed0eca1fa49aa482189061b5c9f1812709510cbe8858425037207640589313262a120c1fe9487050e049c08184a90d220cba27bc4f71042085c1008c1c904313dc61281ff18b913de0fc82130422345a197c32f10421db2197c4f70c31073615c84e9090601ec03e82c3065e12a434886d32222073487388490ec5073603d848300fa0b0c19784a90dae1a6436986910c0a17f42ff84dd09d201d421282c7059e0fd4a438287039a042c88987cb07ea042c143828907de171c1e0818f280f03740f6536f8b16311a897cc5b042e31d2638d12f26de085c63d8c490f0631c29b7cc570aca3172897c2130422390c6f087831c9d444e13f8263071e1f6a888c31504f21d9440f87da900b18142fe82cd07de521ca1081eb01fe074a233c2050422332a197d3150c66439a161c63d0c62439a15cc4e700fa1b3c161831b05760ae419788050a521d2a197d10b05eb06e40ec42c38d9e137427484e700ea01ec03e84c305860bd4401874b092e4c54294910b08320f4c23783ef08ce4d3434e879a85eb01f403d84e70d9e120c17a84a927ba4c548858419065e119c411c3d308dd119e41184450ec90cbe03e84e700f6120c17a93dd0d9e12a498a910b0a36130c03a84e909ba0b0c37c832f08ce1f6a197c419065e11ba885d44d100e439ea0382170426083460a48078cbe19da197c27528e61be437e86a109ba139c241807500f601f416283f507fa0a24a43828728de51b430c80d9020e15fc1cd832e85eb130c03e807b00ea139c27484dd05861b3c2418585092e1d2c3f7880705ea1be487382c5225e0a2414380dca1cf13a413a87da865f41b487382f981d6039484f42f5900e20143f3948305ea088411b82b30d5a15e4a42859f26de04fc080840110461d9422884452816501a17ad473058a0fd41f78225290e1ab42bd942d0efd0b0e36784830a5a0b0416182b509521d2c3f787e710062014197882322161d9417c82f4a2171614350912f011a02fc015812726250cbe3728585065e4d54200912f2912441e04680be8dcb06fc0dc80be85eb120c2548585225e0fb4411876505ea1144225827f0f96)) (q (ReplayFast.packedGroup 6 0x17362e686070b9d50ae03793aca7f715dc2e553498ee61b4c356532f8b12124a8b8d14f22e2059a955c483265d4a961bb8970a4fb23d44af870aa34711f4259816322e341b44884c658b5e31928a7c6eb0b6a12ca1ccc6ff00c612fa1cbc39707da0e62897c03b2921437602881df02c542ee10e942a92e3087c84c487990260b4407040d3843e0b6412880d3116625c443c50af8026003c0c350a1801e062284cc6e300ae094a25cc4850971421610f80fd032e0dac129816720f722d4836c96711050d8603484bc847b1edc3dc818a827b08f409e835f86c20f941af4c7b8c6231c632d867698d705d433185ca985304bc31e859e831f102420284071aa1062e0c7801b031527e63dc93fa917f03fc09f48a58c6219da3aac02101664cda3a8c7550d261d42410c7e30c56028ca0b8739055607ae4c381d192d222fa0e6c1d501fe4cda062c55b18d9025e03a807b00fa139c27484dd039a0314635827904e209a404b82b908d6522460c4097a6920fa41f183e50906439c27b89f90852108404b81e703d60e44331866524fa215c571940903a203cca5190b083a3468c97391b90b5e066c89741cf81aa0c7204bd0e7084210a44fc84f707d20f9c1f184830986074441080ff0056073c04b860903d9073e0f281ce9043439c24181d50c7a19049ee84a90d5e1b4c41080f318e242bc84c90cc9043208461a88a5185241b43874c29a4124a9497b917106760a946144c498dc21c3a0e8d0e7084210a44fc84f707d60fa41f184830396074462490a103d9312627b84c30c0e198c33281e520f6421461a912f217631248a49171229e45a486e821d0d6e1b8402d94a70e1d31269558c4918f631f462e833f067620dc90993bf8f86483a955c2170cde174c6228c590676167c898c7c3242542ee61a915f23d642ec10b866f0ba64abc62c910b8f86167a85dcc4918f631f462e8341106e4aac3e192aea10b03b43368c790346069c86d508185020b8a83dc8570fb931ae06281cd09ba13a4273848300ea01ec03e84c322164d2487384f720f6198c84081e522620be40e59497016631aa840c4f70cc627e487383e907c6079c93e908101ee03c484294a52175420684080f324d252948cc5081a102529484e527d87d20f940e5927ca26301ec0e6910b00fa01d427384e9018a4d244fc90e70842448427b84c309ba41ec33183e907c6079486c82f9277e525a890c6d7048931ae8908c6b226143661c7838704fd31ae076949f21b2068c635549780fa01ec0608497292d44c68ab9269295649fa890c0f701d6448489890dd2957068c2d6912ea4fb181c0f2808d021600aa83dd0e7084210a44fc84f707d60fa41f18483282a07b40e7907b03a24286046802b01821474197507ba1ce120c0ea863d0c824f7425486af0da61b5c83d927d01e631c4850527da13e455c93e927923b2162c1a094a9854a352a0e7c48301fe073c04a802aa0f703c483d41cf88420fac1f481cf028a52762c98618a693106c9a4548f811a02f2885c4e705722154885548987c60f94403865f0c6e18c431a9473282a10ac36986d7283e0d7a885c4e7221520161f483e30cbe07b2062c4e700fa0314a058804a87302340608633100e522a83dc0f72872424c863907b21920a7c0d1858b185d098e226845104c5509e0fc82111a31503619e94268933112c1c842f18d5600aa0ecc0ff031103160e684dd09d2139c241807500f601f4178827904e209a40ec9489018a02f4873867f093214742968023037e02340478319088e079c0f6860b0cc61994200940d01c20e2c196872d0e0a1ab2a44c1d9090606e4289949d063211444fc9489291e06e4241808d05ce030401584010a560404989549d83b2524ca4e54a792aa25ec45780cd04a1468e94e91a3294b16bc0ce912ea947069c3368c4918a20e7c62e54a18eba153c48c89831241527e10b82130aca315aa47c1ed291217f4a47549d83720c7422381ed0bfa182ca4754958fd20382996c2e30fca4cb20ecc4c3292a19fc0dc81d8a92b130c0dd81d9269130d60d381a322bd208684990c5215241ec10e86b720da4f64a1541d98906074c0ec863d0c8619049ee882109521abc61a94078cda4bee2ad8e6e98d7156c6355099834e19b46188c7b0e7231aa61ad09925f6431490492a525ee08cc9f88c34a13341b4387895512f622bc48688a5212642ec8549099043a11f402d825309660d8c1b585a527d64212452c95b12ce239445292fd186a4a9a836c6e10dc648d2452c95712b625f44b388a511ca08cc8f58c35241d08ce10e8031054a08ca61ac1a7186a028c6358c6f20da31a261acc31185e30d4836c2170f060eba178c4dd09d2139c241807500f601f426182f10a2606eca4a940703a6076431e864127ba12a435786d720da50e60789439212642ec86386e1043a11f414f870d12ae25544be897b114a2434119823100020ccc25981450b5e03fc842549585f25254a03d40721cd52560dd81d90c8203cc07b81bb0906074c0ec88210bfa18f432190a109521a6436b949b18e20f34092835b0fb600ac19287df01aa5252a4dc1bb088e4c640f5946f81fe0512836d09f24f249dc93491d90dc222b6387821d054a00c445642f9a0da0be483980f122110bc603e82f128de52662238512a92f2b8c63c82111c92175c7215495a85a) (q (ReplayFast.packedGroup 6 0x1042419559094d540602f821f069e1b8423e88af121a094c12884b306c60b442d2818b031a0084a8080dd21ed54067b480c70a8e4834a8094a2aaaf1be439186aca2e30d3c26786e108fa45c4a29d1890b5e12cc489894912ba54ca8b8d14923d645c4908870100c2088c1a784cf0dc211f4a16838f05a2556c8fa80412a6625544bd890d09661694aab920d00fe025ca295557a3d64524aab955d89061dcc9a4875f0f81556e01b942926e64cba8b8c34f099e16b4a5a8913121a25244bd895d126a17ac2c2858b0b12483c8fa86d309060104253955b231203f48b8555b8b0a55660208483069e1b847b4809729b25294849920b03864f740e68b36aaaf483c19f835f18955556a409553a8c61c3aaa8c01101b945c623e9170aa9f1b841b785b510b60eb2aa6c22304c6079aaa5c257292553de8a48f692126070c07894f68eab19043aa55498f561a0c385532f88f61ad4997553f869e0aec296953f0e9d551e35992110f8e483aa98c47d2a6121f67b68f690b0a21f419f8595241d55163ba8619020e160a174c2e92925550e0379392a93b040c30c45978b2e5272aa0c34f0e1e5294359920b241e4d24a9fc72327f24832a9ac6df2a6954f610f82df04a154ee23d8492aa73087c12954ed843e1b8ca7654d9808e5362a16c06b04460e3ca1654d989060d3c3708c49294a1abca6c920aaa6f1b8c10f8253117223d4a9ac95f12ee4fdaa99c711069d54c62d784b2a913087ca44552f8dc652eaa96c0910c3154ae35a86dd0e1954a63598c488e4b1c9430c5527a6e63122a92c0fd0332059a2dcc5bf0b71548e45c868f11ea254aa90c4c32765547e242806d0b8a12faa8dc057210953d631c859ea413508c1d648eb8dea36121a7c8eb24121bd41a784c31b0b121403184bc91cf252447348eba41223ac13e91ea91d74824475827b23b123ae6c28061239a017c8c488eb23f9258e4be89629b0b482413e91fd241209ec8ec834f098e47d424192090d92130c02084a723d609bc8e6805b0dde361490885ad06da520445c88af11ea25ec4bb88e10f561dbc90787cf0b32484c8a4845d034a0eb26c2d1eb24120d3c26391f50d92130c2418041094a129c8ec826f239a23ac8c486390f921f14a7a8593098e47d402081a901fe4764909845d241e120c7b68f692a360d8c0c685c30c3213cc28e851b0056424c9058809044a0a8c3f882c91b09546e02d94bf115e25ec4709519834e0eb2a7ad1d923d6484c22e920f2292167c1af833f0c0e19d423b866f1bc1539e15186bb0a0e539aa30d4610621531e01080e29877087ca7a48eb80b60dac0cf9511115e25ec47094c68b47263c47583e0869f168c03185a3009e48248fe951900be01848c491cd0dde1f343e99211241e16bca5a876f06ee0d3a60fcc1f2a3630eaa5dc21f297554760a984b2aa3711440f35519a3fa11f402791eb00be018402e9189239a43dc1b586ef033e16bc25989112a2f259c44181df02d154563518766a2e316d41b79170aa230daca5f45a3a412544c2d1550f88f60694a87550b807a01fa2d1c5a3241209f4a85827b23b2544438e807eaa2300ec0789092aa1747f403e950b231206a48f5826f239a53aca889210a9c7538c0b045a3a412168ca89c4850dea138c25e54cf8f56533c45c550d8f7e0e5a2d1d20904fa1c74a8645a18b4217fc2d1550f8b1200dc2f58937127625f44a4890312ea124c34187aaaa1b47f4a86826f239a47aca87827b29d648443e481a723b247ac909845d08ee3152a75c05b29d5543e8f581930352452413791cd2a1e48443e487c524260ae4907835f0cde0cfc5de550f8dde016c2d6836d2a1e52d2a88d14923d61f243e292130572483c1af866f067e37b2a87c913121a25244bd8975126a1eaca6a876f241e1f3c909550da31247f4a85c26f239a47aca6dc36b0dde016423e85af29b612caa84c7bf0b99541e0d19148a92f16942d694970319541601980fd0b12540e0e18116aa03209c41281eca9ff120c25354a7a94e12caa7ec63d03a953ee3498766a9f3183c30485c6a9ef2d7c5ea841b03a553d6128831328c3518445754f387ce0beaa78c44307220f9423754ef92f62202343c6870d0253b61b58252a9b314b425454cd8906011ca6c46858d0a1a0c34085b5229e0dbc1a7c913299a1eaa1a4c34f06921002a75d4b5294e520610f9480a9870db41b594c3242153a6481858912fa24dc2f754e78e3e1ceaa72c2d103ba5232a71c1dd2915538634f86a10055537e16880dca9bb11f41bb914f29b752fca53d4a71225536629684a4a9af14ac28e86188b7316e430c54d58cde17b2a69c7af0d5953462d284c0a99f23d44bb494f92fa253c34754cd929225d24b7c97b12dd532e0018166a9031bb4a4054c98e461d9a9f5c1ab27d5531e22d83aca98b170430c54c38b8a46223d6c28f08011ea63d6868b0f51530610f86ed06ee094aa5fc21f0dde094aa5ec0ff229152ee16c8250a9730b4407154b788b60c4aa5ac47d0dd616b425954b388aa1994a0a527da4fa22e2a58d42512e152be15b82af080152b61a88144a957087c0cd836b02c241ec12954a7929222daa52c6b10e1d528e37c87c10d461db2a4fd44312a9525e1c39210a9130b6c128546988f61afc2c38492a8a709bc134920923b24fe422d94690625173e24284dd28a5) (ReplayFast.packedGroup 6 0xf407f93eb0b4a1c3c4ad8967127217ac2c285870389058e9ba94dc82bf0d3c371800b0352556c8a4400ba312058c8f5819b001601848c485a900b247f438193b3069e058c8f5800b231216a402890f700b247f4381826923b212140038061098613748fa86b502be25d490984c10b4a00242c285890b0e4524907803d00fa1f0c90886df10b654d41d588f50666221c0a2816500420dc20afc34f231216a402c91fd09ba47d435a816323d6130c005836f02be4844004807d04d2161c9df95008b53058c00580610d0a24ec3819520859f077c22d8169075a239c44242c985920f9c1674167821a06c20b1c26d0015022626e93b2801746240ce9189239a002c04490f7069e015c342816709ba47d435a84c30dc6087c0b191d905b2519a0b1c2790015022602b8685069e059c26e91f50d6a130c37180630112058c8a4821f0e1a255c4aa897d12f6240c457825105a2124e06e8375807a0d3c35a847b004202348498033038f124ca348585038b52b4907416380ae1a140b3816189ba47d41a784c329ba24244a4895d0d6a045e371870c81130d3c02b868502ce13748fa847b0986018c24286e3043e3dac7b381af229203f42c494dd006e24244808907129225ec4b388b710b2220443f800d2a0a045c0409093038e071404490f702c605841bb94012421058602b821f04aa53940b041638b4a058c1b8c1dd01b5022e03193988113015c0ef90dd011602240b085ab0b520dc41ba85fb07c2525c4a2507b80ae087ca92907b213125c626a932e82cf015c342806302ce0ddc90888838dfe4eca0b3c0570d0a4fa4031834f0dc625c445c88f512be25dc9d9834f0dfe5524908400ba312473402b868500c612141a786e323d624ec1b584c312e222c445c88af116a25f447a897b12ce21c449e88e11106067c26a83ad075647d4199804127d242140b48167229203ec001800b03fe080c0fa85e90b0a128c2e7814709f21a64055802b0166424a9f4c48527d124ee8c48685090a0d3c8f5819f1276473410f86e306d6426445c88f5127a257ca14870f23ea1abc26e85cf0b0a17ac9f4c5a50b620e64908493b84d224eca158684927701f449d497588ba0eb49f4871292770d3c8f59189033e541c36f85b106de216ca9a83ab11ea0ccc443952502ce452407d803d028a16142f589391276259c4a4895b12ea4fdaa83c6850e06018c9d99211069e1a1426e91f50d6a47ac3819189033e54043e1920f0e26161c8c4819f0d0a018c242895b12ce24e4a68d4d10bd554068f591d92426117415c84770cde3172a6ec037265d536603194cd8df64ecaa29c6df2aa64a929fcc7230e954fbe37093f927de3122342c6852a0e514c1a794cd2312017c8fe86e1099e1a140c980ff27f225ec4aa8710a99b0d3c8fe84cf28a61a140cf890d29ba551c8f554a78d9e5332486c21f0dc211f4624895512f622bc486951d04a54d0e2259342a92f252c4785453a39a09b434293dd834e47aa99bc3330289334647a88b88d0b33441a791fd0dc211f42678685035e06a48f591890b5e12cc4898949116e4cdca7691cca66f334434291fd035246242d7834f099e1b8423e84b3121a25ec49a85ed0cde484c489894912ba06bc8f5826923b20d3c267845b2a52553c90787c324211a161a791fd099e1b8423e94530d0a0d3c8fe84cf19a200f4370847d00be03fca4b84b3121a25ec49a85eb0b0a0f340a2520b8bfe171a342c685069e47f426786e108fa47ac90591890b5e529ca76520ba3fa0d3c267868519a200f43708f6900be03fca6c91d927f225ec4aa9429189254a4a5291f50d5e483c90584832a7e16649ee9337283d4fe610f847d115e24349fc8252a9b30d3c34282470e0e0c1c13f53f989664fce1b185a503191a168e6826d23fa33448f594d923120d3c370847d099e16bc25989131292257411193f327f250a46248029241a47d434286fd2a824842a6cd1fd01fe5364489894912ba4fce1a784cf0dc250a46249529294a4fe48fa86af241e482c90684830b321c8c9f9878d28e15366030834f099e1b8423e84b3296a1694908838f0319519610f93f905b65192a6ac1c3015533468fe8cd12292535490887cb0f8e484c907858b069e133c370871112b6259c49c866f0bdd53561a784cf0b5a52d4486897b126a17ac2c5920f0fa253549095171843e0b6ca3351318cc24ffa668d1fd29b247348b8834f23d6133ca759211229201f4668920f06be54a419f858b12b62edc4b388e512720ebc10b85ee99a30d3c3709149099e556c8fa804109061b4c253858519a253349059131294933468a48f69212653f40e187c324260ae43378cd0a2630d3c267895b12ce24e489854d9a3fa45c41a784cf22921b8423e94d9231216bc259890d12f624d42f585850b16162490791f50da6120c020807d094d53668fe834f0dc2452426791eb2ab647d4020848322e2088c23e8f6d04d201f48ec845b29ee53649088701285a0e3ca99895512b625ec4b3890d11ca12cc1d785a5067e483c36993492aba1294a6684f1051e1cb2a6cc34f099e16b4a5a8913121a25244bd895d126a4f7ca6c5171a3d645241a786e122e24734a8091890b5e4212a80c34f0dc2452426791eb22e24734aad91f529d64844a80897b126a255438795290d5e483caac8585226317bc3379130aab3)))) (q (q (ReplayFast.packedGroup 6 0x12bc07690ed21ae43e4377866d06e243cc388895b277617bc2c2858b29fe1b4c87f44af80123d9c5f4897b0a8212bc87690d721f253ac336837122022fac87986f905722124249936506c61f027b3c00921ea03b45f6498f931e3da42a090d71ece41aa7b4d091228e3d9e33681c317d62d7c4cfc63703a925ee4c1897a931f03b4079906a9307150429f90fc92fb09ec4b0c05f276a2584004497ba1ea25e62a1920292eb181c2cf4973922a3344128496989a2132c8f949678d621c2a4b0c4d7099647fa25fc703097d257e07680f721dd254e37a84be8927016c24942cf80a20b3a4a8d3472a89252e02c91a292931b8ca5540d380a6034a0e6c1b90399251e3719170928b1b8ca3249438dc655524a0c1bb2a9920862098820927f088c9d7415f8906057a49ec4cf2a511a1e02b86869277120c9a4493988fa453a49bc05b2a2124ae10e93fc923b1f8ca0b480f901e504a48dc64126ad20063f1880084630874118422f843a08ba11ac21d046907260da81c8891f11ec247449588f6125248cc39f266907860db81e084ab087c12a424d843e0932259c47d0965094610f8250849f087c127491388a24d2a40bc7e5102d20763f2881c90331f9440c47fd8fc61ff23ffc7e30ffd206e3f2881a91ff1354a6e489f91fe227a449c8ff112522464a588909213252c49548f592962472474c8f511d121964a48864920725244894877929221da478c969123521ee4b4887a91af25e446b48879306221a430c98310c123be4c18918915f263c45748dd931e2372476c967133d239e4b389729143259c450487192fa21c242cc97b10b11c864b087208d1f254c34748e592a21a3a2fdc9470bf522e64a185fa915f24fc2fd4891928a17ea443c9410bf50f8647883e0910b23bc1f0486191da0f82006c8610019216642c800c90cb219400648818d461d3243fc1b929f921f631b880690c7016ca5f4399890a0e621b0c48506c1098e111826290bf088489042338d7a08ca394c4870e5111e63f3847890b7120c42f482f888a4d72416c7e9282120a60338862902b06e4448410b837a042a3bfc7eb0efd0a4e112829290231fa4414480d8fd220b2405c7e9105d074e0dc81d283ab06e40ea41db8372076a122c2210489128e24184a28953120c254472d8fda1cb2404c7e710191a163f3880a8b831f9c40444bf890a12fa198c2270661160e244858283d306ec0f441ef837607ba0f3c1bb03cd16ae3f388108b53105499944a589061292260c6ff2a3d12f63f4941a897701bc9c844a789064f4a249c483099e52fc0f688b90d5e23d4253893d0b0a17ba1a7c05500b643b20afc5230949002e1fa83ef07250026005800923fa1a1402d91cd04da47ac1a7870709da069c04b815f169d0dd60c2825701bd002e00491fd0d0a016c8e6826d23d609a48ec815f0016017c1a7807f008200f401d91f50992116ca7b41c78aee171a0afc07d001606b48f5805f001247f4342805521ee016c8e6834f0352452437084cf2ab647d4020826923b2116c241822329ee057c046816182d600aa0afc00b035a47ac22d834f001247f426781a90d0a015487b805f291653da004c00902be09b49ee415f869e057c26e91f509864734371821f0012064c005805f2ab650a48a4895712aa25f44bd8903115e05848f581c700020944168827923b20b6424990f682c3069c004415fa39a0024242800b00be12ec25e85bb0b821a8434886fb241a069c8f5834f0dc600240c984850016017c26090f702be47d426a94292ab6255c8a4897d007a03fc48183750055057e00484850016017c7b48f6d008212942e786390c3213cc0d194bd00550026004800b00be4eb4004800b00be0d3c8e686e302be47ac0d6816123ea1354aad950b2291058600581ad0012017c0b044c1801606b41a786e3043e017c02982df04a222e447a895f285247d40b0c04100fd057e005800900be0d3c8e686e3098205848e68009090a002c02f84bb29860d3c0af800b03524524004848500be12ec0b784bd0d221a842e080410b9e129401584f310f905868e68009090a002c02f84bb29860d3c25e86fb241a1a442d2940324221b8ca409537117222bc26a88f512f647d449e897711c2173c3d587a9075a16143b78813102a11642f4920f2426199c0b044c180fe010401e91f522920dc626a955a82bf47d426a815e82c31e4442b4009801600248e6826d23d60dc40d480ff007a1c0c0b0834f09ba47d435a84c3090a017ca0184c12422169436f870f10b6256c1d58967066624e49ef814486e300248e68703069e13748fa84c3090a002c02f91490b125374481897d126e53420b1c7730f8100261a786e302c213748fa86b50986002c0af94032422058c01e80ff06e216a42d280090b0a161c0a2920f06660d448f5885b075516a600580ff007a05841a784dd23ea1ad4261805f031a1c3c9e0895b0b0a259c0a288e506660ecc1d591ea86e30d3c129c6b503d9071e00580ff007a0d3c35a847b038d058e1a786e309ba47d435a84c302c645220f6c6e3043e554c1294161869e13748fa84c3090a002c02f8f6906c605848e682230e064e4403e807b2806130490885c10dbe556c8a480ff275200ac13180d503d907161a6840082c3130c26e91f5069e002ca01921102be0db48f586e306c61ad402f81612292) (q (ReplayFast.packedGroup 6 0x253a1d9d34906d215048eb436580ea01f403d84c309ba0d9487090ed21e61b8c35a837121ae03fc9f58363076607b40a2858527810d968e7836906ca47521b4c71321090d9637180530d6a50a41b881ed12aa0d8c3b4908523024fac8a14085815600240428087a1f215048ff90f900ea3192042c08504f202ac261808721da43c402b86e329da0dac45b890303da130c35a90f309ba54c487a4087810a02ac0048087269201d48e740cf833e0dbc1b24087819e021c13c91e70d6a01d4261945323de15049cd91e8810f0144261808686cb16c462740cf84f2130c26e909300a2021e38994ec810b09e40558009019e438487690f921e2258487a834f09da0214835827921e2258487a86e31dae3b4c03a807d00f6130ca759101131e06340c587110042041408389550ed2094416889832242528c4138665295e186429580c0810b09e4878896121ea11f4371821f1da23b54183807500fa130ca759101131e063407d80ff21ae00bc87b836906ca1c444ab895512b221743b49443133a021c042825109660b4429f89830a7a169ca5182e31026207c462910310c2221c33587f71079263e1b181ed13061ac437c90fb0e461ee43b149618dc601d403e807b0986137487983712852435c4ad80ff27ce06341b18253278216140a28333034e0eaa067c0ab0012033c8c2827900ea130c26e939b22fd033e055807500fa130c0048f6b12c2263c0049349266a014c00480cf031a0d8c7b69538819f014c00480fb01fe3db40678250a28f11548a2c6652645033e029821f001215048f9914708f61ad401b870f12ae033c42e4f6d8ed225542a08f6d23e525867b580ab0012263c13c8009212600249a4933500ea01f42618009228a0d8c0c680ff229615044b0514b80fa025c5a74f6b84f202ac03a807d098613748a591c923da479c02986b51ed603fc0c6836303d93dae8f686e31ed5452e004914b18c947e6319852ea297452c8e7c54327321bec8e7514b8dc6014c8fc86b504a60dc44a18363031a03fca01914aa3f3014c87b836d280647e287bc6e321ed4856a21920392aa31228a2c05321ef54e4389c7690e2531962a193990df6485260fc93112ae50a24bcc363031902ae055920312f2307c8a290e104da43c40cd8c66989b1acc387497d806625f260fc979240602ac6328c1f21ee09f487690e121e20dac877819b08b63134a788c54a397150400451898d7e54ea60fd203001202ac4bc8c6521ee150413e91712396475c8f482d91ec6461c0ef819b183d43de13d8c65a1ee02ac87089792406468c87a819d18ca438287bd1a312f202ac8c48009230a03b42a091ff239643dc8eb86e303be424404180d2a313468c4bc80ab001209e48c4535d8b62478a9abcbe902a62f1a9a5c0410d9212929a4c54123954cd637186ef23fd4cce5a0815117954cbe22881e6a31315048c391e9239603b40ef836b16ee46245e3532b88364c4a98dc44703cd480e8d1914521ea02ac87085af240625e4004827b12be2fa2901d1a312f2064c0558009228a438490190f8a28b468c4bc80ab228946362d6918ca28b00248c280ed03be47648f59144a31311340f3514581da2dda7b5d1e7228a0dc48f64be7864e042a4bcc00912f2462403189531ed525e68d1800901562f9c0ef80ed1702079c0f4866508a203842658978a4270cac08552118c820752907c6390b3a183c29852058c1219da8c5c5af0b6248128c2c541230d460e1b58bc6a2ff462c8c19185231a45fc906c6b500a6250a901d0f500b216bc37084b312224eec33685eca3fb0f0c1cb51f5894a128c369859e8e272554388c7130d021c428f5c65f03d11c264aa8708a3b319b45f551cd8b324aaa8d1c0632769462626590f4a2e3018c4a951498cca07ba5f3c4cb230d263e2a091fe92d313cc9e149059ec63d9430c48d186d60db48c64219aa72219445b40ab91a2017c0558953043200f401d898f0011234602f80ab12a60864020813d92d20022055c21900760104016805f001223448a780ab21f243d483590f30dc245244be40aba29e002402f8219008200ec0098077031a234401e8541005a47fc84891f3228e03a4041850312fa2d1448288730156043c0888bb717ce0ecc3cc813ca29f017c9da5149a6e63db284cd4631ed923469da88d123fe134c8f9421980be002410c93b5213201fa890c0910a3a1ca287bd1ff21ea472c8eb86e3210a1da44aa870d1eda1ac48f994a7240142660d690f1212715048f4508580a654ba7b6c6b50e193dae26b90f89ed34c6c238497d8a0650c23b9c7df0ee61f724b0c1a5228d234626684c523ed233636784a4895f1b841b8421980be4ed4004821904d212bc4af839d11a2150446690ee895f0864137896084330864257800912be017c9da88d10a8243bc336845b17d6502c5ea48d1873a475c466c45b0cda232e5ea821b17d50866257800900be4ed410c48a1889a1a2632f93228437215423b4219873a09fc02f807f032606a44b486c9094a13e4265895f23ae472c87a914708b60b64029866d12fa4244a539201062630ec46688cb11a21a2434089630ed2228439d824d0436086414a83630382077499580bc92fb020c0e1802f0156086c4508874895f09ec4be84ae9ecf140c01986b526ea50c24bdc849057112be02f93b5001201fc0c981a91ece) (ReplayFast.packedGroup 6 0x59c20c846f05430fbc165416782ae4a2407391c103be116c5ba90f92432031c828905502ce0a8414b836726b2217c13b92dd09aa4c221b3c42d088a110c2248b6f16e62e1416e83672226205a8bfc1e703d247ac223866317aa2f742ec8bdaa1f3039c063809904520a741648167971a4c6c5b6400d82ae4a2407380832382014404c80fd005e059c0e1827524320b2410e829d136a02a4439800c82af055c87c5121907a16bc9f6891086cb13741b250ff8d6e4f6287ec15f219d43d6a66930c82af055c8be827b04f209c498492b524321b8c35b90bb12934f344ab870a8a7b150489d4157807a055c89d853d2382017c0d480ff12924bc402a807f098609ec13482712612491c90c86b727dd34762a092fe9293017c0ab807f09861374271826926120d94923453da1fe252497885af0296173429e92ff02ae44ec0ef819d099e1b8441e894b121e244400189312776347427392dd0d6a124427c93e49a3b2fa468e81e708a203346d749498a7a4bfc0ab913b03be014401e84e104f609a413c82712612491c95a921929da0dac4a486b71162000c0f693cd09aa08d496e833d239a4c3a29ec53d2612055c89d854125e243ce03195128a7b135c3368157227603b40ef819d029614f40d792b504d201f487a9246a1e34e4c92342b789aa4c2426884c725fe4f2c978415784f64c2487992dd09aa448487992dd04e2486413d9309056e433c01886b721fa09e495a815721e200f497f917d217622ac9e88491229713e42b45121a1e64b74261807b02ad43ce138921904f64c2435b90fd04f24ad4134924700ba4484261807d09ba4bc4879805b03da25541b590dd238200849f75121808209c490c827b26120adc86780310d6e09e495a8269248e017403f912122fa47340d4930f23820cf402b82350ed653b2890c279256a09ec984805d04d2491c020807f032609c490c90fd20ae414c19d90bb11524f349f38957075643cc1b584d7099e470497f92f10ad215b49da851f0a2a196c9eb5101a71222a20abc15721ff09ec98450fd8dc643e6134924682af055c15b90cf006643e40c980fb21fa45f447f8589120e4e24a8150fda1f206bc95a826921fa491a87cc05d00fe09ec1349309248e0adc0ab86e3219e0084879895712aa24c486e897d25e2138497f4157856e433c13492470dc6055c97f897d1262255c8794157856e433c134827904e2486401886b7248e4ad402e90ff09c201f4978805b21f2055c9f791c0a1ff1adc371807f21fa45f49ec90baa1fb06a48e0805706d6094a87ac39723050ade01d808d056e4bfc134827904e2491c90c86e321ea4b7426990faa1eb135c35b86e3256a0174386895712aa256c9e690dd27ce42ec978917d09ba473403f930f032606a419e83ab06d64702174c12d0842190498942b7811a017487a930d0dba00ec1748271243243f496e848302be148c34c912f220e128c01582b705d943f626a90fb80721adc386895712624f34248943d09f20a5489742e9811a017426184e109ce4bc496e90f921ba0ba492350f98d6a480a87bc37122f943d617780dca1e709c490c86b70e1d43c601d8f67219d0d9603d92dd22760d9494480530d6a1b8c13c92b504a60dc4387836b22fa255c8e081a912624f3407f827121db486429cc0392a7608d42c2933686cb1b8c1b245338a66180429c50e18b5e1bac1b7950e92f31da486e8863004225e20abc6ef00b6087c23e87692886437443184b30102055c42c50dd8dde016c86bc7692127537c128498f85ee1bf49d549418b5e463242ec02b01b20cac22683948157067c1d6408581560214004826912bd20f602c953086271e2435640ab907a0214055885d21ea424c18990e100b20184261826f04da09a487c90f121de1b84388895512b6510c9f389390966440438089410336116c59c815d07590c4e41e885d21ea021405584c3001209bc136826921f243c4877845b0e2225644ad88cf27760c4c168942d131e440284cc3bb08dd424e03e80aaa0d7100415ac2b5128b1c9c4a24f6d888611c27b5c1d111091c862d787209dab0c941ac428f851e1ab2768c10b005531962d887aa907b472c41e4c4f8b3212a24cec69b0e95263e0d3866d0b5a17b24c1c72b128b023c149483d81560214004883d01de21744a24961a316461a4a2c26d00fa47a40d38b4e907b20f4042485daa86021241ec06104d24e4c8eb4827888e11d240fc6f129911fde2cd81448feb03f486e47f38a0250c2390c19f16951c4e22784008b4f4eec488453d969a47ac59c43818702063229dc05729d914ae1a8859a876753a447f43698df64e62043c3770b6241ea042c0ab0e3a02ac0048085010d0d3e318859c810b021413f80ab00120d3c2618369076643b487a80570dc61c444aa94432a610da603a84c309ba0da487690f300ae1b8c35a942928a607b44ad910127761f1c3e590ff2206161c2954369a39e0144371836923aa1ad4a14945303da256c8f193bb0f8e47842c387cb23ca14ae33585ef02a6179a1a7c08501560d3c0044365a13242121a7c27f09860d941d990ed21de43d410f86e3069e1c444a2895712aa25643b49443133a218c12882d105a60b5c29d853d06c612cc87e847d1da23b54a5a85a72202528c3e38813103e43fc88186b30cd620f43f887f50fe622441f087210646))) (q (ReplayFast.packedGroup 6 0x8d40d4803522f9232e01c953b0b0a16248be81a90289217602f84e900fe09f40d487f5a56a0cec8be453da432017c0ab92890e0e1b8426786b70fea217495a870f04fe255c1118931279a42ec8be81a901fe01fc29c92dd0906139c01592ff0a7a0ccc19e81450b324c3a29ec231053a433c046853c8feb055c944802d008200f401d92dd22fa433c2c4829d0fe921760d686b700be01fc136924700b6133c370805f10ba4fbc96e80ff21ed0d9606992f1001a09dc984836504ea4ad21b2c36504ce491a1b2c03f099e017c02d836522fa06a407f807f27de217435a92dc86cb00fc370839d099e055c944810d06e24b7436b885d29fe116c1b292ff02be433c43f81c301e22d7a42ec05b0dc2017c03e84e725fe1504388913b12aa0b3ea2189790b4a12ca069c00d00be055c94480d3005a010401f803d00764b7490c917d219e162414e82cf053a21743fac4d5102d0b3e261881681a70034069913b090a017c16792470fea130c26e84e309c24b7498492ff0d6a1b8c3868f6712ae433c498808d21f623fc90c917d04424c923fac05f0fea21769e493088feb055c944805f00fe06b495a845b035245f4167924720ae414c38386e304fe0dc496e86d7094e53fc31c836525fe14548d185bb29890d9626b866d01ee232a167c05f0e064ecc111848500be130c26e84e309c24b7498492ff0e22255c49888ff12fa45f4a1090ce81a7003406380d30986137427192dd26121ad41b292470e22255c49893cd11fe45f40d480ff04ce43b2069c05f02ae4a2403f8193035206b48be92b501d6116c028930901a6491c1339219056f0cec85d8167a7e20eba069c05305b21b8c61d405180be4f22006c1572512470400690cf0076034c89d805102ce4bc403182b72612138c137895300fe491c2d2819304fa0b6495a836b049a545c45a42b782ce4bc403182b70db64ecc069816725e20adc371924704da4ad48e0819f2276055c94484e125fe03bc03e8b4e856f059c978806301a60adc2d290f10b4a0d948d142b782ce4bc403191c101a644ec028800d219e00ec0ab9289056e491c16c8251116a41b41b2807f03261fd40c98157251206bc95a836b059d0d962618364856f059c97891c1056e137496e86b509c24bfc261826d04ce50a495a921912ae256c0cf803912624eec2f6855909210ade0b3942b25e1059e8e080d32276014400690cf0b5e059c15b924704de4c2413386e1099e486425986b724290ade2d780510076055c94482d90dde0adc984885d122a3344a5d47f58fea45f242ec5af0966272c26392ff25ba1b240af42b78dde133c4b984b282cf130c8e085af227601440b393090dc212cc481895d0a7a4bfc273942925b9059e89d84eb1a39034e00690cf2382034c90c816709860adc923826d04de4c2435b885d25e201642d786e1242a12ca42ec2230986023402e803b090a137496e90fb0dba4c344c782f710b90ade26180d324320adc97884dd09c64b7498486e321f50ade02b808d00ba16bc37784b3122a33448494167a382003486780d32432017401d8157251201fc0c98167256a09b413e83d1035e491c984917d00ae1b8c35b80fd056e4bc42e684cf0b5e2fa471881ff12950ade15b894721e90ade15b84d725ba4bfc0af869106c1272e2d784cb0965059e02e803b00fe47040699219011a059c47093e70ed2256c5a289cb261209bc923805729be09324e5c39d243201740ab87070d6e09fcaa5898f13964c325a2c05d06c60dac923826f131e4c2498686b713971b74385416782ce0d8c4e5836b261209bc92349cb873a064c90c805d0076055c94487070d6e09fc4c7930d0dba1c2c4ab93cd217645f422d83af067a4c3c8e692dd056e43ea0b3c15713964a22069c08d00ba09d41338277256a491c984819f00ae1b8ca76836b116a1da4836895528524b749f180fb29c500368e081572512003489d80d302ce09d41338277256a491c984805729da0dac45a93e71397116c055416782ce017404c8157251248641648031053a2e3c15b92dd008201fc4e583d72569272e0c980412432055c94489cb239a4c3c22d833d075e4fc411749cb873a48648be80fd06762e24117835f11521b4c9c494ff0b0a046a42cc03f0591205e361943d26fa54ea0b3c15701e24a22069c157251203c403e84c32382055c94480d3248e059c95a827504fa48649848031053a1adc3718533a7b224aa0b3c39d033e0dac1cb8b4081a702640ab85332511003604c91c102ae4a2404180e7001a059c0ee807d01a6491c299c26d04ce4ad490c82c9033e0a7459d40d382ae4a2406986ef0dc64bc4271930882cf003403e800d02ae4a240738083238201440b392f10b9a16bc0ce8b4a82cf026426e84e309c24b7498492ff0a6611ec019850312fa272c5bc8b471202053442c400d82ae4a240738099238200340b388170b9a018c03f803f007a4864164917d053a066459d4817a3821c8440b8b4b286616bc9788063097e0f041cb4817833e177495a8b7d0782053c999472197d22d140a88b7682cf47040b38721168a067c9ab83c125691c868e091a325e2133c390930906cf09f495a4167a382173433180630b9601fc2bb8041007a4b748be858903322d22006c1572512039c0638099238200348be803d035e4ad422d81df22fe2ddc5ba84771066) (q (ReplayFast.packedGroup 6 0xbfe18183ef05fd5566097887eaa2f1084a8b555585020aaa99cc83305710f861f093391c6555462b988aeaa9f095c1cb554d825e1672aa5c6372679543e09693f0a92f18d432e88450cf54fc62149312a75f10a49bc852708f14ca63ae82e29cc711244269520938b18d4a8748858eba4ca440e43e1938a347c9d78d6f07c2221244ec28106162082442d3f11bde105c442949719a522160f98bec87c34fc442a93f108160f440db8477060e0c645f68db103e6032421e828119a6106c0eb8637239254a41dd8e59262602647328e15021a1f9432c832121ee168c1f088850e5e234c44e88c72a6607841708e6306d61e0c1a255498afe042aaa3c3d510a211ca9b5c44526d55516a6e82b92a8718cc2b45417909a107431a94171011550620e8853077554fe222841b2a6f0f5442a8472a9d30f54a745533883a4e12a98c307295954be42a8678aa07196422087a72a0554a631b9525909a5472a90c417078e11caa8fc4410cb2206aa8ec65d0cf1211e224884708e5545e09681d2aa2b1f043ee48c985c623242a755138822491c3c188931316538aa88c0d1221d543e4299384aa0f1de42c15505882e11ca612cc251039540e0ae881d132e07829d7d3af1a3d54061e48472a9fb106c9c854f78c624a22a78c10d03a553b612b82fca9d3106c23954e5863211d2a71c7390c562002a6fc4292709537632e88490cf12476315891ca9a310a40eb54c78f961732a62c7832865530e36a87da8a1f13bc28754bf909e4c5aa5ec86511c942662219098a95b0f5410d543f881e1e0c3fe49c5938a347aa1cc41928024f7a9eec237064e0d624e2d3dd138a38ca730c4ab0b8d272611b8358938b07fc0fa89c516bd262636794fe912322444c449c583fe3984a1f84250c6e27144e48071287152ae9a787fc9cc3080c730425b84b60e42a4bc637267552268f78508a8fb309440c5467826a167aa32c6372871514e32e88450cf150e640a9313008602c408f802aa867103c9b287fca8631b4c25254218c6e4c4aa0dc57b02154f4e32b93d2a82f112432e84730f8e2032a08c449109610641ea8472a8034de432182bb27094ff6096835ca7ef08dc1ad530d88320c5c98653f38aee17229eed3dd27e32fb41008e60a7bb4f745f681f319a54fb631a9288a7d313bc2a753e580ce00aa8f3c69523cd4f7e1ea8476a7bb4c549ecc85527af15a415c53afa75e319a9e9c0d103c14efe03693a8a75f07e45f653ad88860ef423753938cbe4cc2154c1eb0551444e3f287a70642444a9c8c443077a11ca2d9c0d10cae1f943ae854f124224944358887113e26540f085b310394dd69448e22a6e719542779356a6d31d7440d489b8cae0574256889b03c14d969b48344a6af206c491854ea6930fd416353378aee166a99ac3ef058d4cce09d9312a64b1ce467353178f262022987c7911011444e889881ca61b111423a5309888a0c0297fc63726554bc63d38818a5bb215490a52b58642168a944c65b0cf1491e2058625014e486608a81c8a42b18c433c48c991922492901c6ff1b0947be47a8988a3db261c478850ea3cf1a8c3a551cf88860ec498b51cd84ae0bea8e5c86b0a95472631b9380a38318dc17a43bb88860eec239518d8d8621720ecc1a903b145c62719170a3132dcc19e8b44a30f00e45b9937d28d146160329324a3071bbc128517f82020cc24c7c067131d45f603294c7032144ee190843722030b8c4638884a1fb197440650fb80d253322c6c58d231143e643588b8a1ef168c45d82aaa1eb51f412850f18d3a5452829c6d720a514e63618538a1db198c99147778eee0cc286bc55918f1433e02384a2a1271adc42e50578dae0134254505581221ca2395c72b0525414e02694fe9397272c11a50518d9213940af4d1d809647320afc04702bd30ee2878beb91e222e25dbc5a527312dde374948889b701bc26d4b73867a2dca4b9c6f512e52dce360823496970c941ca4b45a7e20eaa4e5d101023525ce26f83609297554403f470d899a1c324a3d3750921243e02e808d21b92176018829d28791fd601b833b046914f686b88a286cf015c1b5953882cf00e4264816704690d962fe85ca859f05bc0854167a79a255c62441578c0e19da069c0390d86232c19d890b10ce08d2006c1572512034c9788365243200340168041007a00ec96e917d219e131c2c4829d102d003600680d325e20d9429e93092432017c0ab928902ce130c26584c700fe4bfc96e81a90d9253fc8be815f219e0b2443f829d01e208be0e18b5682cf003406992f106ca14f4984921900be055c94481670d021abc36186c125ba4c3c274885d239a01fc13794ff22fa064c9238585006a016c167822f114622a43b493892976047489d81c321ba023486742cf852a0a74867815f25fe150407b866d227650e45f541678a7a4c2490c816712961fd496e80ff007245f4465890b10ce08d419d836682cf14f4984921902ae4a2419982cf032606a40d6917d256a00d422d81670469232e2c4953a859f017c03f826f09d613a492392ff25ba016c3778541007244ec11a82cf11451fd602f89471162243c4a592dd0072232c4858867046a1fd4137924700b61bbc43193f309651fd60d481ad0fe9252e0ab928909d21b2442e8bb701ee03c487e92fe928f017c49893cd11964b74274885d00fe) (ReplayFast.packedGroup 6 0x137e75382211eb200c41f483fb058a1a9c11781b30d8a1f4c3a784f909be13a4a2044df898608847ac84e509be3ec47da86c3149a240424847d384463e041108f5907d20fec16286a70d8a06f40dc83f10c0a0fdc538874f0e9a148455388090fa61f143c887931f560e4c7e7814706da3c1c19d8aa0954f3ec41108f5907d218141fb86130f9e1f547e5859b1f560d6c2c3833d154d29c61118f8104423d641f483fb058a1a9c36283f10c0a0fdc3a7874d288253fc3c88fcb10121f543e48fab07260d6c7e7833d06da2a82526c2231f02016c37781bd03761da4a21883d09663cc42d2819106c6218a524c1bd037e53824b8c7af14e21dfa188c5471db908be0208fb1005a06cc36283fb07d208bc391803f007a0b147ac8f070e9e1b0c2c484f9092a242c433827d0fea3eaa117c0411f623a9c1fd83e90c0a184c01f803d058a3c1c2ce858904de3f1c1fd81b907e23e0417e8a7d1dba0b7c69f8ca7013e2e9a0d9c1b3045e0c44245c0411f610c461178ea71f8206cc18882a5007e3d62188c6050c2e122c29b822f1d4e3f0428381b307d20fec16581b9193600f40e18f06845f06cc1f483fb05960c4475e803f1f3a08ba27ec0f50a062e42117c4fd007a3c740dc80e7045d22b60dd83e089fb4dc4779431183660fa41fd82cb0c2e181418889710546010401e85371492324c27e8a4d09d613847fc88ad1fe1324e15185071722274407393711d9529263028041007a185c29b89710546324c28389d1149253347894c9380820a8c2b48a4d9fea293407a8b90915b1af437084cf11592a7e04180e70159292630b86050916131c29b8d6c94434f5411949d1837227424b8c02d0c2e1814020803f007a14dc7578f9d1d3e3a6c4b88eb91442293474d8eaf0c0a184c2ce85891ae1288674d8eaf0c0a184c27593cb1d66167426385891cb125c649588ab27a225c250ec4c30e210c461fd83f106224dc418044fd808200fc7af431187d20fec16581b309fa28747ce8a211d3e1af401681b9037650f445388cf14fa3a6416e8c9319d607cc1884a218c0a185c0d980410a6e0fa41fd82cb09fa28747ce81bf0376288411988a712ca233ca738a4901b23b8a524c2dd01ce0c42510c041037e06ec7af85071a7a0b7406c8ed2943b3e747bb86bd1d8208cc45593d100823b0401686170372181429b90010a0e326c24a803d00ee3c840888c2c93a3070c64d44fd807e06ce1f483fb059606f41f881bf036613f4110822927c627440159597143a0a8cac88ec11d460bf416d8a9e943b181430b853707f606e41f88ebd2092099c17e8f9905b62a540538a2089fb06cc1f483fb059606f41f881bf149228747ce84fd05fa088caca44fd9f3a06fc0dd958f09fa412416e80d91de513f6ac781bf0376038c0de81bf1db2088c015848309f93e767ce958d1d79287652481b307d20fec1658617037a0fc430281bf0a6e120c015822305fa29f476c958f1f3a287475e4f9d853a0a8c7b94ed99db20b7416c8f9c9db3185c30686050c263b6474ac2db1de929f60df81bb01c529260d983e907f60b2c30b81bd07e218140df81bb1f823a9c7e38f5914fa0a9429b84830056088c17e8f812b1e0b7c0718edc83670fa41fd82cb0c2e06f430281bf037606cc7e08ea713a23d641528a7d0a6e120c01582230d4229247c0808904663ed445186ef00b61da412882d101c6034476e4a7d9eb20a940de81bf1d2a14142838fb91f62120c015869909ce12924e8cea71f820fa41fd82cb0c2e06f40dc8605037e08849f1802b0a6e3ec42838a7d1462027c4e855999f120b647714a1d9d463a6474f82d9053e563a0d9c1b307d20fec1658a1d037a06fcacb829f05463a7c110802b26e21a9434f943587f60fc4a1a559787d20fec16581bd037e2a1cacaca8b00553a560de81bf14f629f40154a4d949a14142808eae949b3adc2838ff489fb06ec53e8a4d01a23b8c2838e98836706f40df8ebd036600ac1108f73053a13f2538c7cf101913f61f483fb05962a1a0d9c3e907f60b2c50e8f991d7a1d5c0df81bb090612147fe901300661bbc02d81b31ee60a74361943d09fa228a0d9c1b304ee40f227ec769297656520d9cf99090a404c02d86ef09063ff40198e9507f606cc0dc83f109921ad4acb93d1120654ec248897d0966189427e85730c9e221c490854f018e0b6417d8a21014e29c2acbc05b0dde06fc0dd88b7210a565612894b91de5287630b81bd0c0a06fc111802b090614dcaca8ebd143a099c7b94a1d83720a7453e8a1d014226daacad591053e2a2aac9c94912555646ac882a3151556461338e9eab1f06f40df8a7114da00aaac6c29f1d3d558e10b9562ab17122424285c8ab131b3c366859aab0f089411182faab0b18f404a808d0c320fac17a5583a6f2010c9f85581841e085459b557f82fe060c015557d86ae5572abdc61f0a1d55ce14080cd2ae506162268663030a5052abcc44d02e6079aabbc66302ea07a2499c86b126555d63318175282955ce1859571887e1d74996556f889a06040f3556d8172076aab5c60f0c12172aab4c64b0c9a346aab3d5632acb2d740fb8b74aac708341008c86aac318f442787912abf10a440451ed8c5647b4a7154df8c86537a9f8c64327e1555620383092aa9557636a8244aa1f190ca87555b88a60c0e3db86611019))))) (q (q (q (ReplayFast.packedGroup 6 0xfec24582c50472292411d822105e213f43a086ad090a09dc04d897d15f9122e0d98089098a026c0de83f1037e122c11086d1007e09dc122802b090a27c498c89ff12fb03c44be49ff959e0c3c53c49f187e24c644d9c1b9037626ac4d881f51385122e27e809b0372122c07889f113660a744ff803d00ee3bfc0e181a3166d27fe0dd83e1013629249d984c7140926ce0de81b9037e06ec4d98b6d16ae26dc01581f100ee2cea4f8c09b01e213e40d98089098a3d7c52e937100620fec1f88ee3153e21dc45590931ff209bc17d8f8905b22e1a245c09b03760f842458a7d1d3203ac4f8448b8366022426283fb07e2295c18082fd091627fa52bc1b3011213141fd83f126e2533417d89ff84de25f24f8c09b07d20fc453e8e9913e20b64751826d08de26824f8c1bd037206fc0dd89bb16b22dbc4dc81f1005601dc59e49d1aace2f724beceaf1d72132475944fd8ad2022226fc4fd09aa137a27ecff1099e3fe226fc4c7201d1316367804109ce137a07ac5af162902260448223154e03d475b81b309fa1c8c30b86050a62026c1fd81bd07d206fc1368267058a2a4c262802b0d2e1d3a262c0091fba0fa40dc83f7007a3c5c1ac89d1067632540508b8881eb185c302808904462a9c298809b07f606f41f481b907ee06fc4f880f504de09b413382c5098a1214015803d00f601dc1ac8a7112fa134c52e8f0f16ae2cec0878b8892fb3fe45848f6e898b25f47fc8f6f201e140c019829d0d8650f4262937d092125f630b860d0c0a184c4ff8a5712fa3d9c48586e110ce424c4824a579fe23d7c37090ff212527fe26684d31fe127c60448223154e3abc0dd826f04da099c75c8eab1d3e134c54a80390d6a134c0de81b9037e00ac2428eb30dc21c344ab8931279a54ec11a90bb0b0a0ccc0a38e9a89fb02241118aa7013606f40dc8a5704da099c4f884fd1d3e3ae47608eaf1d5600e435b84d32a56255c49893cd2a7608d485d858506663a6c01e814689fb026c0448223154e295c13389f113fe13f45828a0489fb185c04d80890c0a088c553853114ae0fa41fd8267058a27c427e89ff844606f40df84850e0600ac03d93b293e33adc7fa902b204600248c686dd0d6a252227ec9ff09fa27c47f84b05853a14fc7bb4a939d6e0a740044a5d94ba3aba52bc26f011128c60fb8ae481134dc40444a0b89ba43ea502c6170c1a18143098eb3053a2412044c3e907f6295c1628a0b013606cc1f882fb1462022476c881f09ca0a742ab909311564f44502897d2b31281607a89b3154d155e77782d91f2913967aa82d91da5022604d8a3107e20fec17d84e507d2295c16281b90aae1a845368a1f053a029c7b18a93011251022abca0b013628c407a83f107f60bec2728617037a18140df8aa70a6228142ab802a954f06f40df8483008200aa518c3f107f60bec2728a0b01363acc7518e9901de0b6424281bd037e155c4dc802a8aaf185c30280410a622e942ab807b17451396505937114620fec9b8861709ca0fa452b82c51416026c3028b050a6229345538b09853a13f2582c3f107f60bec07a81bd037e0104524802b0d4e26e43b38ed8954f15047694a9580f60f82538cbe516be029c5c744e587d20fec52b82c50366185c30284830d2e1a942724a5d853a3d7a52bca0b013606cc30b83fb037a0fc430281bf04424f8c01f8531149200ac502937105f628c452b94c91db1295e54a8503149b15047714a318a823a62502c48507d206e41f881bb1d663fc42818a3114ba070c0f881f51e26281456a81af08dd282e75b809b01e24dc47c88eb701360fec0de83e907e206fc17d8eeb05b226ec4dc802b007e0b140048a07853a2e1a4ffceb30a7e3b024f8c53f200127be3c4880893d70b143a849a1975a2f7c486c309172d02b6a1780ac90070edc1ae47d38ed60942295c0492af9122e1fd83f1037e06ec0718385a7620d82117c04b117d08660de81b9009205020a6c72328e1026e117809b029a053e110822304fd053604d814f1f560fa41f8846f0299053e1178fbd036622b426a848b154d05360d381bd037e01f40a6807b005505360dc81bb13d627bc0fa89fc81370f5c1178fbd036606f40dd809b0312061c1b18385070e3e047e7814d14e21f4c401866a829b184c30685c7090a3f3c37185a5037a06fc0dd8aa7005608847ac86b703da54d40298cd11dba52e4127409b837a06fc7988a4d029a120c04d802b04463e020a6c1bd0c0a184c0df8fb1029a3c1c2ce85890332282c503802a829b06f40dc86050c260504295813e81373cc402b822f1f7a1b8c0d98a4d154e3a9c1fd81bd07d206e40df848327c600ac1628f5900621adc04d814d09ba24347da414d93e2279c04f89a28137015c10f81b9037627fc4d08a2b14ee295c04d814d029e0862553c4c309aa135c7d88fb90d9e137a526c22f1f7a09b47c08a4d14e313542454a4d8dc61f4c387880392ae24c4020803d1f6223fc783469b8d361d3a3e9c6b50d6e3ec40268f588cd71b7c38742f1837a06fc35482f089bf1484252422f9d4e06cc30b81bd0c0a06fc11784df0056120c7d887d31f7214c428184831f621a9436286050c2619ac3a588031f96166c2c38b048cd73ee430686051fa619d43358b088fa706fc0de822f09be00ac2418fb1090a3ed426381bb09d60f82272c5310e9d) (q (ReplayFast.packedGroup 6 0x18341f886130432022404d806300c2017402f82fb0b920c4430b85571f7a3ed479886eb0b5e2fa22abc2190112026c1f8806107f6017417d86170622018c306861300be172407481bb0aae1bac4b880710e4125c679682d91d991bae26f84c509ae287a30bc0630c1a184c02f85c917462ea403885dd16790c4610c808900c61834309805f0b9203a44b8831104ee185a188c0630621185e044806300ba0fc403083fb05f6026c76c8a5d17462ea42568a0484332a4c074860d0c261f4c52694a704322924031806100ba017c2e4808507d2137c378861687d306fc0dc80bd052a1b9427c83f7147508660748a93294e29343e9821907d201fc248848513e20f5c13f44918dca03a40df81b9017a1d0414a84f9149a137c4e689a71ede3fe41fbc6c309210fa654986e501d206fc0dc80bd0e821f4c031806100ba268a10cca9301d21f4c1378d85043225c402e8616843303a454987d3149a529c0df81b91b0a09f413781bd07d218341f8860507ee184c0dd807f0326086401586eb0f9e1f242cd835b0b8e0e4c0a389ad832206c2375c3e907e211c427ec9ad136508661f4860d07e2181427e867508e2086227ec0e90372529c52681bd07d218341f8860507ee184c0dd87cf0f92166c1ad85c70726051c0c884fd291a0b443758ac5152a3cf479c8f2d1e9e3cd426394ea952b2a541b583771fd12a567c68f891f0a3e8c78184cb21c113f637280e9037e06e405e87411345086627e82189527003c01d8088949b06e40df82c1017928ee5268ff0934f06e40df80bf09f202f414a81bd1492269c0158a3b0d6a12444f1937114e128ee4f1937114f1269e9b889a6892300e424849cd9eb23ec401c8a3a934f088c4d1d435134e268c4e6900a943f287c7dc4a7d8dde016c3b490f48dd73e4400490331fba3d04805902f0dd6503252ec09b07f60fa45c382770589185e52e86170c1a1814309902b202e150477a4a5d87f60fc417e8a5c94f33fd40778ee294e300240778ed294c700e4361943c86233ed47e3805d062129760dd80df134e268c2a3900a949b29347fa4a57803e51ea4b8c01d003e1b1439186f10d5a1d8c30683f107ee184c4b84a3b81d206e40df80bf017a13e414a82c11eb21b0c248c49126fa50f251cc20f04063042518c1f718291fd636187f4945728ac59f811116b528ae08a8113166d287e7c882d91dd5276e1bb85b11c45274615d8527018527362a3902a9397272c0fa82031475272e5188a28935b06e40dd88ad14aa082c50d48ad83e607fc51444fd837206ecab184fc8fa7149c3724219837206ec4ed8a3903e6298a07ac6f90ecd03a63e980e9204e138480984eb207a22b47fe80f51ee61b0c26195270fa603a481384e1202613ac81e88ad1ffa03d47b986c30072130c0de81b92a76232c2c28f1d007a051c199816681eb00fc3e980e9204e03d4275903c81eb08844568ffd0fa603a481381bd0c1a181430981bf09c2404c4d6904d0b36161c4e5821900e606a40158f472b1603d24e5c0e9204e1f4c4568ffd09c2404c37089ca935b1f4c074902709c2404c37088ad1ffa26b44e5c3711e3926b60de81b906ae01f409f48ad8fa603a427390268fa71f4c456805d1de525f63608341139522b63e988ad00be3d1a456c8ad1ffa03a4813897d0fa6077c03881bb033a2ce24bec9ad01ca3af2456c1bb07c21f4c03184c720251f4e4be903d0fa63ff426a88ac8fa71f4c75e897d207a0fec0de83e9037206fc24193e3059a01040159371139a533480984cf268a28ac04f8a76939b3bcc1118f9907f606e41f89049060a0b7c4dc8a1f013e29b23e9c03b12fa40f40749027139a404ca6690490dba12144d68ffd0d6a06f40dc81bf149202f44f8802b06c20a547cc82211de63dcc02982df00721f4a4e6c97d207a06ec1f080e9204e13247fe89ad8076148c372497d87f60fa40dc81bf04ee09ec04482c7007602f2074c9cd1de626b44e880e91d7a011c26e806312f927c60de81bf044601bc01549d18aaa181430b852f01d23af401d86e4939b27c44e647d38fa650f24e6c9d11f8206ec4e689ff85de037a4e6c9cd202527c60748ebd0aaa27447e089f1037e06ec034831501b127464e880e91d7a15541fd83e9060e0b1c4f8c617037218140df80c3017a011c29749d181d23af42aa8617037a18140df804513a24f8c29786e493a3018c809805d0a823bca4e6c53f209103a60748ef3037e06ec98f49b18dd2150e2698f6681d3155430b8605013214d40de81bf01d2150c2a090492026121437d806313624ecc7fe850300f6273401549b180c6010455384dd0d3212924d6c541202525f652493b289fb06e40dd897d09f926ae31784150ffd269e4d185430a82405a4d1c6170c1a18143098eeb1dea14fc773497d92fa2d541018b6492fb083c0fa8b7e89fb06ec0dc89d089170b6c6cc42f185b651845bb423983be2dba0d9c5c903be16bc5be409b8112026c75380e500ba3b7204dc0f101d6017474c40898136022403e83e903720fc40dd81b308de51320d9c09b011201f40dc81bb07a6513204dc08900fa01ec0de81b9037e06ec04d802b135a26a40f889a28137022403e81b90376269c4d581f1136102260d983fb07d20fc427e848b058a08ec11c8741044209d452482f10d5a022423789b2811306cc04484c507d2) (ReplayFast.packedGroup 6 0x14348f7891ca86b1ce4737542f851a02cc4b447fb85361fea365c6cb0d8e0d7aa06c5270ea13af675e8e4ca80315dc9fec49727394fdea04885724b54f96366874ca7c7089411182fca7c31e9c40e53b1864a1e5c3c682608f5b1fb43d6537d830205f40155371808601141af53698c724f829abc4551e814d2e00780dc8e57024c3954fb18c8606e4a6f8fb10e4612f29a4c79310862a527afc64108423d7a779c57f0c311d56753842103721904174891b0eaa3bcc65353458442089c1ad48c9887e03343ae86550ab613bc46441eb88260aac0f5880084b7113412d4eaf864a3aba978d2f11175221632a8884a6832ea41f6952085270a4c200533b85023a624a2c94508014cce01e8140a5e3230c978424b84960924a5e532980ca061a993c281054d4c664259520a5e310fc0669328a4af111c99151cd90662fa274cc413162a07ac74c5183886e10fc7145149861635fa8a2c44726b144c630886030b3943fe1438315058d43d632a93569f631f9c4e684bd0cca1be47d850e1888e11ca826c6fd0ec9412630480b127851dfe2be87b10f1a1dfa81ed41500ca4c8a819c41f026e02dc0e9502f92fe2634524502b8c0e5052813d49303cd408e02f8186a02f00ec03f501380ba524a807d4c90b010b9621f875d0caa0b94993881ca017017c0c65001889211ca7fec01303193ce63328f389ff30c6c98c4ff5863611da7f4c4c30e1d3f7613f8fd380c2521212dc18104b53a8e2298ea29f9f1ee44e647a58b0e4a6a172c75d05c91c263d087a5129a1c22172c0cd05c924fe3328455127d3f2e20487fc9f8f0fb47a04fc182ea06c27dec799026a0d7a751c7610ebe3a8a7dcc72f05553ec69a381489f570fbc1664fa38bfe17227cec65526d13e66023859c823b11543328f4e823305e425b85cc8007047400181189f2b107c2289517267602c405b85fd0c06244c7b7802a9f23141c9484f8d8fda0a2c2004243883e090c3cb835a82c305c40b04f8984861e5c1af4f859eee12b42fc85b69f0305aca0d4f778abe12b42a54f738aee30a27b7c1bd064e4d02783c0d71e0d0906120813106bd3d9e48e8f63a3de3aca7afc1372ad93d5611483589e9f3d04a8b4f47a91a003ca484f41a646023477147f1a4a6496c3f892569e7b19949984f3988023cd69918f3181263b8a796c125026e00aa760c6391d813ace31587391d653c8601280da9e3b55fca0a4f1789e63b8a49fc93f00ce4512789c30d1b853c3e34894fa9e0f0354015432fa82a0cbc0c6477f86521dfa781c7b722613a8e20f934126aa0ca435648f58c72125c751859a91830c2c14084130c561ce40518e99118223d42874eff826a3a6a584c64108422c2448d931312261d54779c12500550a4e27884f305253bbe9898eef05e90a3e9aa828f08013bbe02180c09dd70bd4989804329213b9e035893e99f703340658cfa9dc75054991806501b93b7602384a89db300840c64ed392ae4f341184ecd8ed608d2045c08b09d93b2e73780bb19c93b0624b852e9d7b0c3c6bf4eb9939a03d425e48318cca11544184eb78ec21ab252ec63d14b93ace051850f8ab6143a74cc7391d313abe22684009d570744aaa4ea788422c22751c60f0a5d3a7e09a85a09d37125c2d042618d5a1ecc13083928f671ecc3de86ac9d33028c1554d3d821a0c7c1ae4ca788424c4a44dc4391135326e0dc958482cf1b0c0b3470d8dc21c321d9c4d50765094e26a82528eab00443aa413b8f3204ea1fdc1f907f50fc636083f0921b0c344864c93883a551a627c5772a9930462ac957a97d31954ab94be5842e56025d4c42127f92e8e21394009197107c9fb48178072205a01bc03711950e0608283809723014ca5d4a4d8cb22932524c43b14912df602d918296df189ca1f4847883a211a2c6c0370b19076602f81d8962b104ca714b098c7a4cca582c63528a524e602c8938959f111c344491b8372246a489c1bb12250d3620d81d685831b441604101869a0402306c6d30c19271620e89c4952b190caaf44bf89d24d2a037c06f097d217e026885e905b1124416955710192a4e223957494f3197c33c4a7185ea560c0604a5da6260bd404693a2900704e40ed413b864a04ec4014a4d8882206224cc2570931292632892f094771974227880c943f1e642cf4a05884a51924f8c44b239927363328455101926e627786250bf526ce2fe8607134f1e64a3349a382e611341c84989883a111caa34971a6460f82475c3f507ca08dc16347d385fa0c0404693e48e93107c1e6823726924fda390c04b0b2e2622375c74908f11b963da94d28c2f11548a445298eba36ba160c0450582091228dc51b0a521862131c26328290f6e1ed83d91171040608087768a7324c49e685388c1b012c627455789d223aa272c05f01fe06a40c644918df61d8a1fdc1f103fa2d921f8c34104690fa600793b28623554c12842198ec61edc1cc40e986d607b204dca9301d206f40df821901121f4c372852d0136088c015848504de124204dc219011206eca45821901122a4c0748a4d0136130c372852d139a06fc0dc80bd052a13e43e983fb037a0fc417d831107d213944dc89bb00550fa604d84c301d22a4c10c80890fa6293437284f90a5a06fc0dc80bd052a273418881bd07d212144ef802a862329e41fb8a70843301d404dc0e907f6))) (q (ReplayFast.packedGroup 6 0x451c20f8237201d0e0e1c18ecaa6830cec8bb467d88aa06ec3f493551f1a01dc90c43838706096c22484190cf94cfe008934aa65f06b4a0a52fb8042006c06c46858e8a1e3c342438387063b2a90ccf0701e920261eb88090fbd44ee3a1831c8e573f3c12d43838e56096c2248383192619fa39ec73d2af90e0e12d84490e5610743f481bb139a12f43328847228e50541c1888f08020f74287c1050ef50e0e1c1850e8e571cac765d33f1c991dee3bd83308e571cac12d84492a4238047658e8c9ed71d0c9ef4ecb9afe1cac1e8847706320c1c20787e304b63394a258dc3036a12f4332914705021d5c99880c722763892395cce5040a31e21c1c7e907060e1c20082f30c2d143e3f48383070e1004395861684b73a3c12d9219041607fc97d934129be1cbc7b586eb26f202c404c93f1023e10a40eb9583164a2ca46978ecb1cf60584312850f122e247c9788dc32ba64cba978c655019a571a7b5c25b26824beca6f872f152a48640ff8f6b1d7a4de404c93f1023e560c21481b90fce2c945948d2f1afe4bc46e1918308a2574c08081e708020a340b052f185024bc4aaa5341a4324cfe1058ce4a5f7517c90c50f7881a43da90ccf6b1c99460e9f8811f2ba655e287bc629243140de1e88ff49ed7096c20e87e51ed60eec712843b07aa40da856c63b0b3540de20e83bb1c4a11dc2398307088e1114a258d2f1b86537c5d193792a1e06dc3978d7f01323804140840b064243da7b5c51318f20814add8ce4904307fc697425b9042096c726821107ae31e2789c6cd0f353326320812b2bad32360b6956c91fb23f410581ff191923f666481f31a2d224647e8a489043096ca048e4d164a2ca4105821103fe10d46728c791a5e22447128821262a3c4c7ca92fb0ad6557c9574f13a74a39ec2128e8d1c9a50247898dc31e3a38040969517267a02c42fe89c907da3b8a78ec409073e2dbc67dd33f288d20867128e8d1c9a1024a048ebd1afe208422895752b0a3d9c4cc8e6f10de0ba4aaf8462904335fc75e8e8d1c9a502418e8dc327ee0a04aaf882105d239ba448c25b1c9a07fc697821118f2082c6728e8d28121f940c293311d0e17f4322933d1c0233ec98a93a51cde4bec2b58e7b0c5613bc81b8b6f0ae6224267dd5791d1a2ca459294091afe2fa47b38dc31cde56c41f2832b12363c1a462c15d2aa50f761e29504854f198c78e425b84b6106418d847708ea0f44a4c425b9d1a1f946bf825b08360a9c1e8834d26d60eec8708e7b1b8633ec7b58e25230634bc31382810cb20f74700951726820ba404c8781286a07aa1eec1b70502104c3c183211d32168cae48e6f11a6225c462864103c20b84989836b2b850a9e746825b083656dc289425b88261f94a258ce5088e06d4102809f0c5e31e41e88a932a4211cc23b8e871c020f9418383191b8610fc140825b036a0f7415381c884b70a0421f86510826096c712875d2225096e1e8844702e6096c81380e12b2a42b26fbd3151bed200e31e8425016e200a0b2c43b02c9577620c9390abb7198c9fd55d9883a4c3a1a2c4050689575e05c81d4abab0cac24c55d3ab063c1aa91c21f2a46093aae8c2bb0639557eaaf8e00ab9f10243ff5365a6ca5712ae6c7b10afa171aa27c6ff289d3c5e3048f16ab970a0418588c8ab930a042058860904f106c41355c78eba5662ae2c40f100112661e08498ab8704341a255c187420d12adfc01100420512aded3f12b060512addd4df152a10a43f381b9088e43849bc93f108ea0ee4080894586320c6c4a255b984de1f729fcd36327f156de22395b587a611caad9ce8d286b50d46bf46eb884e1baa4f7c42713dd56c612b83bf134556ae31c85372b5614d2ab3d567080156be010801b01b956b63db93faab57125c2b655a987420df295ac437256904fe021813eab4f1df42bf8330ab4b0cb41c9434386420d0a888c43b02ca1e9c0a99110984b10ec612837e82c71f740b187deab4716742cf87950949568622886a10d4e1d8c9f1559f8d421a9c3b1559d8042004c05f450f8a1e39ba9f0c021017d05a63c18627022650ca0b2c65127c1001e0b4800702c94d869b08b6eab373c4c726538f888e4e3a987c63b261d5666277855b0a9d565e74795958eba370aac8c03b017d4d6e223935a90470c6c22384191045563e0a99552ab1b0cac1ca558b8f4e2462ac2ce8f14923a1aac0c3c1072555f623c86e4aaaf130c2b644798c7e11e2a72c3e728cd2026aab827e8fb31e443ec4743897a0bbc8a345c1888a539223cc7430f1e1702189c63f08f2202439e87430625452622183b908e13dae8a48dc2866f1e442e042a786760cdc7b582a687bb102c1ee5183a306365c21d8dc6aaf7113c3dc957390962032ab6c32b0931559e2bd85790661557e1cf8e24911f0bcc39543dd9112223c2d181d107b94c7612b8319088e4c72aabc03f2ab90f761ee8335054d554e21d87a722222922aa3c31908ed54d63ca878b1d6d549e3ca87dea9f718bc08a94c4a9cf00f409f54e382d60cc2a70c6f30f81534e02e80dca97b111418b8470a9771e5435654b989c21722a46c4890906166a98bc423262d0e9e9f383a6a90b011402183589d6f1d7c75b4ffda8ca3ff4060547b801e0502a33c30105fa019ca4554658032003c0605461804a005c05e54538bfa51068979322a87f) (q (ReplayFast.packedGroup 6 0x440e38d84c3008253fc2c284bf0a3e13e482884c504ee09ec16487850f8a1f24433921d2436479437782a3116602ac881918f00ba01fc50d81a9229a075419f81c3192948ae22d83ae91672e4454f8873116547c6a128862815716bc49b836b116a41b49f393bb000e02ac10185e8a24308cc14e8965914e22a44b2896d0f0e1a3439d50b1a1624b9c26892c6a22f49d42639266a16312ac26595f49f63155c93a48678aae481a3c2c8670f0a1f343e4871b0082130ca7f84a50aae09dc13d826f254647c492d922b0996016c37792af098a414428a92b7216208cc451876904a22e4416891172b564fbc06f490b80ba01fa433c7c90f9a1e142ab92a30e361f1495d84e910ce0104137922b00b61bbc48591a7107a448448a819319a201fc13d805d04a2496c16c911692171c6c3c287c90f9a010427494ff0f8a4aec02f807f04ee06a48f88a1b22c20d046f74907a64212e2433c5850b1653fc0259160902f10dc7d847858f921f343c2827b24b51e9637794788f0b1f243e695fb255e579c3e292bb25361afc3d2871b0de657f495b827723e200e4a348901120e242c3b4896d10ce1c74137881724560a543c292b90a7e2ddc9518057098257ba3c2c7690e464db453e87ef25461e1487d868b1722445aafec7c90f9a57f43e487c50f9a1e9494d95e7102e0a7cafec27723e157eeaf387c90f8a1f343d2929b04ee47c440b8295053e0a7495b90b10a4e1d4454a80c2abcf1f343e4929b0de6130caf355f9a546131c94d55f7a53a131c94855f5a5a6131c97355f3a5364b7c8fd91ad2be648caaf7d1c3234e57bc8c755f3833e0dac19e83aaabe31e1c3458366abdf00e45b95477a8ee08d28afc34122bd57b603193caabd718cca6e55e98c664a223d2c7a52575579e2638d852545579691c84c72465578e6bc87391ccd5786100820d191d577e239939108921f02aecc65b27e5575e3038674aba718e42cd55c780124c1419e92aea8f7006ca3d55c3882e555423953378c624cdaadbd207098e47ea153c447054d56c631893208e4b56243a587ed0e49563e190958eab370c6c20c9098939b11443329147282a05ac783473d90a254ca19bc843066e1cf44e65595873e118aaa6c8512bb120ae229882aa63b11040f0510187724c72646c63d2a991a162138684887310e488043bf877e3232870c41b21c13e060918f809f3b10fc7ce413b884204ea9f7c63114f10fc601a83f0a7c7016c9f7497980ca25e23e9d3e30fa5444e21d91128b6711042d955858876363aabec7bf0b8d367621a8431085e3672a84cd1d06b13ef620987fc9cf305eca8449cb8cce272a72dce791cba174c72d4e798bb2177c73c4a1b879e3ef2167c121059d272e4e58a55041e286aab6c6d30951559648e8b8caac7115c200555f8e061ab276ec047094914b62968edc85230a44396555587da0f8c1ad5505814644eaa5dc02100260302081c1030281517e110945ea95f190c2d5547f882e51faa4cc093080151f62cc853087f7199c1fd546d8af60642757c1bb1d5d3cb67969312a8bf08941635371a6e25242a1acb4327ef17845ec42cf8afe0b3a720c29f053a431a59cc64326f20234538437fa8fa0dfa59bcb3718b2176c7204b378bc2174c62d467f97362ec41848be287f719fc1fd86670cfe2ce41048b5487f70fec0fb8b3684c71c04a168262990b0284642534b894a00543564f918e720a040f542cf864e0b3a643c6210c3e2fda5afcb5f17aa08346604b5f842e083c5af4a399f224a9a518ca39146228e460e8209190d28e610a8a38946307f45184edd8d9e3b72994c5071ad93b460d781ad1da13226051809f19111c4e3f483250e2548660d49414a1cf199c5f290e716ba08245a151edaac65594107820316a91876310861f0c3a39a227bc66709ee47b40fe821516e947b659c820316853b6600c8ed8a2771ce420991eca203194c0ae81e08f171e2ca5d43378c760cda800c3e3101919f60dd867d03dd223e44788269f9f4d7c3ff472b8642572212dc25b0e550bce0bb825f072d096e12d82f307aa144a395c2f30e553cd6362936c989f11241ee43838c7a313a12dc25b07063af620d900091d701940c4485f8da20912404c06b27551fc642f82450da214ba395c8211c9919f62878400878b4bec99442f384b611543329415228e0e0c33e83c5104e12f44e681b90fd21cacacd8ebd0ebe0bcc212931526aa10042878105206623ac90c86970e951cae12d87e907061994594914708aa50540dc8fcf0e56545c2108077011a4d540b0472b9f9e0f5c1c183c504b619f43958665097a451c4c78455282a27340dc850f1e6a1094404871b0f8a4db43f8955f07060f144138e4c8fe3096c1c1867d078a1fc47464f35a28e115433284bd0fd210041798f349f9f0e0c1e2882728d93ec614091008cfb11540dc87e908524d547d843c5878a096c22a866507061fa47e7913b282a10949fb8b290cf9403e05b812b03a519f63a184550cca50548a384bd139a19f4807850e9f9f096c22a866507061fa49a5903d282a4fdc22a8fcf060606329fbc4250372041407f94af03a54d2e1e2913b04b5143e1c5850e878b096c1c1841b21c20f14447c9cd0836438422a8665282a0e1c81e9147097a06e43f4850f0802223ca5781d306064faa807c9cd097a1be43328455207a) (ReplayFast.packedGroup 6 0x3f0c35c8fcc8d7f3ebc29d8f3307d60fcc30187e916fa218c3d282d106c61694a5184e51f923c243ae853f11fe3eec7d984e708de4c4c5f78e350416335222ec27104ee255422e87111f7d11764aa890104ea099c13b87111fc23e5c43b901129d609dc133827104ea25543888f97120221dc80886ef00b600fc110904512ca094445b89030f4a169435f86f911663fec4b5845c8d7f0ff41f982fd2082151c778805d01ba0234247cebb1fc20fac1f9846f01e2116c5d0445d920223843f687eb07e61fa41fc87c10d5a0d8c1c8845d0f86410c2c68f1b0352123a22ecfe1208e1174a8c448f80520ff41f9860307f21e0435f858d0b0e51a4a468f1b091e00cc54c814509f23aec17d88cb26e125ae13b826704ea25543888ffb1f2e240443b90110dde016c4b28251116e240c3d285a5208a00fc3f583f30c061fa41fc86110d221b5411f87c120860e442c68f1b0fef06a407f87f692cb09dc82282671f2e1fb43f482d105b64104471c6f90ed922ce3f687eb0442120c36b86ac8d731ae42c38501091d21de13b82671f2e09d413887ed07fa18541ff860b07e6180c3088221090a219c7fd8877208a513c35786d10daa08ec2cd903f2086161ca34848f006613e42808ebb204a44bc27082fb1de20b646d6487784ee099c138827510ce3fec23d84851f2e3f843f687eb07e61fa41fc82210f3a1bb41b6839310ee1ab435786d10daa40fc821876f11664104471890785a21db2471cf9706da1bb4031824f116a239c5db87aa91670b6c38f952290ef3e5c1b683fd07e61bec17e904105b6364425a807d1b2a30dc2d881a51e8a139478d4867890a3e5c7f087ed07fa18543f583ff0c160fcc30183f904421b5c26e944f0d5a41141c986fb06da0bf482082db1b211f3637086e31f1d1e1e80a84c520191dae7f184c51fbd1bce3b490851f3e151c7c7468b8ed6298a29ec53d14c50c4602d83108d0f014c16c83108b871b4cad845bf98161ce45fa45578836074a28fc5870d7e1e1a28ec34b22fd0c4637183108a371fa475144dba82a0f821f4c4230c6a52fa10cc455263102ae2249572809b197c2239414805b1e143e287c9098600b4026827704f609bc919924b23a2489caf28039067a2dcc26088a923264f9c0cf922a809b1f243e287cd0f0a00b4055827b009a4b4c9338219223e0b640d392df04ee47ec19e83e92bda4b1a1f4cb7d243a22d210cd2df098625cc963827700ba56dc19e821907d201fc26d91f106d646b226dd26725be11dc0d4845b0b420d7c8b3858b1bb90fa696f803d00ee16841af936f22cd08660c981a500fe00f48b340ab8f921f143c2802d0986131c05584c121624bd413b86bf0b0e56dc01c8b7311564f448a584948157086413b80aa84331f243e28785005a1f3402684c725ea57b498240ab8f921e1401684c70b0e02acadb91b3067a147a055c4c30de63612026c4c30aaa42c413b826f22e213042d2804d09a24b7c8fd95f3235a23841b58057033e53bca659188809b1344919402d8f9200b402680ab0996155c1379238815709bc920404d809a00b424184c30f0a1c6c3e687c50de61f242ab804104ee09ec25f94ff0b0a02ac10c93050012571c973928107d2164c28f91b909b61ec42e185970a361474278930105921ab414f8a868a3f067c04444db89ca0d8c0d391f087d34c148bb81a524b60fc210cc02d0f92155c25f871b09860104a7f86390b0a09ec13b804d0f0a1f1426592f51f62481c19e86c109b6228c454876912da1e1c345836723660fa42e1821926410fa626584c3240e4bd419e86c109b622a49f383e922de069491543e98986481c19e86c109b60104a7f858507d2086226dc23110ba0a7c86194a725e50fa645188a90ed225b43c3868b06ce2e448d9912903ca076210cc4c3008253fc2c99207015618e42cb86750a36147497982c9053e15746bf40aba072132c80f408986d60eac47080890ed21a1a044c8e311c225ac3b495f0809b00b424184c30f0a1c6c3e687c50de61f241f587eb0fda418c81d86ad09960884111934520423dfc7d3917109820cf43df8f5306d62a82016c48309861c6c37987c920a202ac4b9802d009a0fcc1f587eb07fa1fb477d82190d5a4d2c82f8221044614841668f7f1f4e0c1482c82a505be29b2026c0ab20a2013413d80630111013626180ab0a3e02ac26186f307d100b605590510f9200b426d909a805b41443e48785098602ac260908d033e3b1c3e290d31d920dac28f802d009a462484a451f8b7e1c6c3e286f329fe129428f85150b2e241a2dfc5bf073102ae82884c30f0a1c6c3e287c9008209dc13d84c5097e53fc27c85850156434c84a90a521a20cf4360829f12ca08c2055c71b09860104a7f8585097e13e4262827704f61f243e2878504de02ac925922723a2492419e86c1224102ae3c281a701551a06018829d153e22cc43b868111562172055c71b09860104a7f858520a2131413b827b05921e143e687c9220600c40178867243647948a682a30156463c0d4847708b630aa881c71b09860104a7f9051098a09dc13d82c90f921f143c287cd22064a2c97a9311251a08cc451876916fa11dc16880f113414a2e164833d16e64624454836b27ce0ebc94d928b233e0a9402f807f143655645c4820b19294a6e19e8b7324b722a490ed3e72455)))) (q (q (ReplayFast.packedGroup 6 0x934808423f819e09dc22e876904ea3f841338f9704e23efc11f8f4528861fa402d86ef16fa218c3d28b7717220b441b184b50b4a528c820424d84ee099c1388275019e3efc433848508ba1da47f08f97047e3d143f683fd0c2a0ffc30583f30c06088412482fd20821ba416d824f049a0db4a279044849b3fec30186110daa410c2cd85871b750926a018770847f1fb43f4805706ce0dac5bb86db049a241c82040cf88ba1da413a827104ce1fb41f987e907f21afc3888957126208fc1c880cf0dc6421412487eb0c161fa43088f371d9e017416b8f5106723cfc2e4805b0f822ddc37c8f4a86731fb430a83ff0c16180c11084850dfe513c45986d10daa3cec7a48f4d0d723d0c270836085af182c308879d06da53ac2e5824f1e7e0b6c1b48f4a8493015c1b392a504a22ddc7f28feb05a2238a067c26707f20fcc13a823f072209c422e86bf28860ff43f5860b0fd23cbc06787cd1f1e016449c84b31f4a16943e086f905fa1bcc76d941501bd033e11f82671e5e09d47c383f907e60e4422e871112b64eec4b7860b0c22092437f8fa50b9616c41b780cf00fa384a124c2d7090a1fb43f5822111661ab47c586d51f4209247d2836f0ede3192124c7eb0fd209243e042d7890a1fb43f587e904421b6c36f88b30d5a3e947c586d50f823e84124c5a50b0e067c2f5423f84ce1c444ab893104921b6c371823f0f990926133827104ea117435f871112b64f9c3b487eb0fd2092416b908504a254e41688363096a0ce437f85c50f810ce6a21876916ee54e41b1858d04a20b4c16890850c2a1fac1f5860b07e6180c3f486110aa613943e086f920323a5c77a8f230f4a193c237845b034212c41d7807d0672444c71a45538fda1fa42d284b30aa516363f587e91fca1be43e085a50b8a12cc7ed44b586c611743b48b77288609d425a8feb1fca1dc4a5a8fda896b11743b48b77288609d413883eb0c160fcc30194811df241743b8846f203a116c3d285a509ca45f47939313096201f46608f4103863b12258d4430f4a16944bc42d78492099c138827508ba1afca2182d71f1e12d425887ed0fd24d9a25acf8707fa0fac30583f305fa1bcc76d846f08b6037c7a08ea501e22f7a258d4b51f490b5e13382751f0e1c444ad93bb12ae24c401f83f307f20b5c1c9823f0d2212c478283711f1613742e78585229e16940d285ea8963017c27281a9096a01fa11fc267090a00fc3f687eb0c06184411088b30d5a3e2c36a823f1f4216343fb8f0485af12143f6861507fe182c30182210dfe1304a2788b309c21b4436a8f8b1f263e6c35c8fa084930924a0182490002099c138827508ba1afc388895712621fb43f484b100b61a0c16b82db0aa7238c80c42d785ae0fac1f9846f08b6069c2a9468387fa0fcc17e86f911663fcc35a953b0b0a23fca348f15203606a49e244b184ce09d4124827108ba1afc3f683fd07e61fa4258936705f912c63418f8f05ae0fac1f9846f00aa3b6c06f845b030a182c1f98f411d4a03c42588bda8d073e3c02a8edb05ae0fac30583f308de116c0d3868d078a1a0c5a1468d8c160fcc03e83e117aa1a0e0788f411d49154e6cf807d18710926133827104ea117435f871112b64f9c12482d707e60fac30587e90c2211bc22d85531f4a54640d3868300fa318c3d385c718b51a0e1f08e3518aa1e9c0ba8e308aa7016c80e836d2a310b5e7ed805b1f0d09261f9826704ea09c422e86bf007e0ff416b85530ee20bf4341873b04921a3239dc3f307fa0bf4341873b0d1b3e1c7c983eb0c160fcc301868c8ee309d424282770fda1fac11086fb29861ab239dc3f30d061cec7ef860b0c0619dc33680f717551cee1f5860b07e6180c1b690350d1b11bc33b866d08b603dc5ee468380be138406f807f2aea453a2a9c2d704ce09c413a845d0d7e1c444ac88cf0ed20ff41f982fb0aa61a0c8428ef906da3b82341c60b07e63e1c76d86831f2613844b8468381de52da2a9c2490d050b5e1fc83f304ce09d41c9800104e2117435f87690fda0ff43f482d705f6154c341908505b617cc77b46838fda1fa476d82dd0be63e7a2a9c24f1b223b6c2708f9301de2e7a16bc48507f20fcc1338275072609c422e871112ae24c43b487ed07fa1fac11082d7049e3e1c2a982fd0df643ec50586ad09c23e2c3688f930fe63e6a2a9c5531b210b5e133827104ea117435f87ed0fd20b4416b8fa505b641742f9c6fb0ed90b5e1fc83f304ce09d41c987e905ae3e1c2a990fb1c321d747cf45538c16180c03e84e11f2619dc33681a718a10b5e133827104ea117435f82db05a20fe41f9839300be25bc16b807d090a1fb43f587e90442037476c85a5096a1eac356876d0ede1b5482d42d784ee099c138827508ba1afc16982d705b60fe41f98393018e12ac388895712c625bc3f087e70fd243ec70b8e191d2e1f743ed88330f02453c32a8f9d0b4a26444ca87ab130221ac34686830ee2154c43085f309de104c39d87f88d7f1da41f983f91f063ebc371853b1e661c444ab89310d7e0e4c7e8836d2902218c12780531f6e3b7c3f488771f6613745058e190eba3f2243bc001007e0dc49e094691e1216147e68357035251ba35fc7691f5e1c444ab89310a763ccca2187ed0c2a0ffc305860304421afc7db84850dfe1304a2788b309c21b4436a8fb31f76) (q (ReplayFast.packedGroup 6 0x1064162935b0dae20a427c8a9f22450ea6242826901e249aa014c0390d8611842428029115222ac9f393d10752125427c848509aa404424184df027a130c2b743a9832613542c483ad22d60dac0d491b0805300e4361848509aa404424184df027a1a94014801714c61af45b98235052a45ac9758333075242f411992e927ca4de44b18146875304f42618697002e1aa40128972827b121409e8a6d098e135426892e0827b11842618485003e005c24183a9098e134413b827d04f604f4afb803900fe064c4ac8b7325c61f3c27e4959802e130c00f84610752131c2688277027a01fc242848304fa57dc137923511524f9c0c983ad075e0dac19d91af035245a21d4c3a908c209ec241848524ba4af433680f71386502c4ee43a9875209f413d84610986007c00b807f032613f615c847712b10ea624184cb090a1f54afb84610f9e09dc13787c9259e04f491792d1067a016c1d4446188c22f6c2658ae109fa29b424184850faa57dc13d845b24bd13f62308483090a13f426f8ae117b6133c7fd84872aad13f600b84c3003e01fc0c98bdb15c2118422c848304f609f413b826f0f9e1f2427e8c1f1fae25aa60fc45b24424754931926506da0cf48f84bef87ae01fa5edc4c308c22b8424184851fe23fcc4b5848315c212142308a6d04f649743ea845b251d2b8657084d109aa131c23084c3090a120c13d84df202225ac9704ae1898e13542688459090a13f45708bdb25c209f494e4bdb802e130c00f807f098e11845ed83d715312f6e261848504fa3f6c4b54ae188b2118426384d109fa130c2428ae108b63edc4b54ae188b649a2550c45f154111862428ae104f209f45ed8bef098e1354230926a97df12142418bef099e118492e4bef88c249825edc48317dd2b86242848315c22f6c22d911704f62fbe5f784c7099e4b625f7c48509064b1c26a92ee97b7121424195f8976f197c5cfc6370cf12d962418489069d2b86242845f153209ec5708461249d2b8654c827b0906131c550c46124992a662418a99098e133c9494a99890a120c94f84d5251d29b6242848314da4afc26b92bc94db133c26592c8875352041b694230751282e3e184bc93fb1ac41cf8ed312cd272e2289574937317f4989497981ca278a36bc6970dae15be2b7848727ad25cea3080c1025e149c3cd896b29bd25b623b896b890e15b209ec485090604f24b2c6610c31258e3c88483091242b24acc48309122b944fe85d90bbe19bc5708adb005a31ac1c189ca890f121c24486710ce6186228fc76f0a3d250e3179489135524e62289414920f224c4dc400383860684001490183ee306a47fc7230e4e0c0234dc6910d351b061b682db049d147e360803928ee147a47ec1ad20151af619d8035046a1fd435e92bf098a4ba2470c52725d1233e0d283aa85e30a8c1784825904a1d8a459c0392a7521de38087da90cf20f479b47f789ba468a3f9c67710ad1f8680c85ad20b91dc67db85ad1fa11ae63b886b889170b4424547719262255ca52473b847e400a378cc1f28d117ae3f686f10bd51bf63f683fd07e61fa43b180e10dfa0bea388c05b12850bae3f687e905d64132379c75d1cc90b5e17e82d68daf1fb43f3874a8dab4e2443a46bf89ae132c808468d89ae3eea341c4d1204917ce3f687eb090a557a2f5c7e90ec516362c38e5889231fac3f48701071e1f02245c7ed0fd217ca16bc2db1b6108fe3f687e90921033e133827104ea033c261823f05ae163490183f907e60e441fe87eb0c161fa430885c90f821be417e85c5099e3edc7c78f3f20320dac24545c5899e3f6a2c6c2d7047e033c13a826704ee16343e684c30672133c8298fdb1f1e3cfc80e85b12a363c542cc87da8b1b0b5c06784c30c1618442e591a28aa7135426b8ff6896b47b447e8b7f17ba07d45b242d7896a033c26182d70982121411f827504e2099c13b87ed0fd608843ed86d50d5a1bec26a83fd07e60bf41fc8393200e3e2c7eb8fb30aa6400a25ac3fd04e2099c16b88b30df6033c261803f0dae173c13a84c1047e09dc1f584d70b1a13140af82cb096916361fe83f305fa0fe41c990351f763e4c7ef902d0aa70db424544b5a7ea091216bc27104ce09d4067823f05ae0ce4459860b0c2212c63dd85c688bb037c9e142d785ae1172247c48f099a134c7f9448fa01a13247fb445d87f20fcc1c984c307fa0fac19c86d7099e3f6c7db8f8f203a0db426b900d098a057c237901505963ad422d82a31aa50b5e19c82d711650ce626784d51fe50b5e261803f07fa0fac30186110d22133c26a84d70f7a3fcc80684e520a613140af859f05961e64122424d898a413a11fc0cf04ea09c4133827707fa0fcc7f08f971f7e08fc808824d06da411416b86910df20bf482082db1f7e130c29f84c7204a3fec0af848e849b09347f042d79166131c7fd424d9f2e404443188b527ce3efc124c45b2a3108fe13882771f7e099c7cb80cf098609d411f824905b60b6482090fb1de109267cb8fe11e8a0dac1fc83f30722130c1fe824d21f60bf4124424d9f2e3f847a2836b07f20fcc1c883fd05f609267df8fe107d60fcc126423f847e09dc1338f9704ea3f8406784c3098241141b683f907e60e4c1388fbf07fa0fac12482fd049b11bc22d8d8e847f09c413b8fbf04ce3e5c16d82492081033e13b80cf047e) (ReplayFast.packedGroup 6 0x174030806300be3bec17d8fa720423d4c1c882d906d6238c83285d10b6a3652016c02d1f4e50ac00b8223019e3dfc7f68a551faa0fac1f984710fda0ff43f5860b0c224084124824f0d82171c380838f0d5a09bc3ef86cd0da6411c82c82c720120a7c0b38d55073e357a360d0210492093c24895b8849f182c1f984da8493005c11187ed0fd6133c263904720121bdc36486ac805b3fb452a82491ea600b4810893729b622c49e68a6c805b005c7a98fed06d60fcc1fc824707221fb43f5824f0dfe1b04016871b15761ab2360c247019e09fa127c247019e182c30885cb12a609fa124c2471fda29547ea83eb07e611c41fc824f116a239c12484c120ca0e4c376836d0fba005c3f687eb12a61bd42d287ab0ede418c36386ad08b62ada124cfed14aa3f5412788b7120622d49f388b1279a091c1f583f308e20ff481086c10492417c17e82db14da116c6cf4a6d819e3dfc26584cf098e40ec823900920a21314764823320b1238e0678d91005a3f72360c2471fda033c7bf860b07e60fe430890650726171c1b684e51e520cec467424980b61bbc7ea848b06c60922245c6f90fd61fa43e085a50966133c0169046849f1fb43f4824f2042016c5be8b7729020b4482f88e320c9093e26090650dda0db4360824f0916417a52acfed019e3dfc52a8a6d04d23e9c13d90470dc62a1426a90090082131403f905912ce255c4aa93cd0ed242ec29d8f2903523d4a542c27b208e29b403184cf204129b65368a8504f6411a542cfed019e3dfc35b86e30e1e255c4aa93cd0ed242ec29d8f291ea62a0e01e8a7580be29a60d4807e94ab3fb452a827b208e1f745348a6d84d23e9a534c0cf1efe1adc371870f12ae25549e68769217614ec7948f5301fe017c26081a927c6408252ad03b04f6135c8234a4fa01241640678f7f07fa18541f586031d920b3429b82a5265129061fa83e706b128a659b8a28829b005c368814c946f004c8504a299c8639242eb8c5c939304b44e44a15889a05cc1da8b4a93c726347ce49dd8cba204233dc6030c1619ea4ecc85127bd270e2fe8ee2936f20d448e40258632229a00bc025002e26dc59449bb8f9e166a012c07d004926de4f18213142925e620d909892e70a9414e927892db11149bf496b887e1d7406690f492c7033c004829f1f7522b61fe88ac8763105c1d849478d6a00e44a34959a6c243da470cfcf2a3d22b606782c689fb0c5c27e48a7883611ba242c485097921ce224884b29d120a641d8fca8daf115418146bd8f26214454a46a9889a05cc5a5469f8f323a7a34bc42903b50ec61d88f6c8b671154aba442388460d72292c4551dc5137e20494aa8913103c9a78b6e890f111ca8044858f9220c2241ca7907c100a6277855b0b65005e00b8afd0e3a00a206cc65b0b8d00a600b8afd00522bb44f1821100fa2852014c3d30d2e1aa442a80290cbe111c33c84730c6a18c420b813c8053036431b802913c504f63cd87de81b3278c42a867907a6197432d869f0d52036420e84730886545206cc8550cf20ae41e980d90cb61554597869f0d521f7c3ee87812bbe10645868a8b09de541206cc8550572159c012402994d207cc5204025802e2bf200fc65b0b91005e00f8017098601fc35e8489004a09eca5640258d7a120c24284df027a00a426384cf1ff6121c244801f004a0f4481b852506321b5c32d8a93268e036431b911d28c225e485b46d78052131c24184cf027a1af42448ffb090a137c1e8852504e247dc2438a99206e1a7c35486d70baa16b42d792d7235606a45b291650676577c20b8aa88daf1af4241848509be04f401484c7099e3fec24384890d3e1aa44ec8a830fba577c20d9461146e027c85b46bdaaae04f2352c44721d900a62448029027a09ec261801f002e01fc26194ad0ad915be93691d7054a4272230c0cd221d00a623084c3090a007c00b848300524afc03f81930ade09e41388269153247cc91682b722c606a48d4853b06d648222b7c4890052121424180170986007c09e84df00fe3fcc1e8896c8a4b121c23b448988c22bb21d4c3c728fd00a6261801f002e01fc24284d5005247fc26a84610d2e121400b826704e20ea41228489138629d429282e928c228a404f90bc8a4b29d44e18485002e009456a80c1014642f2244c48524d648dc20b935b26d6121400f802501b2448c16c89bb0196293a1d4c48509aa49ac91b83a908324d6c244912305b213f407589ba89fb1114a2d4489803e3c821d4c48509aa11844e183a901e242f21d4c4611386121426a83d7253e120c24483a9017613f48b5939d0b122b6a27eca29090a06a48d888ad041a0dac52a8ae527262ae21d4c461002e120c244802515aa02fc2468c8d15b500a624284d507ae4a7c808848309be04f42308017004a1b0c01c8029246e09a493584fd13860ea485e856f052a298c45593d10a4a2b5405f848d274a2b6a292c4f90176149424a88ad268e177c52a865f15c915be2428017004a1a9453a44fd890a13541eb929f005248dc00b813d04d249ac01c86c30906137c01284fd0ade0a54352c29f11c203022b7c01704d200e4361848509aa40440128a6311564f4423b84870ade2a1406085df09f212522b7c69f003e20bcacd93aa89fb1214261826924d608a424184df027a42f414e885d114e21cc1d489b70592))) (q (ReplayFast.packedGroup 6 0xfc60678f491eea06b484990171d7d0926028826d060e00dc016824907e21f4424583390f9a033c02084cf1eca3e3c385895712aa4f343b49093210a3ad4774852329210fc607b833884930144136802d0f9a033c30583f30c221f443e5848b0b8e09244ab8955279a1da4a2183f11f4a3df480e908516fa218c849883d1df20b441b18ec51ea23d048be43f1819e09244ab8955279a1da41f88f651f1e424c84292a51d6a3ba479f803b00ba17421f8d443019e16b4a5a87a5009e0f5c7ab90170357424c752406f8c160fcc4b84051806e00b413c805104da3e0a028c1ab0dc601441f8870f12aa01bca2187ed047e3edc53e87a50df21dc2037c1ab07e2091c1fe83f30fd23f2417e806e87e31b8c26784d51f6e3ecc0318041098a3f0c4b38957279a08cc7548523202e06bc23841ab819e09e47ad40518fa2122a01bc3f100a200b410e803704da06ac30583f312e2182c1f984db00ba06b413c807f1f063eec7e4804100763ecc4d88ea887e300dc10e82791f7d0146016821d006e0fc40288fbe87e300b401b80510d1906ae0288fbf1f76135c0288fbf019e3d6c35b8f830dc6182c1f987d10f961c3c7e68fd112ae25549e6876907e24a947848f3301fe06ac02f83c127c6061c7db90fb2645122e06786b70d663dea124c1170e1e1b7c7d240518c16180c3f387e908da1fca01bc7ed0fce0c1c01b80f7049201421cdd0930dc6252216bc2dd05ae3b6a028c03707360144020860b07e64cbc03f405180a20f821cdc0510c160fcc02f84da80a3087401b8051060e03dc1fe860b07e6122c030806300be017424781ef05f6133416c84d307360a7c2a0901489a72e1c0658cea899b1334778448b891600da266ceed099a3ba2247cf971f1e13347c9448b80822fba238c6030c2247d21fbc7cb0b950b5e30a860b0c06184416c8e9480a30c1c07b80cf00123dc426b86110c2a033c30586031ee211c44828f750d620c1c1fe83f304da3d5c3438ed721f60fdc16b805088e3033c00484cd1eea1ac438689550a823b5c02e83f703da023413690dd1ead0fde02e80cf1eea002430a860314ee122c29a8ea10a0a35b21cdc963205107b6067839b03da3dd21cdc29f053a3afa124c6cf0e9903de06783fd07d60b14a5388ac806f087407b90251ff609241fe830707d6033c16282951ee21b0c01c826d1f2e50f445188ab27a20fdc808839b035e3c6c268803687ef15044878ef0873700ec1c2c06300fd092610e80f71ff64094268824886230ff41f990fb0709092610e80f71ff609243f686030fce18443a693e52b12163482140f784920c1c06787ed0fce03dc0048ff700720c4481686dd0736154c4a384f90ea61b3437890308737033c0048ff700720a5449593cd12ae154ca9543119fee033c00483110fda0fcc3f3949508e21a64ac3936d0e9643ec14a84f9091e0fda188c0cf07fa18541f586030fce0e6a07bc0f7062111c623886fd0917005c01d83f90c220234768807e88e3017437e40f789a6182c301867701ee47621cdc53113d50c460678f6106220a5414e8eb104da3e2c0678f610d6e0fac301803b0aa61a1c772805d00fe523c0d7931286230ff418383eb019e0e6c162860b07e600ec18890030a7e3fcc031807f035a154c26d4311a92a09b47c580cf1ec21adc18383fd07e60b4417d90fb1fe6123c188439b860e1fb41fe83f30fd235bc24780f707361bec87d876504da0bea1cdd42b20060c1c1fe83f31f160bf416d8b86849308741248ffb0aa6033c7b08fff053e0ff418383eb058e35ba124c6030c2a14bc183821d005a033c12486bb07361b64238848b0a6600244b180392b2514ce24580cf09a6094435c8f7a8917033c1fe830707d60b1c7b89025053e14046ba4471802e180c30a852f019e0ff418383eb058e1fb43f586db0d5a11c47b89025053e140453d447184461b8c2a98f930a022bca1cdc7d10059094635d8039053e14ca124d029207e134c3e88017207e033c3f687eb0db2413c12486db0dc61ab41118f9a8493033c7ba80390de108763ea802c83db0a8c750406f8de636c2028c0cf1ef20a7c825402d80a2411c13e802c80a30144810847d005a033c7bf821d0c161fa430886b7099e01bc82f81ed20ca171c2d68e5f07821d643848e1283db01bc82f8051204200b426786e1019e3dfc35b87c70e1e418c4ab8955279a510c1f8883d0a8e3ca47a98efb035603fc03293e303d901be0289021005a01bc0f6c26d1f4d01be26780cf1efe1adc02d806f20ca19aca4f94b480df016c0678f7f099e1b8435b811703da25541b194430915014690190650c160fcc1fc8611049240240288f530b9616c40378fa707360ddc70984d522e2411a028c249240641941288051208d09460678f7f20121b0c01c802d0fd61f9c36f84d50de20dc4a1490631e52255c1a880ff035624c429c88b3008616147898a4e8493480c12887030dea1b0483290471f4e3d4c2d8837720f609243eb4251a40641940678f7f0c16184423890470d6e094433589550ed21b047a985cb254a01bc7d346c180da00b402085d1835a01fa128d20320ca11c482386df005a135c81d8063299a13141b0905f20b23bec4b3826d12aa3e9c3b482df00a60942238c7ed0fd61b2452b93b284933474794402d9fda0ff430583f307f2184452a8fd5005a) (q (ReplayFast.packedGroup 6 0x52c2124c0cf1ef60fe41f5835b0e0e185430586030c222a0c2cf8f010b1637a426787db09822412044c03700a21c1c0448a8303da1f6c2608051006e022406783f907d60d6c6f780cf07f20fac1ad83fd0c06184419c84d7099e0104806901b286e13140d490150b3e11c478a85230b163ad416694a8811300dc028808900c61c1c44187da811300dc028860b07e6136c30586110b920fcc1fc8391019e0fac1ad85c50366133c0d3901b1f1e3cfc044836b0baa37420d9c4cf04710146028827b036508e680d833d1fb508767028d4f0e7237e20d9c051006e00b406783eb07f206cc3e7835a836700b401b80510366017c3e786030c220874364804129fe29a42cf421d8f92017c3e7821d0c22180c2cd823904920b5c127845b1fcd0b5e22d8fd6849f161c6f484c72792116c7ed4249819e3d6c7e68fd10a3e3eca11cc6110c06166c1f983eb08de37741f983eb08de376430586112792171c2ea8dde83671f9c01687cf006e08741f983eb08de182c30187e90c2250543e485cb10ae19dc0d9859b047237646ef85d51bb908e68b88dff0c221f3c301859b019e0ff41f5877104720924163824f061e2efa127cd490baa352a124c7ed0fce1b143a54239819e1fb41fe83eb0fce17ac11c86c50a4e0b143a64239819e0ff430a83eb07e6180c1638537121a519c5ce830f1a7506ce82880f7098a06cc6a7421d8f9e07b401e87c914ea1f3c30586110b9645c413786110c16172c1fc83f3072a08741f5846f019e092411c8f2b1eae462c22d88d11c150926308860b0b960fe41f983951e6e3e1c4ed8fea8473184430585cb067a3d347d0906108b60dac2d88e0a843b033c7d78f5b067a3f320f6c0cf03da3d747bd833f1e0107b6a2c833d06823c2a0d9c0cf03da3d6c75482a51f8506ae1b78fa48343033c7be833b1e4d014601b8051035606cc00b8f1b019e0fe41f58359029e3efc7f0860b07e6180c237931308b606846588c45038601dc75d8bb501d607cc7788d01011a0584a0a41b38356033c13f8f711fc23efc1f5860b07e61f9c01e846f08b606cc0d484db0472087414a829f207e529c7fd84d1281a409210ecfbf08b608e412480f7043a3fea124c603171a351c075933d291e3bc211ccfbf019e3dc41fe83eb1d760b1414e80f1171906ce01e806100fd06ae0678f711fc209fc030833b1e3606ac7fd81b3043b131ca159010836700f430583f314d2136a0d5c0cf1ee20cf419d90431a3a3c6a054c02b00df02344b84051806e01440378269019e3dc47f08f97286e004c01e80411e363fec19d87f5114622a43b4944327ce02a480581ab208a0db446741ab8b4a130480884c70f4902a67cb83f307f20d8c1c9886309824042037c0cf1ee200dc7f0802d07d60fe47a2806f06660d6c1ac8d1d1ff609a436180391f2e015c11a88a30ed252043e1904480df3d1402880cf1ee200dc7f0806f067a0cec8218f1b1a3a00f47fd82691f2e01fc0319011098e536a037c051006e09a47a28fe107e60fe41c88f9706d6066c6214051806e014481280cf1ee23f841f5860b07e6180c1fc806f03520d6478d8677067619b46f686bf098241141348f9707260db46e9406f87e6182c26d803700a240940678f711fc20fac30183f90d063fec33b81b10cda34741ad9043067a3802028c0cf1ee23f841f583f900a208fc82080a900de0d6c1ac8d1d035209a47fd8f451f2e1b0c01c86e91d9a0d9a054c23f2082018c0678f711fc21fb430583f30fce0fe419e833b20863c6c68e81a91ff609a47a2941507223e5c1b586e906ce22c49e68a63052a4f9481f82331d76343c0ef948b1de101be1f586030c2202a40d48f1b262601bc7fd859d0b1237ea054c1931fc2182c1f983f91e8a505413483911f2e0dac374836719fe2ecc45a81ff074d014680880cf1ee23f841f5860307f2184402881a906b23c6c989833b00de3fec2ce84c70b1237a2037cf1b019e3dc41fe83eb00821314238903f0a463aec16681c3054a3252028d011019e3dc47f083eb0c160fcc1fc86111e8a17240d884db0b5e131c1348ffb07223e5c68e836b06b6410c19e8dd0806f0874028803704f240447df806f07ae01740678f71202e01fc1368ebb002201047cb829d1ff61bbc02d853c80df3efc0378ef12022182c1f98611015206b499781b31e8902a67df806f1de2033c7b883fd07d60fcc1368f9705f60b64054805f202e3aec1628a0681533bc430583f31e8a07bc11c406f81d63bc201bc051043a01bc778803704f203ac7df403784f2014410e803700de3bc411f90410aaa0ff41f98fbf28560bf416b8f97099a3efc3748b9111624f344388053019e3dc41fe83eb0fce3aec162803101060a7454f82f1231a13bc05489431a8901be305861106c21bfc8d185cb04f206b4188839a80a309b40288037005a09240d5830707fa0fcc11f82fd049e01bc0d6839b80c6252a0d5c0cf0fa21f2c24584cd03563b147d2839b1ef906ae11f848b060e0ff41f982fd019e1b7c385895707e24f340d58f5687e31b7c1fe830707d6033c1628063091608fc4ab8955279a1da484292a5091e07b41f884d3212650f4761800116ed134e10f80cf1ef23dec16d871f0ede29bc4a7448f87fa0c1c1f580cf058a1fb43f384c5091e1d3442e869106c23b5a266c06307ae405a247c4d51d61) (ReplayFast.packedGroup 6 0x11602282bd06a65572188c0470a5a12a436985aa802f005c8c242fd802e0cda178c01713990a9e00b82a685d7005c79642d7802e1e2a15bc01726f9058600b8160851f005c1894261802e460a129c0172761094600b8eb6849f005ca9a424d802e1d52124c017161108fe00b8f068473005c28d4235802e0a3a119c0171f2908c600b8a5c8367005c3e941ab802e1b920d0c0171409052600b8260822f005c3d940f7802e20b2074c0172afd02a600b939e8113005c9d14087802e521a037c01728e1015600b880e80a3005c0a4404f802e1ab2015c017005500de33087b7102100b602084a2800b0014a158017005a021c002822300a21c1c01b80cf0fda18543f5860b0c06184403789050dc2022405480e90e021ab449d86af03da31240258955288620f42598f2b009e0154a16838f01fe06a476b8f07275103a600b86110c2a033c3058603120a022411187ed0fd61fa42e38e5f0fb61b4ca3886ad1ef2096429440a9800a01bc3088615019e182c3018905011200dc028802d010e1c1c1f583f901521e742e38deb2a121f6a054c017000a01bc3088615019e182c301890501120144370847d006e00b40438223048e1fb43f583eb0fce1fa41fc8f7d0e021ab449d86af0d9e0d6c6248f75154a37c46f98deb12aa19542e487bf029650b46e790ff087635241bf873306462532044c0cf0b4a16b42d78f7d09223caa037c017006e0144002802d010e088c06787ed0fd60fac30587e907f2184435b806f0da6347435683590db61c0438785c712ae4f340448df31bd608d412e80351b9e1e9c7934089802e014435b8037000a021c3f587ed044600b403786d30d5a1b6c387895b27762554a218957279a1f9c06783f907d634741ac879b0b0a184430587010b8e1e043f48089015252d42d680011cbe39742f3892b04b218847de8daf01a7278c4bf40a99fb60cec78a408983423faa037c01700a200dc002802d04461c1c3f687eb00de1b3c43b86ac80df00dc02886b7000a021c383806f1fc6405482786e118920cf44ab8955279a510c3ed8235107a00047a484b30b4a1242037c017006e014435b8005005a021c111860b07e601bc11c81ed0dc23124025895712aa4f34a218233107a02247568f3700d603fc0544089867a3d340358a6880df033c1fc83eb006e0d6c0438dee805b005c04380050446014401b802d0c160fcc07480f70d6e02247eb8ff30dc231244ab8955279a510c85d883d1e223cec01e806b01fe09a40158fb3212601bc758408981123f6c37086b718920dc44ab89551e16045ca2188668113461c35b80892036034c4ab866b0f864072069c0d303563c52044c0d3230e1adc3f587e702ce31241998957126222cc2c281ab1e4a1f0c3cd82690d9a02220d5c60b07e6136c08bc0ff035200f429c40f7819e185430586030c223d8448280cf01ee09a47ad40f78dc21ad40678f5d07d60fcc1838c4906e225547809443107a11bc79581a708b606a462a40e9a8560012044cf1f1e123c9c36f8250810f00140288087006e014400280890f02033c1fc83eb06b61acc26784d728563d940d9900d098a405407490190dba259c4ab93cd04620a7c1348fb681d3033c7b282eb1f6e03dc14f8d4e8113088c04485c51fce13542f986d31fad022611184cf09ae13540748089022e06ac2f98787067106ae36986cd1ffd045e818824d200903a626a84cf044603a42f9873b0da608fc82d40e9802e1fb43f583392036406436994708113133c06786dd28560ce480d8f651a3a3c544b393d52175021ea158338800f480c2e4400580a200dc01687e70fd2022400286b7000e2a0c3e180871f4a3e1c78286df217606941b888a9279a0adc7c593bb12ae116402086d30e1e215ca7f84cf0cce16147c7824f0bd1021e0038a8307d6001437180871e16094c01a804108e21b4ca1b94ff0326075c07484d71fbe1dac2918ead1442259a074c5850d6e1fb430a860b07e61f9c08b897112ae256c9e693bb125617bc14a866727ca523cad5408787f20fcc0038a83019e0fac3e18393000a1adc1fe808701d23c9c0d5804108e250dc12484d71e3213142918f1f059a3a741528d5a84930fcc38883e11e2a55d48d141ab9e22135470a40e986da1f0c79340878dc61adc85d81a506760dc445493cd27ce255c1d5811706da135c3e19035200e13144b3800c800f0fcc002860b000e3e1c797819f010e3c1468e82491f15021e85d833b11524f9c1d587c30355001e1f983f9072200140038f3701d23c2c3e180871fd5094e78583711fad03a630583f31a3a09247eb40078c160fcc00380e91dfa347479d824989aa136a074d0bb034a0cec45493e707561f0c1b68f50800f1adc3058611033e0dac02b853b04a603a445888b5099e4f3483693e721760eb43e185cb000e34748d18f14800f401c2d8800703fe2f2a002c0cf1eae1b8c7ae86150c16180c3f387e90c2209247958a831e0206941b88f61008211c436984f929fe16143e18f7d06da0b5c45a895b10ea54e4000800512ce3dd4a5384c51d42002407994d485af4f9c9dd83ad08b2215c33384930bd22414127c5a5229d092637180cf06d6015c1298f611a3a3c04a8d87c30b623df2044c051006e033c24580891eba3d5c371824903da2a0c795927d0a7509260678f5d1eae0924795819f06d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7401189de803b005459589df0d82082c360801d0d7e4e4c07c8307147a4e945628aad15363c7458b40f9803a005451e86a70d324c54212874b28bd007636083d713be005435386990e9a00740a780f90416008c9c98225044e2b143f18015044a1a9c34c874d031e08841cf8aac844310bc11182210f0a494c8e9921f08c63ea492c88f706e6168c14d8a86844f063c1108ab1151a2b24217839f0642494c8e984631f523eb414d9448844b197c41980270d6103e61878a86803b1b0435c89df002a0c1c18e801d1066212403e80050046063c11282270376197c9c9845109b61004aba9415018e10ac272863710fa07542aa809901f221ec47d853b086a118c556839f091d14ee559868d159610bc231402383fe299200ec27b07ae005435386a10d32088c112801d0d56008c3ef87dd0f3618c49f794f7242a5374412853b0f811b0635c8ae88d7f0c54ad086bb80fa2124aa246b987ae277c00a86990d562154a56827b0fbe1e6c1a693ef0d6729940f98a3c8d632e7c521468f8c625372013c833004e0e9c51e468790921b5a341c3c10e3a1f6a013c8371661005642786350046005421494df2ac2009c53c94dd05720bd42938a7117464f7c532868313a607fc56b4683885218d442792890446007401180db14e2567c5d182ff27be1a0c0ff89de8d0726fc56e8aef15a217cc5484027802a558401395bc8cd706dc32b85d0802b0054347866b03e22842335c9a9002a279c0fc868e81c7159c33a40158c6a213c53c868729ba1a3c00a83c32a821a0c071844b0cd5038e57786a70d4200740118a910eda038c3ae80d122291a0e341868e802b213c31a928914f253741eb80148d5b25044b0468f8c6a213c53c8a648d0f1a1c532468d95de0e7c56546878d0e19aa00ac6a1002a007401386ab03221f040d887d9028d19ae649866a8d0f0e744278015003a009c1f1930f028e17140d88191272219ae335868383ea07fc4d4466b944a07cc4df45f38c4a00a22f7c17b2a1917ae31285d189de30ea2e2c84f27d916fe3c893208b571984ad6458d8ace0ae22aec1b90fce10a49aa4553867642ec0d28b448a8f20d45f4453d8b2e14da1c8c3e3072114ee06d844b06090cb619095a8829b112c143830103721094200832b065a053405880b7005514e62ae8bec8a6716fc5cb45298cce435c63640bf8032003c05f45258d3e129c50d43b5864a0ed41ae451b8fc6189c44344db88a21a22248c64f0abe12b42a84465a27a16bc8aa405580aa383c2328e25042e2f3a247c4651c4a015410b8e0e89171994292446580aa383c2328bcf0422314a23ac45108e1119602a8e0f179e11940ff8d0e88cb0b8c7168bcf0c6e0154707865f10fa19e4419884f1c5611941f18451238236645f4848b1ab6159c24744658c6e197c33c883305c638b45e78ac50d12505481e816b0342356c5f48d99047e33242488e1c875b0c24a2342e390920e9a170c65b109e19e202ac055179d07ae069891c80ab0eb4712885509b6343c02a8c5303f22f3a02ac3d500a9056e0698b6e80ab106c23984491c5a11146cc847700aa0c6c5e78be91ab501560f584651c4a0fa441981eb152a190c20d84651c4a4c4c08091c929be1f9c0dc8055128a11d202ac833290611146cc883303d6537c2328e252392375404c872f060e2e8c6ad840b05020aac45d8895118636640f5883308ca38945d18d5b05020c1c26d8d0f158a015471686590882190c3f7845925122104711899b0ed22f3c064931d05c60b840ad875b2a7111965e783ad89b6080468741eb9c5620cc26d8d0f179e07aca7481f918a507ae5e7883309b6343c22c8ac7158610b422484451c5a366441a80c91c4a18dc9448e230a36387498a8d5b06160a040f587370e66038406f875d110a443c3cf87a308ca07e4347911511d20eb228dc4491c5a20d471288330c6e4a2471184451b32136c687862b005306dc01444db958a136c266c41b0c6e4704266931289b7389426d8c53088e106c562851b1c42147c33185db1c45147e991903d0461146e26d85e118a5136e20d81d7152638842e98e22804b0f4c01244d38afe05fc2e541eb8c6e0c2c1408ac52392106c9898099099a343c0fc8c53069a4cf47108dd50f06189c0f544cd809a0dfc567414d850e0bec9a9814d058913061e781b0896319744268449101908be2cf822f0b35124631b84b10cf220cc27784911ab63d9c260449190662b140d088491c5a12444b58d988923006c40a80b710660a1c2498d0f0882032c87a87570922383c2228317036513064278e2a8963155433b44938cbe244a248cac5042e07fc1088e251a1e314c32f89130341123e24782171c49123e7168e1d0ab6205405880b70c6e0c3421a87e51c3a2b140ff82111a1e314c9d281611c4247ac31280c70caa1d7497888c909de24841ef888721ea15cc4199374891720dc1058cbf17d2356c05d856888e3197c344801728290fc632d8b9e80a3197431a880d00a2202a1d3c6372a390e6e5b9876f114625bc3d5438f8cba0382039c07900e600aa1bfc08d0086005a1b5d32307c60bd21b3c6350cbe10a498991c12b061a24a0a808d002d0d4e21389ef0d0a4e1439f804e80a31be49c2872300a10d063dc8a3a867301a49da43378eea16543cd43238cb6071a189c65b0aee12c215ec9752429) (ReplayFast.packedGroup 6 0x1db40f98a9314d521065138af1040a07cc4fd85b314a520f629d8aea905b18d442986788f17186c33c853b0f16214c513862d15a51e2e3c58a450c5a2c3a3b6c76d148d20a632d8633104b19e4408c53b10aa2baa407c20503e6284c5498a66901b525c42293ae8fe7196c9fd47d9815200ac250859c8eb7001430c4729926616da29dc72916162784319875b29ba2ccc29d81ff14cd14ee1b38afb0abe11fc32f933114f22b1c419896b153a114426d9575018e2c7c29d892314911f4e3e985e30bba2c4a3e9ca090baa283223ac425102a02c498980b708e91ca639484f906ce27841058a3f0f4b15a443e47a398d617243dd83608e531e94533432fa9660cbc76c87288eb7284c10889e0870b01041c2465788fe2b0454b80d111364a24589450d909212f21b3c65708fe14342aa85670eb62784585820b147e1f4c59987a3165a0d9c5db8451106625ac54e47a3841628fc32f847f106e25ac7b38a9d1512114426d87a328291f4e32b89e104160b8c51f47a38c6e109440a837f262514364f0850d0416195a286c50d147e21f4533475b8a1a299a32bc65713c1144648e8739130e23c428846578f4614342aa85670cae1d6a3cfc8530c6a29e23adcaeb161611ec23e847f14ce2b3c3ad80c70c5a02842858917123e152c327865516462a4c3b6c205142d195e32b8aeb28261d5c2b385550a1a11f423f876d14b62c3c2668acf0fc628bc06381b50c5e1534490873b0c9e2c1c549820514051db6a098757089221342aa850d08f611f423f876d0c5a02842858917123e15342a480c70c9e2b3c1818a608edb2134286875b074e28623adc4cd147d195ea0b8aea8a1b143432b8b051665143632b884f0a1a196422086570c6a1fbc23e847f057215542b389cf0196152c492889f03c24a243ad450d93c213e432c87e50cae18d40db847d08fe1db4065854b12422494477873b113e18b431281f903fe1e7c42992890a191e7e4fd8ad929a2289a3c3cbeb0a151dae22295368caf1e7c2b38b0b0f3e159c2aa8b2d0ed6195c0fd87868f3f1e7c15c47cd890211f43d385b68f3f21543b581fb15d5038e31980e28ed72cb43d2876b0ace502c3d28aea8ed7195c3b5876d9616156c4f0476b836e120423f878715a6280c3cf876d0ed6146c49047878fc606dc23d848108fe18ac45789170a16026457591c90f0d1ece31993a68f4b07fc4f047a3a8162baa3cfc34d0f0f1e1c3c5c62f0c5628ba3c3c7e3036e120423f88b910d61db623e847f0a96032c4f0476b8fc606dc240847d08fe2c0c4ea862b0cae032c8e588b88ecb213433c444f889e0142286c47b138a1074397850d0132472451a89e908720eec511475b961e2c1c4e7843902a207fc55f8a032a822b4a3acc66327e51d5620b94748ea703340658cfc8e9f260411242b185620302211c32508451cee23f8481110d1cde6858bc50402383235cce410d71050602193e102811cce32f82b728291c8e2148b388e3f1cbc41994de8e23109417a470f8642531237dc84913b9005600a86fa8de70054379437f802a0dfa039c01500e50d4e00a835288eb005423a4471802a11c2028c01500a1053600a814c8a3f005428f44cd802a133200bc015002d0bf600a82fc85e3005417842a7802a0a9a175c01505d50b5e00a82d6856f005415b4161802a0582147c015051d098600a826084a700541294251802a0942127c015049d093600a824c84930054124423f802a08fa119c015046508c600a8230835700540d54149802a052208bc015022d03de00a80f68e1b005455340e9802a03a2054c0150151022600a8088834300540d0404f802a013a015c0150055015e02b94c08e172f5c5b081f516f11c262fe94148e0706640d291948e031edc41846fd887e4cb2359c63718e10aa6aaa921906bd02b68a38856804f104c48e8739055100564ef801515d2085c1058211164a28f40568a10802b277c37e8b25004e0054359402793be1bf459280ad004d1bf61068213040228f45088a6515260d3458e85d3162d009e013801590aa121c00a46fb8c7a022499046f59072303a379c0d701aa00ac15b95d4871b31349ea8b7287130e341c484008ddf52ecade46e59372505236fc6a30e9d078e03283c501ba078ca4c46db8e36549a2fdc62b09de17ea366c739287d1b1e0dc86610aee535c1c146c5885252ba360c013001e063235fc10d039101be9b1806e8d7325cc84f4253876e094a012c4450049121e20b84868c770e84ac745ef8dba259a2dfc3c30bdd157631d85be89a7198c26943678aba0d9a358c41929791aae32c931c8d4f015465f434190920d02350c4e129b1092e0678f5a843f087c125432fa07a0cba124c2e904911a663278f848293112c0a446979db23ff2129c44b04a51a36328911285d71084175453b8c9e3dda247c43f11090dce421930e868b1124425830285bb3d04aac4051908a0142056d54b002900c601880ad28790b561cf83210689089e424830282d30c840b442258c4220a2111c2df05ba4892110c64b1035063e13e84ec829f190c34b40f9931a168c16a881a80471d740689502803b26447ce4015802a008c34c86ab003a1e6c42a83d308ee09ec3ef401d8046007496e865f004f28444ef81f914c9008e4ef801d14220844574401d802a2cac00e86c113be082c013401d8d82)) (q (ReplayFast.packedGroup 6 0x22bc1ed87fd0f024e2c0db8233116f2c6c53585d316de2c8c43a8ab4846711ec0db88b7025a4cf478685fd0b1629fc52f80b108aa08cc77148b7916e2c62474c66f0cda20f4468d517116e556458c483d8c421e2c23d847f130e23c428580992ab2545c58c8621155e20f408681d3084a2a22467d55920ae545c0db8621119e23445258a51084a53c441e48d18ba61154aba8b1e919f556453f8a5f084a0b34a5981d3051204ac0b048b9879e0d7a41ec47b09021e0c5b794570b1d193641e88b90b66233c326834514a5233e2d986610c421f8c23d848108fe0d1456c8ad314a6190498a82e9036e29cc55188af0f6e104c3c1892712fe163c3fe810d1066400498948b996222bc458d86412706177c99580b3119e2c0241ec83d10e62c8c2e98b1a8c5b275c2ec89c68a2314443164841963e174c58c462d963e18b442085d3106a19b446888b9042e2782471d3a5136923461a68b1891732b6456993a50f1629ca420c5db142518b658f85d90ba6176c4338217040222e43168a5310820d344f648b9a706484456c812f13f518b658f85db0bb2174c43382170cda4c5432088350c4211ec23e847f017202cc45c8a0913f628044f9841b265612a424b841305da022430395d312d61e044fa87fd104a25fc0368fef0c5922e605980b90c82058445c8af7107a4cac467c11f00e522e61a681d7025e2b341f1902b27f9219e43389a5138e125c1a681d71992556464689c107c602cc303857b040600ac81e89ae90bb18843f1847b090211fc4bf8985115e24a40db8a61117202e405989d70426085c5068adf069a0ba442e8b13155604343c1858e91734e0c56f821713ad142623d848108fe1424478898707b61ffa433c9d70ba62752420ca610ba6297a41ecadf0ba62b62288c867106a192c31087e3090211fc288834d03ae3dcc1f184030f0255d43fe897f115e06dc5298217135d144643388350c962c642888a9302ea55d4abb83e3085a114443a884100d2037404682f50bfe20f46354841906a192c2e6883d8f3a20644c8898116de26f410b8aa28d9b023402e803b005514462ef8193106a192c31087e308f6120423f88b9025a0b3c1749517013214441e381b102f200ec01580b10d9a06dc457866d0402245c28589ce8d9b11ec4d78841149615943664511859e20f452c951701320ba43108511016201ca45cc8350c9618843f1848108fe22ec5b788b912fd22ee5288201137922e645781b714cd22de5b78aae90cf284c2f285e110ce2c62456c5e11631219e0fe88ad10ce299a456c7ef115a22d410a8acc916b198c75385770c7a06e44599321262616740ea879507c60fac24e8337282a024407448b38cc615dc09381391162326c074802b096e1d62458c6630aee18f40dc81e926460dac07483f32a5922b610a8a5291470a0437e478b8e721e2a442c6630d4a111c9bc93f111070dfca0a487b99361b3a43bcf41270521d60ba812d098121c648e830919f5219e33184a8824b15fc0bf812517cd144623d847f14a6292c52d883b0a2121760b08656908b578c3ff483d8402080c4e0482983ae3324aac83e501663e040b0802b07c601740f3482588a208fc0f3481190a2096a3e9c0b30f9b0584a59476d8cca12a2367c08910fd183642b825a8953106c223851e809710a43218311029e012c30684a90d9e1b1239dc2b709c9108e1db84228caf111c384932a8c53121c447453b86ce2c9a1d3d4b326f24fc41bf914686cf195c31488110a760d9c41285d516020e9c51646578c52204441e853b0b0a1db41b3865715f22c8c32e941708922c843e986791cc654dc3198aab08322c1ca898a808caf18a440883671052551458046298a76209432b81b50c5221142ea86510fca1cec497883d0a760d9c52c804d02961f342eb8abd27262802422c36703ba0f8441288298baa14ea32bc6570c662044412853b06ce211232bc8250a760d9c32b85d515e9195e412883d0a760d9c32b81b7105213342ea8a58905314ec1b385d51459195e41488250cae20f423d847f0c5a245c2858099239228fa422c5d5090520a6412853b0c4e189440883670baa0ae457f8a2d275e2bd2412c76d163d195e2aa940b107918b6240847f0fca1944457453b8cae14ec3168af10d1e2b6232bc62d0cae2c644128a47281615540da8631090211f423f885525ba553453c8645166a29ac3f1862f117221ac2a580cb13c9209632e92dc8caf18b432b88252a522c6a412c855069a0d9c1d38a170bba2c0232bc62d0eda54a4591462d907a18b442a86570cbe133490a8a328caf20a431683670cae296452f8a19069a209232bc85506ce2114a05855510ba18dc20d834d29d24e4432b8af690bb18b451f4845a8161554414862d10aa0d9c23f89e1019607e41f0889b13d253f44fb48298c5a1db451a8b13099a0d345308a0d03f2275a32bc4450cad18b63168a6703e62782316c83d0cbe1f943b6885528164b7453c8555162618cc4ea86510c5a2c0a412c5dd13d91e1e4278a788c5b18b43c3480f90aa2e7a3c3c47b090211fc0da80a10f0d1db632d876d0c6e20923c5c47b08fe18aca44891c8edb20a432d853b06ce11ec240847f0f1627843b687e5101e289c5668ad3036a158c050850b122e1954457480f93c2203c51f484194b62a4c501476d93c214ec4208345148e) (q (ReplayFast.packedGroup 6 0x1f34119406b80d60bea116c0b7005508ae115822d10c9053e3428453085206e43f3934910860a3c54a94df0f121e3c34d8251046a27e408083312976053a147c42910862a5423c828f0f121ed2342c8430d0a0d4c4f787b584a21ed4415437388524d241b98144824f15ec0934779a85e0ada3a2c779020e160a39fc7450e7e013a4b8c44b29d9253e4a78e4a92df0804696496788a20a1c212894b0dca209411f816120924c8a372c16b023e1b924a3c4172a6d220e2239536846708cc74448818d2a2202433c6330ce2159c3ad485d80be0642119c8670466251c601423390ba220c31988e90465258e04995670c31258620c831b26b5220e119888310b9251e0f98d2c9107220ca05893b80fa15a2433c85d0466219c222888310aa53a4670486790ba220c119886719c2472449d92fe91e318cc474c85514f1219e42e88830466300c4338855180639b47458dc12b9640dc6be4867889254a46548cd72a6e106447442339106217443388f11c96300c1058233128e253c60149478cbe1144991941501aa05846648ce0846708cc601820b1806253c6708475128d23c660182e311e124ae1f18f4090cf300c43388f191e2392a433c92b10ce08cc7254867925621744418c0312c2219c6be49618c6e300c98a81a10032006c72581ff1a5a201c4a9c0730ad1253e0ff8d2c92570b8c42ece871806083442e8ce091cb04cc0d8485d929e300c100885d1a5a220c4a4845911ca24ac6018933128d253e4a48c03041a33844398882929b2094303811f2425252674389491c95252e212900e9293085c60149479afa3d9c736493387aa20ba472ce4b1d0e2394601820d19c123964728932928b0f4487049438a164e0a493c927066124ce4418933128319049c1932b1277047c49bc0710a1524ce4418873180637047458e6d2b9635f2472c883262a300c43988e51cd924be9af8b6e91cb217474588ad1b810ea618b83a890cb2194472492b8c824e0c664932b0166047c0b08824924f1a7435189258ece20c2487c12d0361241609580b70aad220e4418c7691f7063434b80ff133d23c61058ce088eb18dc23a4233906e3a2a10fc233043d239611988e490cb08cc43248e99182327a441c8830422300a467c8371159220e63b8883119d238e20b85c091a3067c85548cf9806081467048bb8c4e1e0cae248839106300c0fc8d2c91730c6c1dc46ff89da022e37f808a90b7433c42d899e916f10843b6488391061334725432d886e0cb2459c23f285d220e4418e86915b4bc44918f9c8cfb3e3433e95af0661220e63b82131805219e6e08be91d15217641a8e8a908308041098c22907b112442595008c53212c31447d38502034424747cd8c6a1e1a3c5c45109b650540b5823e8edb18dc8e0931300861cce2268733011a1a22363d3f106fe4de2334c78306420e7ca19810d1e82074a326c739123a18b68f78c108bcb031cab845ab818e109e3ae855926e50ee622183b9114d014621380508a77213c5db451190aa4c32035c10500d60632093c12727f9142642a9390846708cc29d820d13c112de3dd87b1009d11fe0ba85aa86cf111c33188830d4908c60bb850a8397072c09c88b106fe08c4034875883df198c07481ee84670d9c1198b2688fb1e6477f447ba81e16da160c6070af604cc11f9322846728fc284847f0a12210411985090bca2cb4160862d04020f842ef8a5e858308cc28485e5165a11ec316847d27e24de408f82c1096e142c2b0804b0cde080410b92d310a2294a23ec62d06ce4fc49bc811f058212dc285856a85834fc4a878511058206a42e642c1a6f211ec23e87c30f961b1429682c125864a3c8f9833d117518b69f893792b0655dc08f808d00ba00aa2f2c50908fe14244ea85df00fa271a288d4df08f611f49bc852d0cde4b1a285c0b3017200aa284c233165a1424a688a128a13553410a8213138112060eb83e32ae90f6645993f08467144411983d908ff22b450943db873e12221ecc66f0fde0f6c20d8ea708f611f433683d9142e0d144258a0d111e4e442ec83e113da27dc0c5815d235a46cc26c91b887b317942ed81fd07b229841a28a6a87b31db41ec43db8fde0f6c2f285db042a07f45668adf116a294a1edc9fb042e26921eccb01116a2c8a119c5110c421f8c240847f0cd208cc1ed897f115e06dc28582170a120f644ea85d310ba18b42d989e48c5b06dc4d745098a16085c22c86690a220f6c119819303ae556428489cf07d61b1c42e85d910cd142e310847f09021f8c334851107b625fc45781b7046619341a695590a122b4c5298cc90fa50f6e119866f0c420f6c1a681d7025e100c3fe87811ee6142c5698adf1d361764566450b87b604bc310866f03ae100c3fe87811ee608cc10b89cf1d3618b2284c9e5042e2bc21edc2330cde1934101821707b20ba44ea8b6f156a174c5b78aab0b6629421eccb1114b62c0c2d985d3160d08ce336866f0cd218843f1847b090211fc41e8233115e245c285809911a108ce11986690cde19b441e86210a121cbc3c584f9036e0f6c47188b7036e0f6c82b866f119e011c05883d90f9a297a1ecc6210cde0f643fe878116de2abc09688b891c729fc5478a4b0ba616cc54043dba74a0d34471821714e508ce334866f0cda20f4310878b0fc611ec240847f11d20264285891711e2) (ReplayFast.packedGroup 6 0x30742138c62809713b40258049267e524487393790c9113b602580491066439c10982170e4630ac62b8c39113a3182188cda70616359a17cc66300924c8c1f182f90c7a22c40088eee85f31d1c4ef9435042a2cec59e8b470523034c4db40ad8efe1e5c027409189ea0a42025d0e709ee02b4333856b0092451c42b809113d2208c25d86f70b3213b42ae804a8123199c8a38857015a560c32184290fce198c0dd856b00920be4060871d012218642bb831109da16ec0f442f98cce15ac024831d05f1166637b826d1fa613b43ed859900951926333856b063a27a432440ada1ce13dc02480ad08521dea486c90d061e350a411c0e10cce15ac18e89a12212489493d82df17591dee321958305ea519403f40ad8cce02b201fc27f007e01fa324c751134214cc93c44fd9352259219ec77b10450c5e32493e884bf0cf48af414d862e13f412f814c92cb1fa44b242ed85da08b2515c23714824d32512c577144e289403f4a27808200f42ce4a2580be018c9f94a23a15e02fc9f0818694430104ab64a19819a123a50bc40f196d2676348899c8c27184c4d44773837a4f1a09ec77302791b462ff8365277e171a165c2cb0da20b124d4c6112b4e1002404c02b045a4f0a144c28913511bde25d87c90dee20242e64a138642043cae04a119c7a20d471f4a07940e20e441d8e92941b332c1048c5e9413082c6744a079caa20d47294a058196033467c4a038aee171c03693fa940310d42178d1093f70c34655454b8c9213bc2ac854a93f3172c2e381792999274eaed87bb13a51e8e0ba86630f4527de1868dba93eb210c36b48cd808223324f9c0a90b3d27b60de8ef293d728ac5b18b49021e2eea4f4c55917e9279e41890fb0c2d27960bc816f045a4de239fc6430f761cfc1a949e39cf250ac2df49e1873e2f224efcb530bc230023a3cb510bc22ffa3a0c74107050d962ff83648e8350c47b947218e8e1d0402745358ada14c4390853493bb1f0c3e5835c93b71f5c1a887dc896f13d425b49d7886a273e21f95848e3302c44e747158e2a1c64027473f8f621f0c39f49d58afa172a4e9c57705ae12dc24f95d2939f02dc07449cd96de391239fc73f0d89272605889b4938f0e7c35349b582f226d2116c0b1045927060bc80630b9126fe71e8e3716de376a4dec3ef207a021a167c66308a24c8ca0a817f047d060e0fb8b6680930b3c0fb804903062d9a167c9bd00930124af081838092060c4d88049111e060e1678933030626fc1018bde937f060c4dec0491701060e1678933030526e603185cc936b05bc01542cf80920b3c30fc88f13610b3e167861f136a0d144018972936b012430f82cf04020d1440187119a6e20d469a42cf80921c4416789b1970207f45a7499b968e07f45bc42cf8c3e2414167899a884f10f406884269337187c1a6871117fa1c445d6861f0e220d14401899a935f05bc08f81b09337302c5df815b82b63032447c6670a25208e043840090072144a1c471184024c540248d230092187c1a2820119fa22b469b461f8092060c30f82031701187e0c18bde8b03085c68c42cf825a0b3ca8b80b1005605e426041838402085c68c80498376198c0c28823084a4c540c18451050e4c8ca0a80d50d8e03a405b903303a61c440248603059a10048f3917e8307208c2128183110a111c2c08803106611cc30f888f12e730344a7c8351815200e40183451819200e35280c7262a2eb45fa8701887e109a2c0c183088e2a4c4118885084a084c2c0883308e6187c4478669990220d463f45818426060c2c08a93068a32022c0c21303061604411461f8cc6111ca0a817f207a06ec81980871e824e042ab860306911606549931518820d2e4568c6c8307253c4cd818310662f7c10a88390dae2d4a0c1c99b129e208c98a8425030a198c0dd8973042a2cf45a38b410c3e060c06389af16a61fa422a83a7296640f45a88669167e078c7a086490ab213bc0e9834b0b021cbcae7897f123e153c3ab87008cd3115428f8b49074e19a45a84183830a2d042128663264607a440183ef02fe060c5a489a90056560c05b903316a2074c59f8783021a0c841cf9432935f10c498a85ab168d072e212863d0e22072c9894973884a198c5a1897317c6115428f93f692e72d0c4d780c7174206145e28437262a204c4b949af830a2f14331932303d2200c1f78bd9135203a4ac1903317c205a45da49a981624f0c300871082d30e840b449a5818e25ca4cdc94f15c5200e40188b092eb22b462b494f929e208a37ac97510761bd24bacbe3106a2f824b9cba117c6109c5eb496f929655dc0ba85cd09a631ac03485ff00560234388494f929655dc0ba866307ae3f0402e811f00fa00ac04687110bfe17244a4d2030b95219621289c89047208c3c7c78f17be21061078b668f1f085c1068cca8f1308245a745278a4e08cc11a873d152a1e244ec8ba310e6190ca99841d0776210434d87c10f1e502c9bb85688f1f1cf43c78c0312de096a420d3f1023e190c49b93808e7b08cc42882348dbf1004080917f0d8a1a5436f4527846608d435e954d2b7a190c39e938110ca52ec29388510f1e300c42082b904b5219611a823310a220ae32193810e7a0aeca4147b58036003c0a2414f8c86053a3c7c233046a1a1642895ba846b08d44a78c02851f4ebc15c42359292)))) (q (q (ReplayFast.packedGroup 6 0x168c4c087fa8533110432c81b70fc6206c47089910532218238fd4c90d224db2341c16d2b19042e1f2810a8cbb004c00781908ac30b5c34144fba1e23c3c3cd4391820241aa197c3e507210cae195812328350be63d1957685570a0418488d911aa074447c82ab0e3e0eb216cc435112104c6190839f1189048609081310055031663c832f18da13ec16c84cd0cb615845228b4f018a31fc42a928925ba121c2ff8c1b18e6312c05084ef0caa544c87b8c3311124c344c6891f05f231022b0c687190113ee41582d90963196c40742d985b231b2213c0cb08710b66213823305b22d3c63f84b1190213ec51f882a89f7106c2668c2710aa4e44629815d0196008c3558c41112e4c344778eb3186512c6a94882b0cbe18c43b242d9884e08cc42a8b4f18e631fc31285730fc612c464086510ac213342438c1b18960b640da80a10f06045487b8889111a224c45789291316163c27d88008ac319442b98b4f10aa20ac613841b036e11049c88c5302ba032c44f85608963109c63f8c73169e2154224865d096254a4abd8649183620ac625814301422b3c02687832a2604543608c33220e106483f87c708e5227e44f81e0884f1e7c213882ba7422d3a213c8531056109a2a7c9210a9d291631a88532511265e52489970871290e4199288920f13bc483897e811315dc318865f1226136c06a82cf01123e643674a2d85020c24ab8476d8e721db448e497d85020c2432c897c8f7340bc48e476d9d56261a197cc6d18be31e43dc8a43169e082c60d8475084a14ec620876d065e320451688ac920f193caa847b998f2290c48387ef18da317c5a7820b183629144198a2d08aa43f43dc832e948b2d3c7b38c32920f31fc31a8c3318da197c5828c810fca14ec42783e918364a2490a8c4b18ee31cc3288906948730645a7497d8eba25f2520c4ad232d1bbe33186ee920f06d49238573120d28fe32f92dc947b112c12b83c1022e56922cfc6310b3d28ee44f8560946b0f9c1468eee884f213c2134a33982a316408a8c449463109428f432f909212f43438637065d28be424955a8df71edc37d4a2d9902317c41b8c7e865f199422a87e9065d285e428848694273e746d04a0d883656d2500c5d71a4d27f620b939093eb1e643ef49df861a302a4d0c31113410cb633284551e62451a0a9c153065926a61878d8686bb0fd41f3835c906b084c5ef44238f26108a378c96505b6176c293454784262d9a276d54d0ea10b6e0258c6d1352012e16d88330a8e13b402586d70607320441c8c5e80970b6c276804b0a8e11441818885134913b6333854705b620d4378883309da439a378c8330dae1bc241ac547106a22144b24835868a0b6c10989728cd319a46b5883b1b1119a641c88351ad10b6e2a382db009619a41678b4f041a3d9c60d958318fd19a60248c3285b719a42a3804b00920d144fa8f030eae0854109914713be031c16d4901880e10145c446698ab2151c02582cf0426082402486670ad62d9cac187510a664c0401288568a8f24042a38c26860720cc18186689203080c2a38c5f0096151c0128900884f10a432193792b064fc4987842693d333d439c8d3493bf55945f0499b889651d2487cb55014e2db22a3c21503fa34640258025121d012e02583450a8d178639c862c85b70b6c4bf45478bc2266c2a38c3d04262e924cdc5e11ced151e2f0804b0092266c4d48b47185a083460b88850a8e31ba4d4c21317e9266e4cd8201042630824bec0d10df917862f0894f9882084c5d645e1809626a42f0861f110a1a9433480c70e0232022f0c04b1352273c4a78663095217824a7c8850426253c4be49cf842626c24d4c965134b306c1068b4e92fb1a944b5c0c70e012596109820916cd243e0fe8209191d2436609820d167d22c65cc8b8b171205a45c9472b887e1f943954871981624745cb48679ece33da432c0a31909210e3ae8d36862f34d448e8cf485b7247c18b42d9882a285a111c2d90446442416d91048bc332042f08e82901332ac3ae8ce885b349ec91f82d92259021e04388088bf720cc43345618fc617ea188c90d06210c5e2ac831685db109417645398ac214e241ec40d1425208e2b089e88ef70f1c4874755883e4f723a3c3cb10c91bde22187548de3281ca04443388662802324c41710790e1626e8384866f1b4c19b45ab8dba27f215ec6310579166601a897c8abb1354378424983720922294c431086a2ec2025c55d00960854294455d80960dce2ac8e3a85f310fc3ae881d0a921e74730411182223772025c373040608546138373042a085c59e8373042a085c5a38373030a012c6ce82150b321574324821716a616ac17c46ef81d25052025c18500961b5a324c833107220ec36b8c828abb06142ae459997ca0dca1d6c407075915d62048870884f4c5ca5d814486e70dcc3248c5e86e706140258373141a1b5c2138213030a15d44e78599134a0be22ccc373140d15d61098be2884f315c61c8c6118c613bc41a896b16850dce1b985750b3220cc213864983fa34622ccca3126f2026421494df261e1cbc2cc81fd0bc234522ccd56918ae30e460e8c63182213bc06894a08aeb0614506855d809613b69bc84290c864c5c98780490ddd087e2ba821e86e71f9c4218661006e1b5c518864326f24fc4ac1905513da0dca213cc571872) (q (ReplayFast.packedGroup 6 0xf3c3bf87b71e061d843af8251015a1b2c3ed491d8c42188c651486590ca322467843f5aa2e0ba4a5d946503210d563c683f4838b0d540e242c3a6460a3416148eba8ba23aa47fc3251336033c1ad43f58f2e0fd2035c06b08010fd61fa8251097921063d6825287eb1e5c3c687c3108101ae1fa806a90830944418483991fe4f920f7c28d12d1049622881251ebe08fca1781ee8fb3012c01382ad03ee273c60d89cf1d4e1a723e0ca3b0fb11c9e34a86910f811c46393874c88270db4353404b8096009c69682011805074644a87d8809720e410480271082104c10081f7087a06dc27c804b078e105c024834516ce543c096951712e602646068c0b172e1f9414081d08827236402484f90096543c388892683a32474209873903a11c4641983c72a1e3af43884927970233d444e8d34921b2e0444e8cf490832104486820117ea0ba40c1c201030524364868840924b0c2c840490d83fa08045a74841804e210469182e911b123be5c1820d19212366647820d1701210601382ad8cce144c5c041d192fe261c2d181d1063e3d54156483b8de2316a158c203056120e601387af867a1e261018767842e2e0219ecd1904022f7a158c1f7199508a627b82e923d908260138cfd04022eb208bd485011e0ac2055ca051741009e01380ab022e36346d3820908fa32aa104c20d1759045e4a780ab822e2efc0558209022e009c11488331bc60f549c742298156082408b80270452378c20c8f3d296605ac22a8665207a451c3f481bb065a4cfc200833d124d1d3e33284550fd219a60dd894b084a1b94998903d26ae26f419e81d3080220c4878917e8453045c11480ab022e4c5470388ad1bf113d6482828902c24c6a055c117177e082408b80ab045220cc01389451bc502ae3a78209004e045c3d78de313122a4c119866508aa199c42580ab097a1be47a08ee30ece1c7c27a86692b561e22334c5d30cd11ebe3a78209022e009c4398de28efb1df4198474f84121d3c08b8229088e25043d785fd26564e04a3281a9204d1ebe22394151e8206a42ab4789841a325465c889d19651d3e08b80271bce2fa46a3467d88321994abd9419109602ac33284550fd206ec75c828b0cf91ceea3787b5204d08a61068cb68413045c11482088cd332d41068bba8453009c08b8de308361aa411485268c7f1cec126d013263508a62ed8c4a8433111c4534209921a08241098b5a80cf019cab74117822e08a410c8229022e009c33284551e9e160c66542298452192408b4229822e199422a81bb228e52cc81e832d2b5e08a40c687130842439a114c2db049a439a08bc0270452045c31f86688deb0834606463f841a111ca90935915261cf431f85d317f919a61148027022e160e1068bde822f045c23e8ce912c211f4223952110662a4c39e935916ce160c31fc2711435160e2e98be9193911f699e82e92a2e23542fe8303a25e495a08bc1171996543c17488d50dea284433483031182395a181d50f0cd20ba4ae58a10822f0c0c6678b5d0b06012408b8cc7197629244ca886b08fa4bc4661447d822e32ec524899510d61d7406685d30922331423e8cc08b072fa464b43038842075c43a950f0466174c2ec807d1c5d08a63518027045220cc24380270d4608a418180270d4608a4378874f0c7e160a3a7c0270d46281c114c575142e08a22bac83518bd08a61148575182a318c5a1897516864c545f48c2a8aeb20d4114c4170e9e320460d86a9169e3a9c1198575115a08a22bacea7262a2fa42ba474f882e1bc42a38ea706ce08cc10986fd8bae2ff2354c2db06cf1904995836705e90a4e30a82928d4708343c4469d8ba631ca2f2c98d1b9629246cc458390664c5c5034407880e0c2499341298af604a4a7a45758ba630ba114c5d318d1089601d948e83d74cfca484027913e085c107802703d62e74a878b5883d7009c1078217113e11640f58b5b074e53445e18bbb0eba08a45c48049044908a641c864b08b20c2414086fd018e55dc112c5d3046907aea878242804f083c10b889f004e2e745ac88751d4e08cc2e98ba6804f085c44f8027177e083c10b88d516cd009e218820f042e227c22c822517822e245ad883b06120a040f58bc31e7a451c063848b177215d448e8027073a25fc11488c321021d5c4188485063a3f72245d4b302d6451c2d986650fd206ec320882909160a4604a86190b061a7435187af124907ae1408309178220ec14881eb17710a463258bc110761d7437e80c72aee08cc2e988291775089610b889f08b20f3c112824305d2545c99e8c870bfa3d04a8b809905d20fb422a8ba9181e2e6c33f8bf90f023e42121c2171081089644f820f042e20e4112824305224cf42fe88390842075ca8b83cf1e820fb45d48f9d0f0201f44c8874f1cb50a4610b820f10722da45ab829116c1090e43a957712d62d82112c8390c96085c107845905d22da45ab83090502090c1198f9d1322260411287810ba62d8c77f85d916bd090e2f29576822f107c1e781bb089a0c9435482431f1a045a46ac12d2a2e329c05b80b10bfa0584a6981e8918b30045248bc8915f0ba49b89516913f085410b8b4e9123085410b8b3e9003314463e87a718e91fee8ac833b067e4774aae92868fb310f49e947658642102c47c876511aa0d0a3d1c6390fb11d963f188f711f2) (ReplayFast.packedGroup 6 0x1034223862306c618e40dd804b0cce00142b685390fe2571c23582b103de07944b141efa646181ca7a95d3021a127c0e480990265004e333801d0a420f5400884471926003c025807902d6058411f828d03de4c8c04c86070a5e557418c930905f61d5c123820d003a01e40a583630c8e1694336832100262e6c3d38c248a5f0074007862329ea043418c935b08060724158c889131a292415845218c9a003a245c5a50cce3c5ca0a81e70c0e523cae995ab092e148429c8339233216bc93442c3a36e16bc972400f801e32ac5b38ce917d23282099d5ab0e2225a2091c2d916b9003e00e848b06c61694025866708a2003c64983d5002201e435e955d0026328203cc825024606c2009c6bd08a2199c0b584e5047e4c8c009860727fa15b429c8009063201e419d92a7053e494203cd173053e455a009c3191071004609984a100f215b401d920e801f00741b1804b0dbe1e44215800f0022209409183d70361004622881bb02d6058411f87770585003e025801d0f2210ac3ca84510c7206ec33380110026003c25087a30eee183c3d6874d0a5e01f42b646df803a0d8c2d2861d0d7b1af441281230af653d235ec45102d6139411f94f50c0e4c8a30ec13309421682245c04b196d101e2ec8c9884a317646d841fd8aee0be20eac40503f9007600e81d50b660e9c18484070c523a04245861d04a22f6230ec21717f9122e5f882171c6d101e00e81d50b661af219acf1d00a90c26085848a83ab0cd420381d50612187437a86df1a7e36cc7b38dbc8deb3a146bd8e6b113a36fa36fc8ad17d235c2203c6df0c3a00740ea83091282101a36fc3091d0518761848bfc866b0cd40ea830913123a0c203c2171b462fa46b04335803a0754013830918022e9c7ce899910de264445e875d087e1f945c99379013226245ec80e113420c7420383ad1f8a0cd4ae441d58612007408589cb0a4e012c33f861d0dbe1e4c37a840f03aa1dfc10b8817107629244c88981108920ee7b38d5684a33d9c128481782161d8471b479386120074025867f1d011dfe184801d0216012c33f86df1396149c5c98bf117fe26dc4bf898d03aa231237acbbb1a9637d47b38dfc8dbf30047428d7b1ece39aa33fc10b0dbd0c2600e867f0dea0c243bf85d30a4e0074abb957507c63bac2ff80c7030a2a4c4eb80270c9631ac3ce8819132226045b7804b0f26085c6d488ad137d1e4e5d7870117ed1dfe00e86f50e4655dc35e4309803a272c35e41d5a6620c242fe812b00760752372c75d1759042e664810b02d622cc0b0410b88a22094a0a811f0dca181c085467f803a1bd433f877f152655dc4e58e3f17c635ac6d58723113a395a3bfc6bd00391d8620d936a8cff1bd400e85d30a4e55dc4e581850e46009c10b8459181e2ec433f8f1d17a51b7e22881bb0fce4fc4ac1937904c210a4060828d0dbd1bd600e86410d7a55dcaba89cb2b5e0f8c17a86c580ba142a35ec5d30a4d0c26998817312990b564978a4885570a041848405073e0aac1d682d511f21e0445e8fb90d891a764258f6a8823160411a42d9999e325c5f48ca484532da45f48cac83fb0e7c16c4125931a049200ec04b03fa06d4106820f003a3cf434e822917762f645e4841113120c845ff87e31e7a2f248a380c710964f7c25e83070e861d5c40b8ba68d3b07f4106801d0b66174c601466d80962efa00ec1fd041a2ff4107820d036a012c2e98c03030a2a4c4e58bc5055a2e345da8ba10e560072326c20f0b0507f666d81fd088e2a4c2e98c93046516064c48232842b2d6c10b8cb083fb2d9c10b8cca824b3e74655404b83fa012c09282db046a1bc48738ea7042a085c326421583fa012c09282db046a1bc48738ea70b0104968738ea706661f6427b8667024a08d410a8a288c9b174c62c4215842a085c2c0c5d3169107de9928cd8809707f40fb83330c9a543c75382e90d7a19b42c080ad04121a7402540ad85d2545ca3294bb025a0f3c36580ad13591af61749517267a17f4199802708a2510234ec5d319e634a444e8b7a8cdb344c10b8b788b03193433682e92a1e07f40fb866710ae1d442b593010b0214ca326c33303fa47b401384512aea08d4181c5d900fa2d7a156c2ad16d6083c5f142ad841a085c66741fd83fa0ab420b83030d52149c75385db0d3917864c683c794920152181c96503fa2692156c1fd03ee0ab20fec417066607f49b5802685631bd46744229993a08345c941fd83fa07dc199822905d20ac4104890d1a450ac6012822983ee23620fec1fd025a4cf417485570bfa0c0c0fe81f72a1e34d20fec1fd1312339c1068c0a83fb07dc1e388ef13b21e4c42882712b8507de0ee81f703fa080c2f082b1182a08a4753877e85630ac435e81dd0bc2080c10087612a2e0264114864d17ad1d862f082031acd0ac62f082b10406394a35ec20303ee332c2f0c6490bc1002e132800a8bc3080c0ee86bd0ec208a475385e10eff0b6c59b45e18ec21af4158877f2a2e02640ee8229040608045f08bd7171a17844db477f840608045f14761840607dc66586bd840207744d881dd06661af4025807d0bb20f8235ec02503050ac610181fd03ba1af415882292a1e3a9c16d8c590ba620ea158c2b10d7b07dc10086bd16cd0c5e18b8d228d9704b421081b9064a112c42083b484a335842e98d62815b))) (q (ReplayFast.packedGroup 6 0x5fc1fd820d042a0ab40078bb504263112156c17f004e115433283fb262a01242128967055a08d428f85d3188d08560bf83fb085d083610a820f041a2ed2217c42f176a0804680442f8406085c5b8424387ca10da0bfc17f04860fec2c183fb02fe332a16dc0cb085d05fe0bf82db09e2227a279c30f19e90b6e3c4817f87f619bc279866100920b6c00784f708aa0e9ca599147207a0614287817f0a1614842bb887a8a4319bc0078a0f16862f640b48bc489e70fec27984f10ae9143e5f0821318c113ce1fd82350cde13dc00793a504bf174c12f44f188aa199419987e90cde003c4b38668893f2ff41878d7889172d3c1878c3285b719bc16d8049001d0fee24583fb10961d0ca41448b87f619bc425930d001e187a1fdc3fb090b0f4c42343fb87f60d142ed823287f70fec2428027066619f2242c61f28220fee1fd86290cde003c4d243fb90961124506866f001e0fea23fc1b70f81044e0898cda887f08041068989191d10de28582f4885f03445d7442da77a336404f8d7488574ef471d439188ae0e42088ca330222104608781131989101e2e98da280230044aac43d9908633f20d5c72d03550dce6d38e550e0238ea1b3c9d71b5610dc708432b80420caa1a1c75d1b4d0cf65098e3e806f1edc4fc803686633a1473487011b790cae1e581210ea903e621f87e501f10c0e313870e85fb0f6445a42f38306512a127c405049d0bc620d86a885bb1a5451e42d98cbe28c2160c41b06cd08261048d8a85630ccc3ec410982121df2156c1930de10a4e01e814484bb17f436841238d720022007c25d001e0d34149400f8246003c1008b968247048c007c2ad0402003a156c2ad17f9003e12e8293001e2e044398d37004a2fa467e42ad80fa003c2ef8bed0402347a149c00f0307060c46c425f97b2080468a425d84ba003c19e425d8406003c3b34251825e15dc008887e849f10bcaca422b86861e8411541db87ca076a114c5230b3906f61f194e482674bdc96485072189048e0078cf481ef05b41954047828e06f4a4e401d87860bcc22586830055004e3fd9252801f003c023914701ee4cfc01394b3002600745498f3d0096199c2b5882307aa212c36d92af048a0024272934081ef003c34e8047801e1154332801d008e0b743c74047801e0074091812f05e2556402380f682470074007847f0606104207bc5a10266093c4184013801e004c00e866703761fa43328455207a52cc0b581230af2183c1ea884b0d3a1b6c07b8f412b55004e00e800f0cca11540b8847f002505c6aac810b1e8104ce1278a0a8027003c00e82290266004c2aa8539092e1bfc24287c51e6a23d2009c1330452007400780131062155422a85390e3e3c5c76040139062115412780130a7104ce0b8800f0266012c114842b296611543f481bb0a1e3ce20b8c1330452012c215800f08aa19943f4801d0cce52cc0dd817102d6143c09187ad0802183c14680a902c212842d093e5007656aa099c229001e104400e804b0cce0944418842b08aa1fa40dd871f063a2684878825f0526185c09995af267e0cc4a4783c3072e56ac12e84f10ac10a4e0b994e284bf100414989832b5509460078831003a093c30e82f08453003c17e801c8267279c2b6926924fe16d48cc41238c72186427987a2801f003c0918a930b01048e099801d001e08d4240820d042e272c0914133826600740078235090208a41b98559041e2d82114c133003a003c11a866302ea4fec3ce85770b9212ac114864b2aee031caba89cb085a20644ca886b0aa21d742a58ba48453003c00e8c0d04520d34549820d19c508a60078235003a12041564133803a003c20886390376198c0ba85770b924fec4e987ed09e216e2053c321073e554a008c12f0c7a30a42ce87951db9003e00e8667001e0044a68834d10ae029c2b58133042e359a099c75102661594980821703df1ce47294133842e38ea053c011003a556404c94d1001e14cc5fa862d10e10046008820d0022003c3c7844719261d4441186670ad6030c29990c717ea029c5cb40118f1e111c649800f16ce33646508f6719cd003e00e8829001e083403e85d917d9003e09983d5088e324c00e800f0096199c00881ef0d4e05cc998957900f21824a4795ab0e5e33a403e82510c4208a448e4251880e102c11487ff12fe26347ce825083df009c657817300f104ce007801d0cce2d9c10b8cbb05b205cc1e1801100f1004e24b86391d360b042cd400f80fa07bc290844700263c5c0138667003a0f54008800f0c460d8c31c804b0ada14e41588133263606c4a47947c82670f54008955d0ada00240028795081a111c64985a5037605ac0b0914f0eee04cc04c825f03924f7c19d87c3255a16b494e41338c7206ec099853103ca165212fc40d0132023c0e48401067611ac95741ef801e004c013840d0a42111c78b8667003a0f540088c930c460d8c0dd804b03de4c6ca0a81b12b5e523c303860b021a01743d195ab2ba6024c440885f098a125c198853908020024ae382b108d60724245820d0bb20a745c741ef8026009c29084471e2e199c00e83d50022324c0078161093e4d6c1f5807d081a188c31c81bb0096199c2b685390fe2002415881ef03ca023429a825f22ea070c864449f8cce007429083d50022058422380131e2e009c649800f00fa) (q (ReplayFast.packedGroup 6 0xac4746800f13120804728434b9c72572c6b24201801e096c419820117d23592100c00f262a0802158c00f10e60e9c7274201915a38e2013c00f0026009c5d787cd1755009e01382410c6e004c9c987cd14f20b8c5e889df1066075460740278026090426687cd17c1004e009802719f9056e41b8d36804f009c0ad830d00260094171845903c20c7406f884301c211820f0c0710341056e0098b80804b003c6974013804e07fc5d68025004e08340ff82e30696056c0128027041a4e9422c831d134204bc4cf81ff05c61fbc2d2801303be30344be820083bf04bc0f0899e80270ccc3a8853329763d1ca32910d03be466c0c883c30076004a0f0c3c303c1056e01381ff004e0094158834b02b62eb21a5c8371819056e1588bfd02b60092158c00f05c63012118c4891a55078607b82310361009e0138cfd004e0d2c0f08025036e194c158841b069a54a46e58dbb0ae621541dd875300aa540c0ae87a70872225c44c851b10d215142db42b19b4e009e1a581e1004a009c158834d06e633d4693830b05021e0c74c8d2310aa16342ea8d1e86e70c6ca5642b19a32009e1a581e1004a1f8c0db80c9087a009c20d952910aa0eec1588055064210e444b95c90046361a013c34b0192078401287ef05c60dcc4d0831d0722556472a8d67042a1d440138e3a8723268472a8d671c8a085414087831d3238ea1b9d3a5262a39547228e3b0c4e00a21a5cb81175a06dc0f08025081e2f7c20d952910aa0eec1588c0d0dca0804140868d179d0ac697f811f23924c54058807327ad07860078d2f001e370c00781e1069a39320f0c0250482080c110800f10e610f4064865304b620cc5b7897f112a26340f085b1149a3a3a120c00f18090096012824105620b6e0ff8d348563302c120c24119fa097c1718dcb0fca10a48e0809929a2213ca6f872f1b7615cc14782b91b6e0ab62aa86250cd5097e0078dc2848310a401284590482470412f82ad10260ac4186884f29be57445cf838f01be210c3a9910e8563097c5c042ad804a090412f82e31a6d097e21491c1013253440db865303fe097c3f2884f29be1cbc14782b90aaa2ff45fa85730bd5097e9f8842923821f9c22c81b904be213c54a94df05c60e4212fc429089e3032120c00f004a085e697820d801e07fc602420180462e2a012c2010482085c1068dc9004a08041208217041a106c12f83bb1a6a1d7416d95031c5509061008217030637241008217030634d412080250402085c0c1834d0836032412f83bb1d021d74a8185f31c3d097e1008855042d090610082170306302a10bc00f04020094746800f0836204410b4221801e39ea10bc00f17562dfc42883bb00462f32100c0250402085698a89a1063a084e40980df01c20d0c8878a0516ea204c0708ba10dca5442100c0250406394c68c937929a24fc408f884f29be5744397809904022e7c9eb838f01be281403980b113420d0c88742018fca2f645eb85730c4a0ae42aa866a809345fcab14025840200944398e930092083642993af28150096007802504023954007880d271a0852100c20d042608041064215801e096c5ee421390e63a4a107c00f1d1d0836007802504062c1472a4203801e3932100c8730092060e429804b80fa4f5a024c00f10223022013c1ef1e8e4432012ce4f05c6395a007c025113e009410b820f16ce009410b866f001e080c01389671701009e0128217041e08045b380270cde009410b804b0a52003c0248c030c8e116433393a512964c540c1882301c215ac372885704424de44ca80b110d605848da85d30b5e2fc427785488403009410b820c830719bc0078025042e012c3339315104603842b586e52605009e01282170cde003c0248c030406116433384b5274a174c5bd4025804e1a8c012402783060dcc0134183804a07040c140278b06009610080250a8e306a012c027004a097a013c2010426097c3f7861f055a08cc2ed861f004e103c156844705620d2c320824110ee181c10a8c410fde08cc310866f1f3a26444c087fd0f0217642cd849718cd0d2e10a8c410cde0d2c5a7425f906a317c100c25f0402060c1b9c66f12c2003a100c25f0cde003c4b08200866305cc998824d8bfa09349c0420184260dcc100866f001e4e941988d2686e719bc00793a517fa084c198c66f001e1fbc02485d30465079e22881e7282a035406b86070bfa27ca12fc213199619bc3f7800f009208cc9d2833112ce097a198c66f001e4c545ef93a50fde01241198373019a101a109c437085e339c1098c7f0cde003c9d293150092149c72983fb087e13d406385d3009619bc198443f840234d2217c437042613dc217843f183510be27b8437085e1a1444744f7886e332c1098c5f27e24de4337800f023e13c6038822c86e7012c3378372886f2d9c6058bdf0d0a187c217c66f1006003a03cc3c302e6239403c41db80ea01ec15b95d5005504e606a942e8173112c3208257085e560405c813903b510be1e086f30ef2553a1fdc66f1266003a178c17323f90ab654982f08483111c320841b27064cac48d873a842b012c640420d809630320bfc425045a4d4a025c17f0fd219bc106804b042a06ec3328455004e52cc8a389131ede4d0c11f8049031a0f3c1aa8240842b0fec3d7420d82fe0fec337820d042a0ab400788910cde) (ReplayFast.packedGroup 6 0x33ba0efce532bc62dbc4bf898d2a3e3462008c1df00fa15a40088607114905de014817723820f944cf8013272616940ecc1d9093105de009817703070efc49b417780520784427883327260b8c6068e93023a07fc72a41738bf211ea0b8c4331a2233dc187806682772f8c68d8967021635ac7b38e3e823b2e144338d248053003c70080130ec200a2064c00f04b500a600780c9040600a4120800f002604740858820823b003c00980ed12ce01cc7b38e6e819320cc12d824080e7003c6bf4067881e118c26f85f50ec901264bf8895084d00a60078029102601243068c068093080c014801300ce012433f800f0482096c419820d09e607546864049801e004c4b3804880cf003c00982610093085c1014029801e3a34009814f041d004e014954b00263634014954b00260124266841b2a6e110c0338d0500463752024c0290c6e552c0098067009229e40398833177e2fa46a74049823a032403380490052552c009813b106e07fc5f48cec8277552c6a388c1042a376a08ec1e100510326014954b00262efa033c02905c6552c0098e06809300a4171954b00260124266841b2a6e110c0308e091a0e008c6eb406190aa0a3c0c1404980ce00a417186372a96004c02487cd14f201cc70491cd1aa10126033802905c618dcaa580130192109440a806126260474212863703721f9c42789ef29be0ad402440c98192019c01480132a96268418e8213022f07fc6824061878618dcaa581a102ee01841cb87bd022e047668381ff1bc9045e42783528193019c01482e32a96004c68481ff1bcd019e01482e32a96004c5e08bc329a21f3442793790fca2eec5b894df051e0ae404c85730e5e0ab45dc40298052097a005d33d0c060f3c096842103720c9476a83b90dee27740054029801e004c0148067019211f470040c990e60704120820f001e096c4198d2f0d4e03244cb40d3801e3a32033c02900ce034c1e782e92a2e235499e80990bfa186c08e8117027605c40b987811f8e2ea20b9c409061a05cc41b82ab04cb40bc3fe4171801e0ba41a58e508277003c5ee8c0917e62e5441b876c822f003c174950f180e39c46c095cb1d21034e009820080cf004c01482010482108417481d700ce034c076c1ff0049034e00787371a2e38e4721815d0ca615cc23f4067aa1e009a014c013078600a420d9391088625e4100812d064a3b544ee82652b0100a6007801300524cc479e80670bfa1e7499e8de1086205c2014c00f00260804210812d02760ed42118781004e03b406982e9005207fc69088cf1a6500a60078013040204ec210812d076a1e04211802701da034c99e861b05d2345c72880291c71034e0078bdd18122fec20488370c4e034c3fe40ed884204b41e183251daa06e4389951705d2045a013c00f1a62009c0764201801e38020b8c00f177a380c32880cd0eba20744ca88c710d624949788df71a9903b60078e4f2a1e3782013c1ff180d004e00980ed2726133431b8171004e29e41718073106626840f5812f1b4636fc0ea8d92804f05c4076863700264e4c0138a7905c620cc5b785e512fd05c60768637002613349c985a5040205c416a82f114f220cc4d081eb025e3a0c0ea8e2085e30b540b88013004e03b431b84cd272629e441989a106690b5600980ed099a0b540f5812f1c890b560768637002629e441981710b4a009c10084cd0cbe2dbc4bf898d1ace175416a87b31c650b5607089a1063a1fbc3a8833d113a1ce45f186e525090ac61f18eea83d718dc32f899f12564c4a0b8c01300e603b6007802701da2eac1588da505aa365c0b88dc7106e0754524830f132235044c093a516de36e20b8c00f01da0ac46d283331756009c00991470cca11543a78d4105e236e4aac817103d50bc6007830f0fc61e0c31383091b6a3a6458a83df120d0b560078013004e1fbc15880ed17563cf430642b1801e03b40138013069a111c6dc88731b8e0ac46cb94e910660b52158c331002505ce0078e732676360a033d3310bfa0f0cabc8173089a019a155c00f1c3622746ac424386160a0450c406785e20e5403383e529260bd2076c00f004e1fbc00980ed08b2090c148c60d1809090e00784311e7a52cc8a3814b018e090412d830d00aa20cc78e824f11ee230c46e89190f3a20c43ab90811cf64e946bf40ed801e009c3f78013038203b4120860d04b60d3441983310d4e083c524899113022dbc11040ed801e21cc72640278026009c0769393099a18dc3e68a7905c601cc6cd8da9106637344d081d481db003c6e18027804e004c0769393099a18dc3e68a7905c620cc729830d00e63a4c0ea8be91ab901ce43e81a1102a02c4121801b00e5090e98a8568840352cc0b58455228e1fa431b865f03723d047719559052103b600780270026080418682b101da3a441558d8105020e4432080cd091e1e743d38e27089a05cc1e182f1072a1a0c03382428723003c013801304020ac4076830d1d220aac6c095cb1ce10aae00786510fca4c549d28e711cfa15cc31292f1119213bc49083df110d03b6007801326f202649f8811f021a0c3422c825b10660e4418e80ed0a160e9c15581d517d23562155c00f1b060aac71443a780ba55e2076c00f0852190c775959701c215ac88780ed24f50e469f8811f09e24de2158c013001e0e9c7464201801e))))) (q (q (q (ReplayFast.packedGroup 6 0x149c638855505c6004c024801d177e03b43f1865b0cf220cc48080870ad20114085843317ea2f3c5c08bfd09de21c41cf8321036e1e0c4c5848911e60a5c89d410b89c239e2076c049003a302a056c00f003a3012024c01d0022149c32182e104810076009801d1ace02b407680b3003a012468c40b38022149cabb9575139656bc1f186c52381012605680110a4e0064076865b0f66278c320867910660b8c00e8049036e378c2058e530fc6395422080550642032c7228ae70f062dbc4bf8985112a26342d188d70d562934a8f8283050a05640aa836f0dce08aa00cc12f1ee615dc0eb955928020f940598019035a55243d187c7137103b600e82028093003c0248e4c815b004429380ed0cb618dc33c8833002602b400e8e531c763d9c6b340ed801e02b400e80130022149c6b28de11c7203b4721807d04a103b60078e4f0e723d8c45d40ad803a0044293864305c2080a043c0110a4e55dc1589574803b0044293801d0c6e004c04395772aea272cad783e323821b14775408780260044293801d0cb618dc33c884f106631c417181c1010e1ecc4f180ad03fe13cc0ff843305b6341469383db0d4d02b62bb8126810f004c0088527003a196c31b8679109e20cc0ff8cf51a6a3d9c69140458026004429381b91ee6075caac8383093a0faca028336803b00740ff800f0022149c2d98d2e803b0074014c00f0c19007600980110a4e0074abb80ec803b4fc408f93790d8a1c8a00cc63d025e15dcaac8a270e8226bc0d881790a15004e008852700260f544d78933120a2a4c038802b01be0a22009c0110a4e4c5400c800f0022149c0098967084a075c00e879d0f6e1cfc306800f177a2f746038c0916fe2fec41b892f1499007600780110a4e004c00e842503ae00a404380451296109498981d313920d92022c10d0c1a003c5de8bdd179a0e7c022408793ca4fc49bc85cd023e018c11640298022149c009801d12ce0a1c4a58425029e19842298f030c2627e42e58119136a00a4144401d929610943df817b003a0d9405882f48027004429380130e7e1edc98a804b003318dc63881a10032006c4a9404b801e0a42009c0110a4e25bc06f80110a4e252c2128289136a1734ab583652626018c0094045801e2ef45ee8c0718122f345fd8837060500a614384250022149c0dc84531e065174a4593b90ebe27fc17b817f059616fc3a5864109f9004e095811f010d00460098011025a009c22282e9267a0ea42ab85fd2882004c008802707521b2c2d283f50ef5009e00780112a96004c1e780290096009c99e85fd008a114499188af06aa1832022c00f00960044aa580270052004c056860c804f012c0088013008a003c02580270022004c365954b17ba2e545e6810b181220dc3dc82e917e5042e0088013015a012e007802900220f3c009954b025a06e47c4804b2a2e4cf481985fd0c02180c306828708a608e47b781b327fe0aec0d5404b801e0044aa58c04804f00a4008954b0666004c0138967008b0ba4a8b845128a64cf2014d50f0023004c014953f00220114009810b01b6378a024c84f051d0116008804b0092045c01482e3023a38140ff8e07106e011403e87a4823b00445df41178052004c23a801101b7045c5df404b8052213c02540498022378a022cd0719da3d9c68140118052004ca9f802905c618dc008804514f22e7c15c8607023a4c549d7858d024e036c02481d9106e04c2093c637025e08a4aac40498306056c024411d808a012c0144045802200a41718637002620cc427811d02164c5409d812f2ab205243c087d10362052c0b88045014e0152022c02905c60044419884f0026047408593150276075c20195590c6e04bc0a487810fa206c402f850b0af60fac0dc859d29ae19140b88045291616942918085024e052c3e787c31ca6015419087a714920994aa989930be20cec1f088690b6e133c8bd41719caa060c02a839f181a07fc0b84149a9ea168430385230ced04ee014811d262a004c085884f106600441718049027604c610a801302164c540a48130827700a417180111066213c009811d02164c540bb8049809210cc0c18c0d00aa26a41cf81ff046101260098e111cae391c5f1813b00922dba08ec3d7023905260a483c6823b00a44278833002216940ef807d0f4a084c08e817702620644086821503a906460c8899e83ab085c1cf81d50606127a10bcbc90baa2f1a098c131042b01540ff84f303a905de0bb8e52842704bcaac8191a8ca064208ec02903be213c41982e31caa004c03b811c8323267c0d894bb03210476106811d0305083632f878a823b30340ff811c83bf07840144177939a17844bf413197a204c45c140118052004400993930b4a05da0ecc2db1815056e0ad81ff1819060e60781ff1a71036e72285d51c650046014804b0052004401480130b4a036c9c981778306267c8e083e503b105264c8898116de2ff206dc02900fa216c0bb884f10660f0c009844b272618dc2d2825700e206843a88a35042e09c40ef8eeb01b60bbc1f2809107260b740a487c30f921b620efc651060a1d5c0ef8435103626444c08213080a14cc10a8c0a83bf077c1068bd50baa2f6210bc637146a27c4775948b07ca07644cf421596de1ffc3158bf0842707fc18b420d9ca6103c10688e10c4e3912106cd131ece) (q (ReplayFast.packedGroup 6 0x18cc08041059a861ce46db4101a9ba372a06bd1792376065c95840bb93d2348a035c1f7194100ce1fc80cf06b1005e1d083210f064d92007c181001e0d142668033019220cc223800f0cc6005c54982c1018a12a4442818504a2060c11581691ff2084a019c4cd0192106c00782c10d4a3bac3018017088e198ca0a903d110a061454984cd037220cc03582d101763b9c1588751016e15aca038f41267e078c91e821d218e074c03f8101012e09e4138827b09864bf496592a700124bdc01986e3071902ee0c88177113a060a05bc30b00e501ae00784cd0582221435280b700d60a9a00bc447001e198ca0a84a90d4a22141608a93099a106c00b806b054e02340e9949b28de0c6c1ee8833016f03540d9828f1ece0a5a035c03d0076155a00bc2d1001e1a9406384470cc6505425482c11526133420d81b90caa1d7499f8ee31e82024c0e982f528de180c1a4846f08e60c1c41988a3115a3fe40ea400f888e13342938011002e053403581051db23b8c33280b7052206dc0ef800f04860aaa05bc14d002e149c266817f016e0a8414c87a70eba05942eb89930472237c7538153042902de0bf814d0a4e005c26680b71066035c05d825a81af02dc419817f00d6005c29384cd17d2075c31d85d7042e3a9c06b417f899a111c0a685270022005c0828ed91dc619941074105888e0534126941481af2fa40de40bb8c76082475385d7046102de26680c880d7111c20d9395262a0534082841b088e005c05d814d00d60dfc05b406b8836111c00b80bb0a4e004498a80c5099a495c8a385fd265603fc0e082af104e20cc03580170a4e004426680d71d4e05fa0e0c41b088e005c05d814d24ae17f499580ff0c16451c1ce852700224c5406284cd0372100418f806b056a083c88882a0829b0c640a64181899a090205dc2f5017617f481e414d84320f240a6417f8bae08e20a6c8271066005c2938011099a070431481d9041e036c31d86a681af06dc15082150c7605fa00bc0d72966133420d814d262a005c9c88833041e097c0398be90481005e06b931b088e50542fe9381011a195c021841b047e005c17393ac829b035c98d8447282a17f49c0808d0cae010c20d8eeb020a08fc1438016820b1334223941508364c6c2fe8eeb270256bc035824081af149c0088447099a106c0dc817d0302250c06b9257228e17f430593812656010c11682b7011e3abc200838928de0e041c5846f08e609ec80b91010986038415a84ed0122158438284dd10a20ac40069139260e4914959920d25b5035e1de88b9099a149c0be818112861b1c06b8751056200440628105280e0902082c1a7254d035e0c0817d128613342b540bb83a60bd49f58708816f02c422389c32655005e223841b037202dc92b9415020a005c2008603265502de223841b0bfa182c3b9932a80d702ec06480b1088e02dc377873d0022106c0dc822d207a17f43058665265615aca0382cb05aa11b416d828701ae0534035882485b7111c377863e85ab20bc07082b525510b2e22386ef073a20bc31f421d85621d4493c420190660324120417180ba0234054901682b713a402094fe82b306941564155a79e0a22000c36d0ede0e6c3d5800112ee3344a40414f8b16166206dc20101b6381431a814f0f0e341206dc201029e341406d8a3f02b1036e0aa8dff1bf6036c2eb8c4a82ab055465b80db189608145df415582e208040a78d0502aa32dc26681599bc6036c6258211177d055606d8c4b0402081c0ac40db829e34141008bbf057632dc06d820b1bc5036e0aa80db1bf6053c682815b1bc62a4c6ff857304022b3c2238bbf057632dc0da86270fde1f8c32f8679057218cc2aa8df901420b2c25e8e070ca254dc20c821d0ba10b2e06387570c9e13bc87c959882b708040a78d05177e056c15dc4cd0039036e0a78d050402036c9f7414f829e32dc0f98bbe801f003c40042b5801e565a062c00f01890ac600795b2855b003c1d942ab801e30c2150c00f17990a660078baa852f003c6a04291801e30fa147c00f1b890a2600785e8850b003c2f64283801e20fa130c00f0bcd096e0078d9684a3003c7144239801e2fea118c00f1b7108ae0078e7e8453003c7434217801e353210ac00f1779084e0078e0283bf003c63e41d9801e31e20ebc00f1ab107560078d72837b003c6bb41b7801e2d320d9c00f1b6906ae0078e6e8343003c7124191801e39ca0c1c00f1d2105fe0078c0882ef003c6c14171801e0fc4700414f801e380431b81711bfe196c33c8855029d05c60b88011189505c60fc8bbe829f378c0a781fb1895055600788551c01036e0aa8d05177e036c6f1834d03e632da06dc0db02ab2efc0aa8a930902378c0adc20b196d05560078e010e7a004465b815502b321546f1415584162efa0a7c00f1c0200745df413b9e8a16bc808413181aa0ada095ce45106e3a02093c20703e2346208fc08d2b21007631b933d0039047632d87b2823318d44278674822f1fac3f6804e82170f8c15040ed801e3b2a043c0130e8e0c9c278951680d31c742b440558c6e329a024c00f19c901160348368803303b40088527015a196c31b867910660b8c00e801312022efc022801901661ecc4f18433181a01541cf832117022ff424483030c4e0c1c4d08299021a1d5c4cf81bd2625011605686370022) (ReplayFast.packedGroup 6 0x1f8c20681b5088e0c840d594ad147e54dc00b8e67083204543c18d75013e0724444888d1126235c4c583472b8a0a6c95a806080cf005c008805583e6336201fc1ab082e005c0f988831a45006608980da802f005c6058241109e090400b8c0b0c6a006453c8b80802f090400b8bdf007e20dc60695eb048200fc41982b9048200645c0801717be00fc41b8c0d10660b8c5b381b517ea1a1c601865f242a2ff42b99147018e115440587570aaa193c277851b0a9d00fe00b8bdf048200fc5b38207169e015435d8c0c80ab005c5ef803f16ce081c5a783d700aa300c0338bfd0ae6090400c8b8127262f3c31781b508121fbc328826514921e0c4c880db1302146c4d5809917ea14cc27f82370299026612080191702197c3d985d517d9019e00b8bdf007e2d9c1038b4f00e2005c5ef803f16ce081c5a783d7048200645c09393179e0154601865f02fe30345248991130226ac39788a50c6206ec03391eb282a06c41f9807d015215a40b880950a79019e00b8bdf007e2d9c1038b4f048200645c09393179e0154601865f02fe3034524899310d2237c3d386510c62052cac580db134e01f42b88bed095a16da01fc0551806005c5ef824100322e0432f8011169e019c06d85d717fa05fc60684350ca218ec5e7844d0d1240f4a0a803f10361b9406a813100761b3a01fc055180600445a7806701b6175c5fe80191702090432f817f181a18ec5e7844d05b22e5c81e801717be10d41d284090fde26444cc898110de21c41d6846317ea2eb418387b30172095c1e08785007d019e02a8c0300222d3c75386fc80ab019c06d809916ce3a9c02a862717f9026603380db048200645c08687181a005c5ef8207169e0f3caba89cb2aee0fb45d680c70caa3e745168991172e26042d487811195015603380db048200645c08687181a015409b82cf175a3e7400c8b8100ce036c1208055026e0b3c00b8bdf01321a1c6068435081226444cc898110de3f2c3ff84630f021cbc18387491341019e00c8b81030a2f3c120801717be0e7c190806717fa05a418194fb169e04345b389cb03d5019e120801717be00645c0865f242a22942bb806703962d9c1038b4f18d605d40fe87c30eb2136499b4067802e2f7c04e89a100cd027600c8b81048202244e58b67040e2d3a033cb970aee090400c8b810cbe229490a801717be06145e7839f0d0e303421a87ef0376093c03388f90f02260499b887117ea14542fd409980322e0412088b72a962f3c1d18b4e804701dc106401780462d3c00c8b81048228fc5fe8017179e061408040178132036c1208019170228fc5fe878310aa003c5b38023169e043c20a862f009a052c3f783a1002e0c8441e88d311b62374484886d0bae43dc60186d725123034319843b17ea14cc1be83790e621cd428380a5013a4c343d0858f043e2eb204cc019170205dc120402380322e0412084470046251c06d402380322e040078b67088e090442a9537147e29e420c8bfd0c662e5ca898bf4803309040908b4f0032008c5b380110962300a011c121169e090400c8099032e008c60581b70c6618c45fa8bfd2a2640dc5cb402382f2300c0908b4f0482006420e80230ed62eb2011c0190482505c6068121169e550401141b7832e05e46018121169e090400c83d529ba30340db84190d620eec5d6802380462f3a0dbc121169e090400c94dd181a06dca568307172e1f4c03041b7848204845a78019295a0f540cb817918061e743d387dd179e110c1dd83e504d60e4a0cbc01910aa09020bcc2410032196ca978019048204845a78a45181602643188bfd0c662fd4a898373172d00660ee945117be04845a780990666004c00c8b96824305e41208121181a54a40cb4121832e04846018099083606dc4199391179e0c841d091110b821b920dbc2410c762f3c0d9c41b0a11048612081fb17be215409041458aee15fc0a24121824209020cbc1f116cd05e60fd8bde8243196c0f88b9f16cd026606d81dd04820264090954b28a1048604c8bdf03f62d3a04cc24110aa105c1e4809908e611145d68649181a27f4a0581210cb64a242ff83650b921eec2708d84824304845e740998482215420b81972a420eec7318445179e30345d680990243008c6014099848221540cb952107da52b41e48417013209c41ac4099848221540cb9521088a05e41f48c0b2a962d9c3178415175a052c0ee810d024202640e481d111110266120885525121804a90844507de026422e4197848221540ee8b4f03e227f45b383f1031506463cc95b08307060c101885101a5060e42a884f1ca506061e687dc82ff212490a417790aa121a0a9c0c910660994aa987810296079a0a6c62f149209944c8878111161afc1af410982121002082c31900c2097a080c5d7180503d683e81a52155018618d831901ea04046e480610f3e33f2030cbad03e607e4655806118810406a098bad1a86040467e81f303f232ac620801109623702080c7ef175a013432f8acf001e052c0638cab040a31049988a931b3208cc08089171d6623c46db41019b961e9c48f892d0d3201f46d840f586320c6c0a681051b96112442690fd01ea1a4ca0b871f21e237246a18bad1956027c1c781f30202313c96e8cfd01b61e6c6dd8f410f0643320a6d52901c1041618c881301c1040618c831b020a))) (q (ReplayFast.packedGroup 6 0x56c2d691e30f921f1415e42d5835a475c12691db041e475425f82470012056c31c84c50b262a0c00f91810b5e08a20d6c00b00c6468c9e492031b0a476c3488027035a47543f985ce835b009c8ea80410e0e06b2168c6911b0906b6031807f285606b413f42cb927a527c12e40c98192007a160d1db0dc209ac2d3825c856f0e1c8c0406581be0374032804c80af015c1bb94ce856b14fc8ef42b18c6e00449448526855f214c9eb404b8082012a155c5ff06ca480c00f42a78cb60ae433c84e11f450a6684385af217908860f9822116f507ce0f982988547331464581ff16c50a6e32d829a85430104251829f8c62568a14ed1ff041e47da14dc5c90bfe531c94440078cb6040400380608533082c68a4297a4c2083c9354291849a4972147c1ff043d0a16911820f24410a0694b820f254109ae261828484c3130ca9d425f8986098212ec4c30965009e26a802684b7158c01342518bba009a127c5d5004d09362678026848f132c01342438992009a107c4c7004d06e626b8026817302e4107417f832606e2029c05302fd006e00d832a848336741b3423f8b7a1d12019c3eb0065056e364815a84730fa40054231946e22fa116c235282e08ca01bc00b145e1bec42480370f6e53dc944897b02ae0d9403693cb0fae171427d422789a2009a0c0c5510bee153201bc00b0cc21edc42483410d0e06044ed871d044e19d4064803704b9089e3db88490302276c38e95e90ad106063db8849044e0fb41f183cd030209dc1ac422b8bc6009a114c73d046a54cc119422196c607d45ec421f999607cc68c421d8f62275210cc2b90015085e2d785ad233908562b3800a8427465c2d89272841f46c42d892ec841b27ec665420980ba047c2b3901680ab0154090420181fe215438e81a907a60804a7389f52665080600784b10366062a0abc65b02ad07de1ec81f3101105ce05d81f300d505760078637018a07dc100940b0aaa159c0138017184e1964065820910664a2429387a7095a057444d81730871082600b800f184e032c10081f70962265c29342038abe009a100d529190107de0d98c5283cf124401341e38c66002a0efc48b18bd07662bb94f90c3106e60dc81bb00e751340398b7503e22d720ebd0db0332438a052c0e10149075602f900b114206220e9c5051471074631a800a8397033c25390530a2a4da20e0ca41004d06f62568026821f064c08741b78ade06dc848829f217d06de14e82a3240106ae3609436834302748538501215105ee246802782f6009a0cac63314f104feace813e82f7002ca05812d2a86120a0a9d3d9001504b642a800a804f009c71940ed85c6002a069c633106629e2059d3390015009e1f0800b004e034c17c81010ad202cc076402781a6116411a802701db334c105801681a72fb41088c66819317fcaeb40b790ca243c5bc40ada0e216bc834409f8d66002a03ccc71001501ce0fd820716a9012e25285c309450126080800a805319dc00540258cb6002a009c637133e4c4c80b805d1009002e00b807907ae005c00580c9109605ec01280ad032a03b2005c0130452005c008802901da0414107801304520044179802904be114400581a1002e03244198a4913222604445804908b251fc417846f01b601cc2018321013e060c87b862f0ffa08840e4833f02a500a600982290022005c064802901a621440764029841e004c114801105e6002c0d08017019220cc5248991009206d43f780290096002c0d0935b228a1064096404b802e0324419801304520044024862f082a002c0d0820f149226444c087fd0f021fbc014846908d6012c9cb80728097222c0da843b0fca0a0404f872b10c2072469e80da8027004c12f8017139600940ff8203020a111445382f28027004c063957701a20092009c013002e0c3405b82031526021c1794013841e06ac0258a93004a196400b80c91066228c179807300264cf4a8b89af0bfe17f44e0822c8097012c00b80ad2a1e03b20d5c2d1056904b606d872b00e5002e005801700f3076410282110a26012400782028017080403c8017019206ac0058027025a08d20d5c017064a06ac17980ed1e7a268c50a91cf041e091c3ce830705ca041203cc0db002e032405684591096060c10781b700920bcc03c896100e501e604f8be904be01e44ac8220836f02b400b8979002604145f48072815b02b400b41ab877a080c1e1805503b105ee0ff8202815b02b4076412d825a05ec2604197a42a050a0cac01110ea08d20bfc6e92a7905e60ca916082e32f641038b6282231c0c89e819f22a1043e08884111961006606d810f003105a680b885880031bb40004157a41619e209bce3701423312098d09d03864552093c41f06521e341ad412186863952052c11307b207ec0524113834e06748d241018bfe055a05cc5ad0b5e46f2054c3e31f5502960938cca813b4a54953850321550266300920480c30d94638403f80c2348c01f80c500cf07e400b4061802e018471d800f19b200fc10280c480c300fc06280558422005a01fc0610356015406d954b007e3362030c0170356015406d954b19b2082c71d40558356015422c8017003a082c66c4055835638ec0308a931a46196c407805480c306ac71d80611c3a4e4c69181b300ab015400b40619cda06ac0338d230f3e39d40078cd90c5e) (q (ReplayFast.packedGroup 6 0x78423a825c85471444005429180c6017ca6341d5837a49aa060c6cf00760bb406041b382ea4fca007c00b0366003a0aec0e101be0f6408980ff03a9003e151800b05220574a94800f03160c640fc83d301c20f6408942a38962002a14bc0e10ea202ec1ec904a8523002c42a82b084a707e41ec411d8fda0ff41ff83eb076e094c47f401d803a0472139c57f003d07fe0ff801683eb0eec23b8269065d025e04b801683bb268412540d1877a215420b8799064a0ec43ef827306b501ce03980c4815707740688b5903ea02aa147d155041e454a146d24f08be49d210bc2170f96084a10bd24f0b5e4652109c21704250a1e0db8d78850718dc1f983eb08e24c4a136d4630bdd06265db800a817f02fcace818884d708141088cc284cb234484441658682002a066c0cd02ca093496041ff84b600fa09cc1ff0271092691792cd00a6446a120d267041e49d2110c3e32669025604a808d0a6d07be01c849483cf4934107924e83bf09044b640578dda015a0edc2210545074e41986730eb507162e2800a834353dc0054185838a1e6a0bec7c90b8d059606692d4813b02740e981a08273359c0f7803e81a71efc1b240cd804e083c97440a78eba03340b2892303cd022612a80a701120972053c00b02ba20ac044c00b018a034c062800b0c6602240ae885514f220aa044c0170016031462f8c19287610d432f8c1b262a14ec61981df18fe2fa4620824908a2124c09c80db282a052c0448c77014e314c0be850b0d9e31cc0ed824e8113002c32f80c50492036c0c2808918a60f6c639425d9832005a12acc81001657ac062424b852e009c148424187c653ca11dca1d050623b44ad421f8cb655f2077c1f301de083616185b10b5a46ba0f9c1f30b6216b487241f3a24e16bc87441e583ca4464013912283cb083c126911c83b306f411a41c9a0de009c83a41b5835a42f410790b6835b093401390b2831f42d401390c4830706c4ad8946d0b3d05360088526824f27dc722411d83e60a8a079c28d050e02f2028c023023a26840058307057603e411a80f30d1e008c005865f023a0c1c15d89a101f208d407984551e824e4c49f83d700a209fc164881f0a190146011811d00160c1c4d082bb01f208d407983d7065a197c22a8f41269a014411d8277109204f207cd5752aee4cfcad783e307de03e4366946a81f355d41f983ef2aee05d432f805d1f8200ac080807d012a4d3415581fd008d03ce011811d00160aec0c78023023a03cc1e581271066002c9c982bb1996060c3f780f1029903ce005811d00460aec0c7800b0f9a049c4199393023a008c12082bb199606d46d38e0f1ca6036c72a832114921f8c31784150ca21e9c07c899113260994444886111be0b4c1bd833f01e5063e105820c824f1694011811d1342002c18393930f9a0f5c0d68a79057208dc0938633031e53847ee414d934208dc7078e531caa10540a641ad94f218cc15c93ef27260f5c0d6872700d204f20d6c3d714f218cc15c818f80d21f7208ed5310015008e011800a81e703c40e440e9803a002a04bc28f043e082c64740858fe6002a02dc2bd001501661eb80c4808b047402c8363012e06b404284dd23ae13a48ed86e1008a0adc004826d070e471c8f1805b04ba0ad4488891511ce33443d4887904a9016602c82db00b2064c0428041035a13741258f5901e6047402f84e5275222fca37866301d218f424d8597096e076208ec2d500b103ce04b835123c206b404284dd23ae13a48ed86e1008a09b48e3805b0595025e02c81a723a501660d6808509ba475c27491db0dc2011415b800900b2460413589352886150412e90ef0a7e016c8ef91c7131e025c1ba8c0280b306b404284dd23ae13a4022805905810216042908f008a0adc00481ad002e257c01d805d01e6149c080c08d29160b3c06e40f3811a5644112808b04661cf4375408b823a002a042d1d5008a0adc00481ad01e6140c0058c030572040408e8c7118f618dc5f8940b16c2161c3858bd723c2081c3e18c6b0189011615b81ad03ca474c02284dd23ae16b48f187cb0431011615b81e523a609b48e385a5010a063c04591d70dd201148ef408b856e00240d691d50116423c0c791d709c6150c8ed418f83ca474c15b81ad0956063a045c08b230207948e982b70b4a02141bf914304fa0dc48ed408b835a16bc8eb84e309ba4d7415b85a50115079615b85a5010a00240d681e523ae138c26e804523b647548ef81590dba150c8a1908f06fe460437f935c83cb06b42d685af23c646040f2871d21b107960d6807d0b5e460415b85a5010a0b640c5914303ca069406282dd8f66002a15bc1ad09d6138427391db23ae475415b91d302b2450c16e85ad0b5e0b648f190d923010b760d684eb23b6139c8ea84e123ae1b84a1481ad056e474c4ad93bb034e09aa15bc2dd228606b427091d7056e0b640d684e123ae09b48e3805b09d6476c370825d12062574273942923a90b662d285af05b10b760d6807d0016159c0d180c485b7068c8a142b7835a13848eb82b706c613ac8ed86e104da471c02d825d122a334443142d989ca460216ac19d23010ade2d685af056e478a0d6c00b035a475c12691db041e475425f815b0c72091c0048515098a092c7ac82d905aa08a216cc65b26d10b5616a81ad23ae09348ed820f23aa) (ReplayFast.packedGroup 6 0x27692f811f01d6446a029c07d04b613e4016807100a60274a6682be813b01f427c802d04b6014c03892c9041e5334970405380fa096c27c802d13c6018404f827300a6024c08f818f02664ef405080a3057e009ca159203259a4b2c91792d1013a09d4209929080a701f412d84f9005a088c004824900a650ac15f8267841e4b82029c4f9004e04cc97c923b2256030c02982950d15092696692cb25920afca15826d0491088e03e825b09f200b4133827105fe088c6dd817b2236497c028875284e701f40388077004a00ac4da857f129209ca04ec009059a0b2420c8279199602742d586a6857f093401392bc856716240ed42038406005a14fc1e3037e4d420d7c03f0ab6005a069c5770611018604f81ed062608640d480610f86034c14f8147835206bc012803d059e07a415495af028d034e03c8313004a06a4069821d03a2078c3a886050c06027c13882bf05661474200830f08a203e2189c3d71f820c3e04f829f82ba025a05bc29f048e02da14fd291041e4a7200ec30b0aee06a414f400b803a002a139c27300150346068800a83a7074c005430d91f6002a08cc11900150a9e153800a8097012c00542ab8556002a158c2b100150a6e14d800a8617576400540c98192002a00fc01f00150a7e14f800a85430a840054309869e002a157c2af00150c0ea92800a832b065400540f981f2002a032c0650015060e0c1800a8403080400541918322002a003c00700150c069c3800a85f747e400540e381c6002a0abc157001508b6116800a832f065c00540138026002a17bc79f00150186030800a82ef05dc00540998132002a17aca43001505260a4800a83d707ac00542f391d2002a178c47500150bbe2fd800a85db203c00542eb973e002a174c73300150b96416800a85c729e400542e18646002a16dc4db00150b6699b800a809b013400542d7a5ba002a16acacf00150b4e9f7800a8597552c00542c3aa6e002a160c9c500150af68e0800a852f4a240054283a42a002a12cd3930015094ea56800a843f47ac005421b8436002a104c99f001507e643e800a83db31ec00541e1a8e6002a0c3c80700150576a05800a827f18c4005413b8cbe002a09cc85300150476427800a821f2124005410d8cf2002a06cc6750015033e339800a818319c400540b98c6e002a05bc227251d02c648f8180814b0364005407384a20222037c22b1c89019ea6e800a8087094c00b40338016182c30186790c2a0ffc30885fb008600cc0338eeb00de0fcc34487e70fd20a5c42a87e70ea20c744d08fc30272005a037c3f30fda0ff43f587e904f20bec0378300808700cc151800b0c0600cc98982f5008602c4141861507fe184430586790bf6074c0f0806700e6002c30586030cf209e43f387e907820f343e587eb0fda1c5406f80e1052a010c06783fd07fe182c3018611058e2674392852d28de1ed41fb93ab0e7a4e6409d87e10dba02e2039c00b0c06182ca97406780660fcc052800b07e6182c30186790c2a0ffc30885fb03a600cc98982f5008602dc03981e1062a02c47a080750182019c175946e80cf002c301860b07fe1854308867903a61fa42fd8067018901ce00580b70c16180c33c83ff0c2a18441f985fb00664c4c17a8eef1dd60c74a3294bb0d12043400583f30c160ffc30a86110c0619e40e985fb0fda0ff43f4807d09c2139c13480c52b7e0c142cd87630f860c4c039410d8016182c301867907fe185430881d3006617ec06783f92a960d6c08e80c50f86061ca5c84e100e71cf40d38072816f002c30586030cf20ffc30a861103a61fac3f685fb00661c5498980cf07f209fc03e84e109ce01d405b8eef021e56fc1ad87970f86043408b410f8fda182c30186110b361f0c16b810d8b8e096439e89a10ee102de005861507fe184430586030cf217ec062803326260bd402181d3019e0ff41f987e70fd20b1c05882ed27f20a0c175946f28ce019ea5c806702b90296453800f002d01ce7ed85ad1fd500ce005860b07fe185430886030cf2074c03e800b0c160ffc30a86110c0619e42fd83f3014a02dc019803d021a507ca0a885500e5043606783f90f320d6a05fc06b040a14ca05bc3cd014b002c086861507fe184430586030cf217ec06281d3019e0ff43f587e709c2139c05b9131027e029478980bf058a002c30586030cf20844102810f03da2154658410f8016182c301867908da043c15e40bf801618541ff86110c16180c33c85fb03a613ac27080c5019e0fcc10489d10d1202fc39e81f9140102fe2e385c921b2288a052c00b0c160ffc30a86110c0619e40e984e10bf6031406783fd07e61fa416682c72b3a082413c83150d120c6c0529023043e02fa09fc7e70ea204fc102806a827f068c78f40b7801603143058603019e0ff41ff83f30fce184409f814329ce00f43928021059a11c40fc80b701763afa086c00b0c16180c33c88550c2a0ffc30885fb018a074c1f984e109ce043415e94e7007a00842388072857b002c30586030cf2184478a81a71e161f2c2e38f270b5a1cf2086c10d226227aa15dc00b000a20cc33d42b9a79653e215bd15b0b5a45520f9d165033246aa077c0ef002d062e0058425284102e611a818b042602e435681f30d6e3fa44ab8955279a1da45318b91246216c48c842b5902a002a151c00b0546)))) (q (q (ReplayFast.packedGroup 6 0x1943de813280cb03dc005810f0ad2468c0f1801704a6053403282f3026a03940f2803b04d204fc37c8057088a03cc18240658066094c02094ff0a2a02bc04981bb00c9024e129810f01260c6412981350016468c00b814d00ae042412680e103ee44d2084c0e103ee4492032c1e302760b5422381950c320194235810881ef043c2b481e30016024c12983d105e604d40968163021a27f40a48607027a03dc0fa805f03521e8c184815f12d105261f783e7058504fe1e88132826b0c6406f410f84f6094a072c1e501ca06d2049c3030117078c49d406581260b9c032400b801604b4048815c8017022c0878a9300a60f44094812d0fbe28840054129800212ac012813f0aee06840e3830b0352442a087c06902b902be03e8135027e0b2c292869f094202bc0ab810f025a0f3c4d98a1b0f32287c0c893f5036200a4138823706ba052409485710e7a453c3ce814b00be15540158969018e05bc011818312e21d5c0b9c1bd0c9e1ca40c0416f93420754070824d026220249374157827e26cc08640af84ee286a017c02f0386000c36a80ae819708e40a14055809a52cc49c8054816f064c128822b016e078c0ab80250162043409681a3033a44fc01e890b043e438c69380cb03f62f620abc2350e7a08a48d184770432131413d8046816f09440c980b7016208d41578232816f00b42b48193016e018c0ab950b044e30d20abc385033a468205fc751017e03d20aac4431ed1004e009803d1506242c10f403387d600ca0a7c0b9276d04ae0958e82828f437c0d29114825f097c9bd8260824b16bc0cc80fd029e49c208bd1b1004e46a2082c18f0372089c85b41018aaa086204fc09f029901e610c8049025a01e4062802d054204bc09f8187012d03e6101820c80f3078c0c38079043204b404b814d0111033602a8088801b04fc00682e10b5a08a2035c0bb03e201aa052d3bd002d01864d0831d0495011e0238060813715a408e899d1b0a012446680a30f9202940ae873d0136053407c8049019903e60ff81bd049e026c05180f902764cc4722826f246a1f543e480b725ca0db45e4820b197903e612781da819b028c09f89ba81370314128809b004a03340be80a28163009405840cd804a00b4058c13f1449026e39e8218812b069c044407185c6025a029c001095600940f182dd021a00744198577144e0c2c170800500e10076027812d01360072023c053041e4a4a00ec095000212ac02794c7036200f400e85cd0f921f0c00f860f055620cc0028025008e025c4e595752aee051c1f7805d020209c49a681dc812b02540ba809680a712ac1218052812b05bc02f81a9013e08242858568809f024410c401d87ae010401690532556078c03c8515004a04344198005003a013c03881b103c6009404a809b008d025601282cb0552025a038c025136a16f414f404f8082013a00ec02d03c60094004c12d02190006012800103c6043409680088003000403e8077094a128c168801c8013026c004404f82b64aac3ed4009812e01c4000870d00fa01dc01281752aea0be4abb800707c615dc08081cb25560af40a383d71f81000603e807100ee00940048001019a2a4c16781752aea55dc10e82ab07c6040406e82bd0ad2025405887bb24061c8402781dc81630334abb8077059e01c406e807d02ea0aac0048569012a1cbcaba83e302020af45498037038a0bd40fe83d7000215543ed8781002e031c07c80b10416339ca22812512fd02c672281210162394c31387f8816302c44bf40f994123952066c0cd0002002c04b40cd8002002c04dc0e9002d01860aa929e80170f5c0e2807d00e2009417682d7025a094c18d8105052e1f7413481e30f76026c1b094cd0ea2002c030924322660b7c983400b8186515400b803f277a05ec0e4800b05be425a04dc07d004a0b94549831b0ea20334030c1730a65015e3a98016809f00940f1810d04e209e47e081b302ea051c3e185cc8017009c85c4001a1e6013c000827b04a609f413b807d13c6015c16c8061035205d41af809b00162eec4f08bd88137161c11040618b9a007c3e485ff052d013e000827b04a609f403e804f004643cc927805705b20a042c381db0016021c24f8bd880af1f143e78156809f000438d8717022e09ec1298037038a09f413b807d13c600942d2819321e657348f48fd9249e013c4d0828b052a021c07c8a6308ae22a49dd82890b0a161c2c48281030a4572000c0010f8a1f3c87981568003000487992c2800301840df827b0e5e026c137827d04ee002403e8071004a16943e482b903a6015c879800080af16949479229253216ec3b780572341018638d871704de09f413b800900fa01c403b81bf00c243cc94741bf801201f4048c29703c615a2030c117004a169406787c9057227b401581bf03a615f402780910d4200068f9922d00024b12004c06103da002404c82fb007d05f610c804902f908862c4916c82ab009c9474133825a1f72051c0a303720afa051c0a3048e089c95f40a384ce4b2204ec09d041e009c8b5409da2ca09348b14053849a4a3a004c01700fa13e40168061013e096c029827b04ee02740bd800904420b24aba9591011e0b1c20c81da801301f404f806109f200b412d805304f609dc04e817b001216940c980c302460554531409d89f2027485a82c92779) (q (ReplayFast.packedGroup 6 0x72017c24b04a208d4058822b1c8a127c151802f00320272024c127002d00f640980370096095201cc251045100c60968194802b0f5c0444005800a0f4c1eb8339229e087c12e40058042009401b83d307ae0f341e08005006209e41c280b104ea018c024901706020314082950b0232053c01c803f002a02841158cdf19ba20dc09b40158456005201cc1190432031480b807f013607fc0b48123116208146504031800a026200ac171169100160488833000a15a41eb83cd0f961f4400a83d30057022400b821100dd00560f180250aee0214501829f002a08ba010c3d700421f54027402187a60082013c07b00ea00aa000c001033605e200ec6af000208ac0cf80b704f20b2400e824d050d0076865930b226e485c9418083054a039c018401180160222000c001237e004487991b2802304048dc8011042a0074005805303b1007600091bf020246e4008821509f209ec13b826f233e463c8c9820f235a4144020908d12161a048754001820246e40088215004e09348d691b30fee00041c24011820246e403491bf00e6139c27091ad23661b84038918f007200442ae91c2802304048dc807309ce46b4038918f007201a48df84e123661ad400891410b1205648d3812f0b5a1f1c8e24011803a031401e8071231e01cc08091b909c246cc27391ad00d246fc01c86e10d6a50a40b38957066624c400882610b0a175c293814280e301c40628275034e469a038c101237201cc27391ad00d246fc0c9801d00e101ce0808569237101a60808069237101c6156914080b7075c0d2819f21a9011e0108003006b09f413d821a804301cc11a400380060c1c01a801b046a1cf4119800b011210748a481ab013a066408b824d041e07ca00dc03504a2027400d80890006096401080eb01e2021c0f2808d0369008600183d7008e116c005814d04b2001c0b6805f060e2dd45ae81c3036a00ec015808d011e07944f880aa8037094401a80030112002c0a683d7000e011c22d805b10ba197401081070612076c0438b5d00e2070c00d80bd0369021e075931f03c901c65ae81151769016e00180a304a202241eb804708b6001c0a6800b00a22d740e181b50076008c0b08081134100d6001801d2a1601740f280eb002d000e125805b046a09e4023800304a2007404440038146092c02d8003013a08d412781bd257e09c414e86c30fea22ac9e8914b03dd000e038824b013a009c126800304e247ca001c24d0146016c11a824f049642ec19d80350aa622a41b19389023603ec07e811700be06ac42e8003035a00ec011802b063a020605a856880e3092c13c8061834e011a02dc24b001609e404a80468097094411a400983c60022022c04d00ad00bea3d950a803f39141038cda8023051400f400d801a1554008818703c606ba008c00d0aaa01c2006c07d001a002c0088053046a00bc8d181d5001a014c8d1824b0a2a148c0a681e307ae00741268fb7249e45547da80070262011406082ef0096016c2c8895080b70f5c00687da80973ed47db823f015e1654938833f01b501161eb800b051a332a017c3d7001a00740c9807900c100461eb800d003a00442b4927700c2093402084a524d21a4425c4011801a0074000804b0956092a006c01d00160f5c006823500a63f0425f80d3002201a4005809f24be0acc8ab401180a606ba006c0870b4a45c400e800d08ca084c3e28277008a04940e0400d8022002c04b801d07ae016c13b8045097e13e40ad85850d9201040f085a522e2061c1698161098a148c3e48081056e0034927909d036e00ba006c5850b5a003492c90a3054a00be19d802e80b7021c2d2917107ae0074005824f011649742d692650f921f14120805b15423912045c087041e16948b8801d051e0f5c0f3819304de0a1413b804506761fd445493e707560ebc1b6828d0f9249ca043c5a522e213ac04392690b5a08643e4927e810f13ac0d781e3030e01c604f808a80c3497c93b925102b2455a00ec1a9000f01f400384ab0002468a003c0070ad2014c00e814d0115001e0388193000e1f2403c80a2800f002c00380f90469007609d89390016018418e89a1003a014c11a82dd043e0174a0a83f32966096403891a3267e56bc06e8213053e1f243e58fdd0e4e541c057824480c30074029813b05ba078c10f805d282a0fbc1f189392346037405a806102160b1413b8029098a092c028801680c304ec49c800b04f209a413d801d00a608d416e81e3282a52cc0dd807100c200a4a0e91a327b6145c02380870fb61c143ba8720810f09e4138825902761f0c154801701b6021c10589c6810f002c6d38e0f014e395200ec21f027650541f1801d0172021c77540618016024a00ec21f023e01f4038800b027624e4a0a809b003a08d40308093863a09c4054406180e2026c1eb81b1043e017409d8939282a0964005810b1342018425d826304250076094801c80c3002c4d085a500c21f248b8821280c30f5c005827f094e14ac03083990fb5022e005809680e3002c158807101160862005c00b02b901960d781e30051002e03282f702720f4420e8473088a037c129800b029a0b044e884c5002e09ec03e91a301c9019603e856903c60bcc08780650016468c1298135012603cc02b81e481e7043c1e886d3025a1f7a049c31904a5019608783d101ee) (ReplayFast.packedGroup 5 0x15a2015c017040a08440164029801e005c102800102fe08440c981e305ba0434014914f0b760bbc28c8ccb001e0b74008914f0b760a7c03680010d9e00aa021c01d032600fe000825c803b005c01c8001003a022401ec00b012d007601e80c5003601f400e403d801e0b748a78175011100e600380010112001c12e8035801e507402a81128067005c729803f1ece22b46b382f11b4d00c6007855500c900b60008cca803b003c00e4025801e074408e810c8043003c02f81e30e1a186428a8028803b0ce48a781e8803705d4003401981720732008c0330575002e00580e8801310ac00b400187a6003c0968283025a551c00080c705aa015a000c00f006a04cc000801d025a1f7c00480e30022006c175800b1442006422382f708ee3d0418d80208033500c11e8a23078a03840a38017101200fc050907120ce41d4257906e8003000409682a700110006007812d0012038c17580011fea030a000c00f00220074096804d05d60004358831b01be0444515801900b6039c00b4001801e0074008812d009a00d400480e300360bac0008163005a1a6c1604001801e0024008801d00ea00d4099939b025a038c3ef8a21000211644098485045a00fc3a8823b03e60a6428380d6803b003c096803502661f7c00480e300360bac0058201028651ec0a0804d06ae238c7ee831b00f64ccc08192fb001e0804026803d025a038c175801d04664e6c022803f014a02b200ec00f01c606bca5c8057003a41ca004c153001e002200dc12d00361efc099827b04de055200dc00f002204b400d80e303c6036400591a3008e131401c401b8036003c09682eb2bba030a00dc12d2bba003c012801b002204b41758031007a1d4400e806b04c900f6007812d05d6002caa680ca8063003c012801b002204b417582e50059006600c9079033e41da017d08b0b5e4302016c2330ea2007407a80bb02a241dc0d29082804b003c0088443025a0bac00582d500620bdc0bb8473032e10641128021817e00762168016803704b400588eb0036059400e800b11d6004407080570086051a00ec31904ae077a00dc00f001628dc09682eb04620344a0f400f8276006c00580172742005c00d812d001e520a00dc0250036053409d8096803704ec12e401580f2006a002c01504320084002801507ae0f4c00e82350146010403f805f121609e41ce87cb01de085a00ec021000a00541eb80a3008201fc02f829101910056002802107ae09e41e983cd002a0944115823501620074125802f009100761eb83d3002a094411a80b1045600f413a800500420104262802d0a46242c03f94ff09f2017c14884790256))) (q (ReplayFast.packedGroup 4 0x2e4076801906d61b3c06a80cd062203840064015802e0814108826b199a3d9c6504011802e0314102821100020ad46654007802e031401a8205042200040038037059e0384066800d19961c64188400d834e4952005c0c50012002c00382cf0e320c72005c00f017200641b586cf056a073a004c467002d001e1748697031a13940c5959c8007005c002801d0002064c0288007003608d4006807d000600ec011827b02c20c7404080148007005c007800100fa0044028800d003608d4003819303760074004827b002a000c3ee87db0ad2033c28a859512a1002600b800f0f3a000403e801100a2003400d8235000e05ac0a5800b03260074018802300ee09ec18e8161002a000c4de8569004225a40f18571018e019c004812102e5002600b820b101205ca002c3d7000a0074004802903120f041e687cb004e07ac07f829305fa23f2013c00f05ba0bc416d8913061a035426980268053003c00282dd00560312004c017001e001416e80c5042200040f4941d282a24e414d80552b5e0f8c1f7823504f2009c13a808d058a00bc15e8008803b003c00e800505ba00a401680170002509c062402d802e000401e4029801e007400282dd00b2005c007801d000a0b740128001042200ac07680331ca9007601c801d008600a401581f909c2) (q (ReplayFast.packedGroup 2 0x16007810c8007005c0008003007a00fa001c0050006005c00e8001001603140038211040a07e4665400b801e003400081e305ba0434009807f2a160104044800b0f9e1684115801e801b003c02e805f03d1002e01a805f00fe01040304007801e005c01280010ad2031403d8075006a002c0038011002a) (ReplayFast.packedGroup 1 0x18833000a001c00080891276002a000c00101720022005c0b30005001e001883303c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39759 : (runProg 6 (evenMask 217) (s39759,get4 s39759 0) p39759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2583 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h68 h72 h80 h84 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3183,Z6554,(R u1 Z3 1)⟩,⟨(R u16 Z786 16),Z4083,Z7534,(R u16 Z786 16)⟩,⟨(R u93 Z1499 93),(R Z4888 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),(R (R Z5643 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z194,Z3422,Z6920,Z194⟩,⟨(R u29 Z1044 29),Z4347,Z7666,(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5053 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z5848 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3632,Z7093,(R u65 Z440 65)⟩,⟨Z1198,Z4587,Z7811,Z1198⟩,⟨Z1936,Z5236,Z1936,Z1936⟩,⟨(R u113 Z2616 113),Z6180,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z555,Z3874,Z7308,Z555⟩,⟨Z1389,(R (R (R Z4780 u56 56) u72 72) u120 120),Z1389,Z1389⟩,⟨(R u109 Z2128 109),Z5501,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,Z6402,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3245,Z6600,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4136,Z7568,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),Z4928,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2332 45),(R (R Z5689 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z262,Z3472,Z6979,Z262⟩,⟨Z1109,Z4422,Z7702,Z1109⟩,⟨Z1756,(R (R Z5098 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z6048,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z488,Z3682,Z7137,Z488⟩,⟨(R u29 Z1255 29),Z4687,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z5280,Z1962,Z1962⟩,⟨Z2705,Z6218,Z2705,Z2705⟩⟩,⟨⟨(R u16 Z577 16),Z3935,Z7343,(R u16 Z577 16)⟩,⟨Z1416,(R Z4815 u72 72),Z1416,Z1416⟩,⟨(R Z2186 u108 108),Z5533,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3012,Z6440,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3290 u56 56) u60 60),Z6660,(R u68 (R u65 Z65 65) 68)⟩,⟨Z926,(R (R Z4176 u56 56) u120 120),Z7611,Z926⟩,⟨(R u29 Z1569 29),(R (R Z4975 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2364 109),Z5732,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3533,Z7005,(R Z296 u72 72)⟩,⟨Z1140,Z4487,Z7736,Z1140⟩,⟨(R Z1817 u103 103),Z5138,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),Z6086,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z507,Z3735,Z7187,Z507⟩,⟨Z1327,(R Z4739 u72 72),Z1327,Z1327⟩,⟨(R u39 Z1984 39),Z5426,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2770,Z6262,Z2770,Z2770⟩⟩,⟨⟨Z671,(R Z4007 u72 72),Z7390,Z671⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4836 u72 72),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2233,(R (R Z5573 u56 56) u120 120),Z2233,Z2233⟩,⟨Z3051,Z6474,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3321,Z6704,(R u68 (R u65 Z117 65) 68)⟩,⟨Z980,Z4231,Z7646,Z980⟩,⟨(R u16 Z1626 16),Z5010,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2420 109),(R (R Z5779 u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3581,Z7054,(R (R Z351 u72 72) u103 103)⟩,⟨Z1169,Z4532,Z7770,Z1169⟩,⟨(R u68 Z1851 68),(R (R Z5179 u56 56) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2578 49),Z6128,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z533,Z3808,Z7247,Z533⟩,⟨Z1359,(R Z4759 u72 72),Z1359,Z1359⟩,⟨(R u39 Z2039 39),Z5457,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2831,Z6364,Z2831,Z2831⟩⟩,⟨⟨Z750,(R (R (R Z4035 u56 56) u72 72) u120 120),Z7509,Z750⟩,⟨(R u29 Z1483 29),(R Z4857 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 Z2255 44),Z5603,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3105,Z6512,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3205,Z6568,(R u1 Z11 1)⟩,⟨(R u16 Z790 16),Z4095,Z7540,(R u16 Z790 16)⟩,⟨(R u29 Z1504 29),(R Z4897 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2319 109),Z5652,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3451,Z6927,(R u1 Z206 1)⟩,⟨(R u93 Z1076 93),(R (R Z4355 u56 56) u120 120),Z7680,(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5064,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z5858 u56 56) u120 120),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3639,Z7110,(R u65 Z452 65)⟩,⟨Z1203,Z4604,Z7835,Z1203⟩,⟨Z1945,Z5246,Z1945,Z1945⟩,⟨(R (R Z2649 u56 56) u60 60),Z6188,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z560,Z3878,Z7312,Z560⟩,⟨Z1400,(R Z4800 u72 72),Z1400,Z1400⟩,⟨(R u44 Z2151 44),Z5508,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2973 124),Z6410,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3258,Z6612,(R u65 Z32 65)⟩,⟨Z883,Z4148,Z7578,Z883⟩,⟨(R u93 Z1536 93),Z4953,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2336 45),Z5701,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z268,Z3493,Z6984,Z268⟩,⟨Z1117,Z4444,Z7708,Z1117⟩,⟨Z1763,Z5109,Z1763,Z1763⟩,⟨(R u113 Z2518 113),Z6056,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z495,Z3710,Z7144,Z495⟩,⟨(R u93 Z1287 93),(R (R Z4696 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,Z5296,Z1967,Z1967⟩,⟨(R u113 Z2719 113),Z6232,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u68 Z593 68),(R Z3978 u72 72),Z7353,(R u68 Z593 68)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z4820 u72 72),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u44 Z2193 44),Z5540,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3022 u60 60),Z6449,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3296 124),Z6674,(R u65 Z69 65)⟩,⟨Z953,Z4194,Z7626,Z953⟩,⟨(R u93 Z1583 93),Z4986,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5738,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z308,Z3543,Z7013,Z308⟩,⟨Z1144,Z4506,Z7742,Z1144⟩,⟨Z1821,Z5143,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6100,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z511,Z3756,Z7207,Z511⟩,⟨Z1336,(R Z4744 u72 72),Z1336,Z1336⟩,⟨(R u39 Z1998 39),Z5433,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2780,Z6276,Z2780,Z2780⟩⟩,⟨⟨Z696,(R Z4012 u72 72),Z7490,Z696⟩,⟨(R u124 Z1452 124),(R Z4842 u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2237 u108 108),(R (R Z5582 u56 56) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3083 124),Z6480,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3333,Z6885,(R u65 Z127 65)⟩,⟨(R u84 (R u68 Z1021 68) 84),(R (R Z4240 u56 56) u120 120),Z7652,(R u84 (R u68 Z1021 68) 84)⟩,⟨Z1641,Z5022,Z1641,Z1641⟩,⟨(R u44 (R u16 Z2442 16) 44),Z5800,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨Z357,Z3587,Z7066,Z357⟩,⟨Z1180,(R (R Z4538 u56 56) u120 120),Z7782,Z1180⟩,⟨(R u68 Z1860 68),(R (R Z5189 u56 56) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u49 Z2588 49),Z6136,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z537,Z3830,Z7257,Z537⟩,⟨Z1365,(R Z4766 u72 72),Z1365,Z1365⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5462,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6370,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4051,Z7513,(R Z772 u80 80)⟩,⟨(R u93 Z1487 93),(R Z4862 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u44 Z2265 44) u60 60),Z5610,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6526,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3209,Z6580,(R u65 Z20 65)⟩,⟨(R u16 Z794 16),(R (R Z4106 u56 56) u120 120),Z7544,(R u16 Z794 16)⟩,⟨(R u29 Z1508 29),Z4904,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2323 109),Z5662,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3456,Z6950,(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),Z4378,Z7689,(R u93 Z1088 93)⟩,⟨Z1735,Z5071,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z5868,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z472,Z3647,Z7115,Z472⟩,⟨(R (R Z1224 u20 20) u56 56),Z4619,Z7847,(R (R Z1224 u20 20) u56 56)⟩,⟨Z1949,Z5257,Z1949,Z1949⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6196,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z564,Z3882,Z7322,Z564⟩,⟨Z1407,(R Z4804 u72 72),Z1407,Z1407⟩,⟨Z2170,Z5522,Z2170,Z2170⟩,⟨(R u124 Z2984 124),Z6418,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3263,Z6620,(R u1 Z41 1)⟩,⟨(R Z905 u20 20),Z4156,Z7595,(R Z905 u20 20)⟩,⟨(R u29 Z1555 29),Z4961,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),Z5711,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z281,Z3500,Z6991,Z281⟩,⟨Z1127,Z4462,Z7718,Z1127⟩,⟨(R u39 Z1783 39),Z5116,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2523 49),Z6064,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z499,Z3719,Z7150,Z499⟩,⟨Z1304,(R (R Z4718 u56 56) u120 120),Z1304,Z1304⟩,⟨Z1972,Z5305,Z1972,Z1972⟩,⟨Z2742,Z6246,Z2742,Z2742⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z3984 u72 72),Z7364,(R (R Z614 u80 80) u108 108)⟩,⟨Z1440,(R Z4825 u72 72),Z1440,Z1440⟩,⟨(R u44 Z2199 44),(R (R Z5547 u56 56) u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3028 124),Z6454,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z3303 124),Z6681,(R u1 Z99 1)⟩,⟨(R Z959 u20 20),Z4203,Z7635,(R Z959 u20 20)⟩,⟨(R u93 Z1593 93),Z4997,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2394 45),Z5746,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3548,Z7030,(R u39 Z320 39)⟩,⟨Z1148,Z4518,Z7746,Z1148⟩,⟨(R u44 Z1829 44),Z5152,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2555 113),Z6113,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z519,Z3773,Z7227,Z519⟩,⟨Z1349,(R Z4749 u72 72),Z1349,Z1349⟩,⟨(R u39 Z2002 39),Z5441,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2784 u120 120),Z6288,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z717,(R Z4016 u72 72),Z7500,Z717⟩,⟨(R u84 Z1456 84),(R Z4847 u72 72),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2241,Z5592,Z2241,Z2241⟩,⟨(R u124 Z3091 124),Z6488,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3373,Z6892,(R u84 (R u68 Z175 68) 84)⟩,⟨(R u84 (R u68 Z1027 68) 84),Z4316,Z7657,(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1654,Z5037,Z1654,Z1654⟩,⟨Z2469,Z5809,Z2469,Z2469⟩⟩,⟨⟨(R u16 Z367 16),Z3595,Z7084,(R u16 Z367 16)⟩,⟨Z1186,Z4551,Z7789,Z1186⟩,⟨(R u109 Z1905 109),Z5213,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),Z6148,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z543,Z3854,Z7266,Z543⟩,⟨Z1374,(R Z4771 u72 72),Z1374,Z1374⟩,⟨Z2083,Z5474,Z2083,Z2083⟩,⟨(R u49 Z2908 49),Z6380,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 Z778 16),Z4062,Z7521,(R u16 Z778 16)⟩,⟨(R u93 Z1491 93),(R Z4869 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),Z5615,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3169,Z6534,Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3234,Z6588,(R u65 Z24 65)⟩,⟨(R u16 Z802 16),Z4123,Z7559,(R u16 Z802 16)⟩,⟨(R u93 Z1528 93),Z4916,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2328 109),Z5671,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z247,Z3463,Z6963,Z247⟩,⟨Z1099,Z4396,Z7695,Z1099⟩,⟨Z1750,Z5092,Z1750,Z1750⟩,⟨(R u113 Z2510 113),Z6030,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z482,Z3672,Z7128,Z482⟩,⟨(R u84 Z1232 84),(R (R Z4659 u56 56) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1954,(R (R Z5264 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u124 Z2668 124),Z6204,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u44 Z569 44),Z3886,Z7335,(R u44 Z569 44)⟩,⟨Z1411,(R Z4811 u72 72),Z1411,Z1411⟩,⟨Z2182,(R (R Z5528 u56 56) u120 120),Z2182,Z2182⟩,⟨(R u124 Z2988 124),Z6430,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3274,Z6626,(R u1 Z45 1)⟩,⟨(R u84 Z921 84),Z4170,Z7604,(R u84 Z921 84)⟩,⟨(R u29 Z1565 29),Z4968,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),Z5720,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z291,Z3506,Z6997,Z291⟩,⟨Z1136,Z4472,Z7729,Z1136⟩,⟨(R Z1812 u103 103),Z5125,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2527 49),Z6078,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z503,Z3729,Z7163,Z503⟩,⟨Z1319,(R Z4734 u72 72),Z1319,Z1319⟩,⟨Z1976,Z5312,Z1976,Z1976⟩,⟨Z2754,Z6254,Z2754,Z2754⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z3994 u72 72),Z7376,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1444 84),(R Z4829 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2229,Z5567,Z2229,Z2229⟩,⟨(R u124 Z3032 124),Z6462,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3317,Z6688,(R u1 Z103 1)⟩,⟨(R u84 Z969 84),Z4215,Z7641,(R u84 Z969 84)⟩,⟨Z1606,Z5005,Z1606,Z1606⟩,⟨(R u45 Z2398 45),(R (R Z5770 u56 56) u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3568,Z7041,(R Z347 u72 72)⟩,⟨Z1154,Z4527,Z7758,Z1154⟩,⟨Z1845,(R (R Z5161 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2574,Z6118,Z2574,Z2574⟩⟩,⟨⟨Z529,Z3795,Z7233,Z529⟩,⟨Z1354,(R Z4754 u72 72),Z1354,Z1354⟩,⟨(R u39 Z2032 39),Z5449,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2801 39),Z6354,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4028 u72 72),Z7504,(R Z721 u80 80)⟩,⟨(R u29 Z1471 29),(R Z4852 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2247 44),Z5598,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6498,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3385,Z6906,(R u68 Z182 68)⟩,⟨(R u84 (R u68 Z1032 68) 84),Z4332,Z7662,(R u84 (R u68 Z1032 68) 84)⟩,⟨(R Z1658 u80 80),(R (R Z5047 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5841,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z376 u4 4),Z3615,Z7089,(R Z376 u4 4)⟩,⟨Z1194,Z4567,Z7804,Z1194⟩,⟨Z1924,Z5224,Z1924,Z1924⟩,⟨(R u113 Z2612 113),Z6164,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z547,Z3861,Z7278,Z547⟩,⟨Z1381,(R Z4775 u72 72),Z1381,Z1381⟩,⟨(R u109 Z2115 109),(R (R Z5490 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),Z6388,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z782 16),Z4078,Z7529,(R u16 Z782 16)⟩,⟨(R u93 Z1495 93),(R Z4875 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),(R (R Z5621 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3179,Z6546,Z3179,Z3179⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3195,Z6556,(R u1 Z5 1)⟩,⟨(R u16 Z787 16),Z4087,Z7535,(R u16 Z787 16)⟩,⟨Z1500,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z5646,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3427,Z6921,(R u1 Z195 1)⟩,⟨(R u29 Z1050 29),Z4348,Z7677,(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5056,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z5849 u56 56) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3633,Z7094,(R u65 Z441 65)⟩,⟨Z1199,Z4595,Z7814,Z1199⟩,⟨Z1937,Z5238,Z1937,Z1937⟩,⟨(R u113 Z2617 113),Z6182,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z556,Z3875,Z7309,Z556⟩,⟨Z1390,(R Z4782 u72 72),Z1390,Z1390⟩,⟨Z2133,Z5502,Z2133,Z2133⟩,⟨Z2965,Z6404,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3246,Z6606,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4143,Z7569,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z4931,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2333 45),(R (R Z5694 u56 56) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z263,Z3488,Z6980,Z263⟩,⟨Z1111,Z4427,Z7704,Z1111⟩,⟨Z1760,Z5100,Z1760,Z1760⟩,⟨(R u113 Z2515 113),Z6050,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z489,Z3684,Z7139,Z489⟩,⟨(R u29 Z1267 29),Z4691,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1963,(R (R Z5281 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u113 Z2708 113),Z6220,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R Z3974 u72 72),Z7345,(R u44 (R u16 Z578 16) 44)⟩,⟨Z1419,(R Z4816 u72 72),Z1419,Z1419⟩,⟨(R Z2188 u108 108),Z5535,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3016,Z6442,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3291 124),Z6664,(R u65 Z66 65)⟩,⟨Z927,Z4182,Z7618,Z927⟩,⟨(R u93 Z1580 93),Z4979,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2365 109),Z5733,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3536,Z7008,(R Z297 u72 72)⟩,⟨Z1141,(R (R Z4497 u56 56) u120 120),Z7738,Z1141⟩,⟨Z1818,Z5139,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6088,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z508,Z3738,Z7203,Z508⟩,⟨Z1329,(R Z4740 u72 72),Z1329,Z1329⟩,⟨(R u39 Z1987 39),(R (R Z5427 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2777,Z6264,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z682 16),(R Z4008 u72 72),Z7396,(R u16 Z682 16)⟩,⟨(R u124 Z1449 124),(R Z4837 u72 72),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2234,(R (R Z5577 u56 56) u120 120),Z2234,Z2234⟩,⟨(R u124 Z3079 124),Z6476,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3324,Z6708,(R u68 (R u65 Z118 65) 68)⟩,⟨Z988,Z4234,Z7649,Z988⟩,⟨Z1628,Z5011,Z1628,Z1628⟩,⟨(R u109 Z2421 109),(R (R Z5784 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3582,Z7057,(R Z352 u103 103)⟩,⟨Z1172,Z4534,Z7773,Z1172⟩,⟨(R u68 Z1854 68),Z5182,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2579 49),Z6130,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z534,Z3811,Z7248,Z534⟩,⟨Z1360,(R Z4761 u72 72),Z1360,Z1360⟩,⟨Z2043,Z5458,Z2043,Z2043⟩,⟨(R (R Z2834 u103 103) u120 120),Z6366,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z767,(R (R (R Z4036 u56 56) u72 72) u120 120),Z7510,Z767⟩,⟨(R u93 Z1484 93),(R Z4858 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2257 44),(R (R Z5604 u56 56) u120 120),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6516,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3206,Z6570,(R u1 Z12 1)⟩,⟨(R u16 Z791 16),Z4096,Z7541,(R u16 Z791 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),Z5657,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3452,Z6928,(R u1 Z207 1)⟩,⟨(R u93 Z1077 93),(R (R Z4356 u56 56) u120 120),Z7681,(R u93 Z1077 93)⟩,⟨Z1712,Z5066,Z1712,Z1712⟩,⟨(R u49 Z2496 49),(R (R Z5859 u56 56) u120 120),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z455,Z3641,Z7112,Z455⟩,⟨Z1204,(R (R Z4607 u56 56) u120 120),Z7836,Z1204⟩,⟨Z1946,Z5247,Z1946,Z1946⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6192,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z561,Z3879,Z7314,Z561⟩,⟨Z1402,(R Z4801 u72 72),Z1402,Z1402⟩,⟨(R u44 Z2152 44),Z5516,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2975 124),Z6412,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3259,Z6614,(R u65 Z34 65)⟩,⟨Z900,Z4150,Z7587,Z900⟩,⟨Z1552,Z4955,Z1552,Z1552⟩,⟨(R u45 Z2337 45),(R (R Z5703 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z269,Z3495,Z6987,Z269⟩,⟨Z1119,Z4447,Z7709,Z1119⟩,⟨Z1765,(R (R Z5111 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z6058,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z496,Z3713,Z7146,Z496⟩,⟨(R u93 Z1292 93),(R (R Z4714 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,Z5297,Z1968,Z1968⟩,⟨(R u113 Z2720 113),Z6240,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z594,(R Z3980 u72 72),Z7356,Z594⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z4821 u72 72),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2196 44),Z5541,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z3023 u60 60),Z6450,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z3297 124),Z6676,(R u65 Z70 65)⟩,⟨Z954,Z4195,Z7631,Z954⟩,⟨(R u93 Z1590 93),(R (R Z4987 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),(R (R Z5739 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u39 Z309 39),Z3545,Z7026,(R u39 Z309 39)⟩,⟨Z1145,Z4510,Z7743,Z1145⟩,⟨(R u44 Z1823 44),(R (R Z5144 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2552 113),Z6102,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z512,Z3763,Z7213,Z512⟩,⟨Z1341,(R Z4745 u72 72),Z1341,Z1341⟩,⟨(R u39 Z1999 39),Z5436,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2781 u120 120),Z6280,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z714,(R Z4013 u72 72),Z7492,Z714⟩,⟨(R u84 Z1453 84),(R Z4843 u72 72),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2238 u108 108),(R (R Z5583 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3085 124),Z6482,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3335,Z6887,(R u65 Z128 65)⟩,⟨(R u84 Z1022 84),Z4251,Z7654,(R u84 Z1022 84)⟩,⟨Z1647,Z5024,Z1647,Z1647⟩,⟨(R u44 Z2452 44),Z5801,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R u16 Z361 16),Z3589,Z7067,(R u16 Z361 16)⟩,⟨Z1181,(R (R Z4539 u56 56) u120 120),Z7784,Z1181⟩,⟨(R u68 Z1863 68),Z5208,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u49 Z2589 49),Z6138,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z539,Z3843,Z7259,Z539⟩,⟨Z1368,(R Z4767 u72 72),Z1368,Z1368⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5463,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6371,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4052,Z7514,(R Z773 u80 80)⟩,⟨(R u93 Z1488 93),(R Z4863 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u44 Z2266 44) u60 60),Z5611,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6528,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,Z6582,(R u65 Z21 65)⟩,⟨(R u16 Z795 16),(R (R Z4107 u56 56) u120 120),Z7545,(R u16 Z795 16)⟩,⟨(R u29 Z1509 29),Z4908,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2324 109),Z5666,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3458,Z6951,(R u65 Z232 65)⟩,⟨Z1091,Z4386,Z7691,Z1091⟩,⟨Z1736,Z5088,Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R (R Z5871 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z475,Z3649,Z7116,Z475⟩,⟨(R (R Z1226 u20 20) u56 56),Z4651,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1950,Z5259,Z1950,Z1950⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6198,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z565,Z3883,Z7331,Z565⟩,⟨Z1408,(R Z4806 u72 72),Z1408,Z1408⟩,⟨Z2171,Z5525,Z2171,Z2171⟩,⟨(R u124 Z2985 124),Z6420,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3264,Z6622,(R u1 Z42 1)⟩,⟨(R Z906 u20 20),Z4163,Z7596,(R Z906 u20 20)⟩,⟨(R u29 Z1556 29),(R (R Z4962 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2357 109),(R (R Z5713 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z282,Z3501,Z6992,Z282⟩,⟨Z1128,Z4466,Z7723,Z1128⟩,⟨Z1789,Z5118,Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6066,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z500,Z3721,Z7158,Z500⟩,⟨Z1307,(R (R Z4719 u56 56) u120 120),Z1307,Z1307⟩,⟨Z1973,Z5306,Z1973,Z1973⟩,⟨Z2743,Z6248,Z2743,Z2743⟩⟩,⟨⟨Z618,(R Z3990 u72 72),Z7369,Z618⟩,⟨(R u84 Z1441 84),(R Z4826 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2205,Z5552,Z2205,Z2205⟩,⟨(R u124 Z3029 124),Z6456,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3306,Z6682,(R u1 Z100 1)⟩,⟨(R Z960 u20 20),Z4211,Z7638,(R Z960 u20 20)⟩,⟨(R u93 Z1594 93),(R (R Z4998 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2395 45),(R (R Z5748 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z321,Z3563,Z7035,Z321⟩,⟨Z1149,Z4519,Z7747,Z1149⟩,⟨Z1830,(R (R Z5153 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2556 113),Z6114,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z522,Z3774,Z7228,Z522⟩,⟨Z1351,(R Z4750 u72 72),Z1351,Z1351⟩,⟨(R u39 Z2003 39),Z5443,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2785,Z6292,Z2785,Z2785⟩⟩,⟨⟨(R Z718 u80 80),(R Z4022 u72 72),Z7501,(R Z718 u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z4848 u72 72),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u44 Z2243 44),Z5593,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3093 124),Z6490,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3375,Z6893,(R u68 Z176 68)⟩,⟨(R u84 Z1028 84),Z4327,Z7658,(R u84 Z1028 84)⟩,⟨(R Z1655 u80 80),(R (R Z5038 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2475,Z5810,Z2475,Z2475⟩⟩,⟨⟨(R u16 Z368 16),Z3596,Z7085,(R u16 Z368 16)⟩,⟨Z1190,Z4554,Z7790,Z1190⟩,⟨(R u109 Z1906 109),Z5215,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),Z6150,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z544,Z3855,Z7267,Z544⟩,⟨Z1375,(R Z4772 u72 72),Z1375,Z1375⟩,⟨(R u45 Z2084 45),Z5476,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6382,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z779 16),Z4063,Z7522,(R u16 Z779 16)⟩,⟨(R u93 Z1492 93),(R Z4871 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),Z5616,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3170,Z6536,Z3170,Z3170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3235,Z6592,(R u65 Z25 65)⟩,⟨(R u16 Z803 16),Z4124,Z7560,(R u16 Z803 16)⟩,⟨(R u93 Z1529 93),(R (R Z4917 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2329,Z5675,Z2329,Z2329⟩⟩,⟨⟨Z255,Z3464,Z6970,Z255⟩,⟨Z1102,(R (R Z4406 u56 56) u120 120),Z7696,Z1102⟩,⟨Z1752,Z5093,Z1752,Z1752⟩,⟨(R u113 Z2511 113),Z6034,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z483,Z3675,Z7129,Z483⟩,⟨(R u84 Z1238 84),Z4671,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1956,Z5267,Z1956,Z1956⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6212,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u16 Z571 16),Z3887,Z7338,(R u16 Z571 16)⟩,⟨Z1412,(R Z4812 u72 72),Z1412,Z1412⟩,⟨(R Z2183 u108 108),Z5530,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,Z6432,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3280,Z6628,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u84 Z922 84),Z4172,Z7606,(R u84 Z922 84)⟩,⟨(R u29 Z1566 29),Z4969,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),(R (R Z5721 u56 56) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z293,Z3527,Z7001,Z293⟩,⟨Z1137,Z4474,Z7731,Z1137⟩,⟨(R Z1813 u103 103),Z5127,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),Z6080,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z504,Z3730,Z7165,Z504⟩,⟨Z1321,(R Z4736 u72 72),Z1321,Z1321⟩,⟨(R u39 Z1978 39),Z5418,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R Z2757 u56 56),Z6256,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z3996 u72 72),Z7383,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1445,(R Z4831 u72 72),Z1445,Z1445⟩,⟨Z2230,(R (R Z5568 u56 56) u120 120),Z2230,Z2230⟩,⟨(R u124 Z3033 124),Z6464,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3318,Z6692,(R u1 Z104 1)⟩,⟨(R u84 Z970 84),Z4219,Z7642,(R u84 Z970 84)⟩,⟨(R u16 Z1623 16),Z5006,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2409 109),Z5772,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3569,Z7042,(R (R Z348 u72 72) u103 103)⟩,⟨Z1155,Z4528,Z7759,Z1155⟩,⟨Z1847,(R (R Z5174 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2575,Z6120,Z2575,Z2575⟩⟩,⟨⟨Z530,Z3797,Z7236,Z530⟩,⟨Z1355,(R Z4755 u72 72),Z1355,Z1355⟩,⟨(R u39 Z2034 39),(R (R Z5450 u56 56) u120 120),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2805,Z6356,Z2805,Z2805⟩⟩,⟨⟨Z722,(R Z4030 u72 72),Z7506,Z722⟩,⟨(R u29 Z1472 29),(R Z4853 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u44 Z2249 44),Z5599,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6500,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3395,Z6909,(R u84 (R u68 Z183 68) 84)⟩,⟨(R u84 (R u68 Z1034 68) 84),Z4334,Z7663,(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5049,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2485 u80 80),(R (R Z5843 u56 56) u120 120),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z406,Z3617,Z7090,Z406⟩,⟨Z1195,(R (R Z4575 u56 56) u120 120),Z7805,Z1195⟩,⟨Z1930,Z5230,Z1930,Z1930⟩,⟨(R u113 Z2613 113),Z6168,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z548,Z3866,Z7281,Z548⟩,⟨Z1382,(R Z4777 u72 72),Z1382,Z1382⟩,⟨(R u109 Z2116 109),Z5493,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),Z6392,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z783 16),Z4079,Z7530,(R u16 Z783 16)⟩,⟨(R u93 Z1496 93),(R Z4884 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),(R (R Z5634 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3180,Z6548,Z3180,Z3180⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3198,Z6560,(R u1 Z8 1)⟩,⟨(R u16 Z788 16),Z4088,Z7537,(R u16 Z788 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z4894 u56 56) u72 72) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),(R (R Z5648 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3428,Z6924,(R u1 Z200 1)⟩,⟨(R u29 Z1051 29),Z4352,Z7678,(R u29 Z1051 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5058,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2493 49),Z5852,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3635,Z7099,(R u65 Z446 65)⟩,⟨Z1200,Z4596,Z7816,Z1200⟩,⟨Z1940,(R (R Z5243 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2626,Z6184,Z2626,Z2626⟩⟩,⟨⟨Z557,Z3876,Z7310,Z557⟩,⟨Z1394,(R Z4783 u72 72),Z1394,Z1394⟩,⟨Z2136,(R (R Z5504 u56 56) u120 120),Z2136,Z2136⟩,⟨(R Z2967 u60 60),Z6406,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3254,Z6608,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4146,Z7570,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z4932,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2334 45),(R (R Z5698 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z265,Z3489,Z6981,Z265⟩,⟨Z1114,Z4429,Z7706,Z1114⟩,⟨Z1761,Z5104,Z1761,Z1761⟩,⟨(R u113 Z2516 113),Z6052,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z491,Z3688,Z7141,Z491⟩,⟨(R u93 Z1281 93),(R (R Z4694 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1965,Z5284,Z1965,Z1965⟩,⟨(R u113 Z2713 113),Z6224,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u44 Z581 44),(R Z3975 u72 72),Z7349,(R u44 Z581 44)⟩,⟨Z1425,(R Z4817 u72 72),Z1425,Z1425⟩,⟨Z2189,Z5537,Z2189,Z2189⟩,⟨Z3017,Z6444,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3293,Z6668,(R u65 Z67 65)⟩,⟨Z934,Z4183,Z7623,Z934⟩,⟨(R u93 Z1581 93),Z4980,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,(R (R Z5734 u56 56) u120 120),Z2382,Z2382⟩⟩,⟨⟨(R Z299 u72 72),Z3538,Z7010,(R Z299 u72 72)⟩,⟨Z1142,(R (R Z4498 u56 56) u120 120),Z7739,Z1142⟩,⟨Z1819,Z5141,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6096,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z509,Z3739,Z7204,Z509⟩,⟨Z1330,(R Z4741 u72 72),Z1330,Z1330⟩,⟨(R u39 Z1989 39),Z5429,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2778,Z6272,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z683 16),(R Z4010 u72 72),Z7397,(R u16 Z683 16)⟩,⟨(R u84 Z1450 84),(R Z4838 u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2235,Z5579,Z2235,Z2235⟩,⟨(R u124 Z3080 124),Z6477,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3325,Z6712,(R u65 Z125 65)⟩,⟨(R u84 Z1016 84),(R (R Z4238 u56 56) u120 120),Z7650,(R u84 Z1016 84)⟩,⟨Z1637,Z5015,Z1637,Z1637⟩,⟨(R u109 Z2424 109),(R (R Z5785 u56 56) u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3585,Z7059,(R u16 Z355 16)⟩,⟨Z1173,Z4536,Z7774,Z1173⟩,⟨Z1856,(R (R Z5183 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2583,Z6132,Z2583,Z2583⟩⟩,⟨⟨Z535,Z3813,Z7251,Z535⟩,⟨Z1362,(R Z4763 u72 72),Z1362,Z1362⟩,⟨Z2045,Z5459,Z2045,Z2045⟩,⟨(R Z2835 u120 120),Z6368,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z768,(R Z4047 u72 72),Z7511,Z768⟩,⟨(R u93 Z1485 93),(R Z4859 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2260 44),Z5606,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6520,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3207,Z6572,(R u1 Z18 1)⟩,⟨(R u16 Z792 16),Z4099,Z7542,(R u16 Z792 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),Z5658,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3454,Z6931,(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z4362,Z7686,(R u93 Z1082 93)⟩,⟨Z1723,Z5068,Z1723,Z1723⟩,⟨(R u49 Z2499 49),(R (R Z5864 u56 56) u120 120),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z459,Z3642,Z7113,Z459⟩,⟨Z1209,(R (R Z4608 u56 56) u120 120),Z7844,Z1209⟩,⟨Z1947,Z5253,Z1947,Z1947⟩,⟨(R (R Z2651 u20 20) u56 56),Z6193,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z562,Z3880,Z7318,Z562⟩,⟨Z1403,(R Z4802 u72 72),Z1403,Z1403⟩,⟨Z2156,(R (R Z5517 u56 56) u120 120),Z2156,Z2156⟩,⟨(R u124 Z2976 124),Z6414,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨Z35,Z3260,Z6616,Z35⟩,⟨Z901,Z4151,Z7588,Z901⟩,⟨Z1553,Z4957,Z1553,Z1553⟩,⟨(R u45 Z2338 45),(R (R Z5704 u56 56) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z270,Z3496,Z6988,Z270⟩,⟨Z1120,(R (R Z4454 u56 56) u120 120),Z7710,Z1120⟩,⟨(R u39 Z1770 39),Z5113,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2521 113),Z6060,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z497,Z3716,Z7148,Z497⟩,⟨(R u93 Z1293 93),(R (R Z4715 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,(R (R Z5299 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2731,Z6242,Z2731,Z2731⟩⟩,⟨⟨(R u68 Z599 68),(R Z3982 u72 72),Z7361,(R u68 Z599 68)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R (R Z4822 u56 56) u72 72) u120 120),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2197 44),Z5544,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3024 u60 60),Z6451,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3300,Z6678,(R u65 Z71 65)⟩,⟨(R Z957 u20 20),Z4196,Z7633,(R Z957 u20 20)⟩,⟨(R u93 Z1591 93),Z4992,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),(R (R Z5743 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3546,Z7028,(R u39 Z310 39)⟩,⟨Z1146,Z4515,Z7744,Z1146⟩,⟨Z1824,Z5146,Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z6106,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z513,Z3765,Z7214,Z513⟩,⟨Z1343,(R Z4746 u72 72),Z1343,Z1343⟩,⟨(R u39 Z2000 39),Z5438,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R Z2782 u120 120),Z6284,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z715,(R Z4014 u72 72),Z7493,Z715⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z4844 u72 72),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R Z2239 u108 108),Z5586,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3087 124),Z6484,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3337,Z6889,(R u65 Z129 65)⟩,⟨(R u84 (R u68 Z1023 68) 84),Z4314,Z7655,(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1650,(R (R Z5025 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u44 (R u16 Z2453 16) 44),(R (R Z5803 u56 56) u120 120),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R u16 Z362 16),Z3591,Z7082,(R u16 Z362 16)⟩,⟨Z1183,(R (R Z4540 u56 56) u120 120),Z7785,Z1183⟩,⟨(R Z1865 u108 108),Z5209,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2590 49),Z6140,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z541,Z3847,Z7262,Z541⟩,⟨Z1369,(R Z4769 u72 72),Z1369,Z1369⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5464,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2839 u103 103),Z6372,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z774 u80 80),Z4055,Z7516,(R Z774 u80 80)⟩,⟨(R u93 Z1489 93),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u44 Z2267 44) u60 60),Z5612,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6532,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3216,Z6584,(R u65 Z22 65)⟩,⟨(R u16 Z796 16),(R (R Z4108 u56 56) u120 120),Z7553,(R u16 Z796 16)⟩,⟨(R u29 Z1510 29),Z4910,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2325 109),(R (R Z5668 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3460,Z6958,(R u65 Z233 65)⟩,⟨Z1095,Z4388,Z7692,Z1095⟩,⟨Z1737,Z5089,Z1737,Z1737⟩,⟨(R u113 Z2508 113),Z5935,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z478,Z3651,Z7124,Z478⟩,⟨(R u84 Z1228 84),Z4652,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1951,Z5261,Z1951,Z1951⟩,⟨(R u124 Z2662 124),Z6200,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z566 16),Z3884,Z7332,(R u16 Z566 16)⟩,⟨Z1409,(R Z4808 u72 72),Z1409,Z1409⟩,⟨Z2179,Z5526,Z2179,Z2179⟩,⟨(R u124 Z2986 124),Z6426,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3267,Z6624,(R u1 Z43 1)⟩,⟨(R Z907 u20 20),Z4167,Z7597,(R Z907 u20 20)⟩,⟨(R u29 Z1557 29),Z4964,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2358 109),Z5716,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z283,Z3503,Z6993,Z283⟩,⟨Z1131,Z4467,Z7725,Z1131⟩,⟨Z1799,Z5120,Z1799,Z1799⟩,⟨(R u49 Z2525 49),Z6068,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z501,Z3725,Z7159,Z501⟩,⟨Z1309,Z4731,Z1309,Z1309⟩,⟨Z1974,(R (R Z5308 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2751,Z6250,Z2751,Z2751⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z3991 u72 72),Z7373,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1442,(R Z4827 u72 72),Z1442,Z1442⟩,⟨Z2209,Z5554,Z2209,Z2209⟩,⟨(R u124 Z3030 124),Z6458,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z3309 124),Z6683,(R u1 Z101 1)⟩,⟨Z962,Z4212,Z7639,Z962⟩,⟨(R u93 Z1595 93),Z5002,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5749 u56 56) u120 120),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z340,Z3564,Z7037,Z340⟩,⟨Z1152,Z4520,Z7754,Z1152⟩,⟨(R u44 Z1832 44),Z5156,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2557 113),Z6115,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z524,Z3793,Z7229,Z524⟩,⟨Z1352,(R Z4751 u72 72),Z1352,Z1352⟩,⟨Z2030,Z5444,Z2030,Z2030⟩,⟨(R Z2786 u120 120),Z6350,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4023 u72 72),Z7502,(R Z719 u80 80)⟩,⟨(R u124 Z1458 124),(R Z4849 u72 72),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u44 Z2244 44),(R (R Z5594 u56 56) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3096 124),Z6492,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3376,Z6895,(R u84 (R u68 Z177 68) 84)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z4328,Z7659,(R u84 (R u68 Z1029 68) 84)⟩,⟨(R Z1656 u80 80),Z5042,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2482 u108 108),(R (R Z5812 u56 56) u120 120),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z369,Z3613,Z7086,Z369⟩,⟨Z1192,Z4555,Z7795,Z1192⟩,⟨(R u109 Z1917 109),(R (R Z5218 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2604 113),Z6154,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z545,Z3856,Z7269,Z545⟩,⟨Z1377,(R Z4773 u72 72),Z1377,Z1377⟩,⟨(R u45 Z2090 45),(R (R Z5477 u56 56) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2927 113),Z6384,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z780 16),Z4067,Z7523,(R u16 Z780 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),Z5618,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3171,Z6538,Z3171,Z3171⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3237,Z6596,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4132,Z7565,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1530 93),Z4926,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2330 45),(R (R Z5676 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z256,Z3465,Z6973,Z256⟩,⟨Z1107,(R (R Z4407 u56 56) u120 120),Z7697,Z1107⟩,⟨Z1753,Z5095,Z1753,Z1753⟩,⟨(R u113 Z2512 113),Z6036,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z485,Z3677,Z7131,Z485⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4678 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1957,Z5271,Z1957,Z1957⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6214,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z3889,Z7341,(R u44 (R u16 Z572 16) 44)⟩,⟨Z1413,(R Z4813 u72 72),Z1413,Z1413⟩,⟨(R Z2184 u108 108),Z5531,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2999,Z6434,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3285 u56 56) u60 60),Z6654,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u84 Z923 84),(R (R Z4174 u56 56) u120 120),Z7607,(R u84 Z923 84)⟩,⟨(R u29 Z1567 29),Z4970,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z5723,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3528,Z7003,(R Z294 u72 72)⟩,⟨Z1138,Z4475,Z7733,Z1138⟩,⟨(R Z1814 u103 103),Z5131,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2529 49),Z6082,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z505,Z3732,Z7176,Z505⟩,⟨Z1322,(R Z4737 u72 72),Z1322,Z1322⟩,⟨(R u39 Z1982 39),Z5422,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2768,Z6258,Z2768,Z2768⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z3999 u72 72),Z7386,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1446 124),(R Z4833 u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2231,Z5570,Z2231,Z2231⟩,⟨(R u124 Z3034 124),Z6470,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3319,Z6696,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u84 Z971 84),Z4220,Z7643,(R u84 Z971 84)⟩,⟨Z1624,Z5007,Z1624,Z1624⟩,⟨(R u109 Z2411 109),Z5777,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3572,Z7045,(R (R Z349 u72 72) u103 103)⟩,⟨Z1158,Z4530,Z7761,Z1158⟩,⟨(R u68 Z1848 68),Z5176,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2576 49),Z6122,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z531,Z3799,Z7239,Z531⟩,⟨Z1356,(R Z4757 u72 72),Z1356,Z1356⟩,⟨(R u39 Z2035 39),Z5452,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2807 39),Z6360,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z724,(R Z4032 u72 72),Z7507,Z724⟩,⟨(R u29 Z1477 29),(R Z4854 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2251 44),Z5601,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6502,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3413,Z6912,(R u84 (R u68 Z187 68) 84)⟩,⟨(R u84 (R u68 Z1035 68) 84),Z4336,Z7664,(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5050,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2486 u80 80) u108 108),Z5845,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z408 1),Z3619,Z7091,(R u1 Z408 1)⟩,⟨Z1196,(R (R Z4576 u56 56) u120 120),Z7809,Z1196⟩,⟨Z1931,(R (R Z5231 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u113 Z2614 113),Z6172,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z550,Z3868,Z7285,Z550⟩,⟨Z1383,(R Z4778 u72 72),Z1383,Z1383⟩,⟨(R u109 Z2121 109),(R (R Z5495 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),Z6396,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z784 16),Z4080,Z7531,(R u16 Z784 16)⟩,⟨(R u93 Z1497 93),(R (R (R Z4885 u56 56) u72 72) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z5636,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3181,Z6550,Z3181,Z3181⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3199,Z6564,(R u1 Z9 1)⟩,⟨(R u16 Z789 16),Z4094,Z7538,(R u16 Z789 16)⟩,⟨(R u29 Z1502 29),(R Z4896 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),(R (R Z5649 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3430,Z6926,(R u1 Z201 1)⟩,⟨(R u93 Z1070 93),(R (R Z4354 u56 56) u120 120),Z7679,(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5062,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2494 49),(R (R Z5853 u56 56) u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3637,Z7109,(R u65 Z447 65)⟩,⟨Z1201,Z4599,Z7833,Z1201⟩,⟨Z1943,Z5245,Z1943,Z1943⟩,⟨Z2628,Z6186,Z2628,Z2628⟩⟩,⟨⟨Z559,Z3877,Z7311,Z559⟩,⟨Z1396,(R Z4799 u72 72),Z1396,Z1396⟩,⟨(R u44 Z2150 44),(R (R Z5505 u56 56) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2970 u60 60),Z6408,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3255,Z6610,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4147,Z7577,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z4933 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),Z5700,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z267,Z3491,Z6982,Z267⟩,⟨Z1116,Z4442,Z7707,Z1116⟩,⟨Z1762,Z5108,Z1762,Z1762⟩,⟨(R u113 Z2517 113),Z6054,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z492,Z3707,Z7143,Z492⟩,⟨(R u93 Z1286 93),(R (R Z4695 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,(R (R Z5294 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u113 Z2714 113),Z6228,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z3976 u72 72),Z7352,(R u44 (R u16 Z584 16) 44)⟩,⟨(R Z1434 u20 20),(R Z4819 u72 72),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u44 Z2191 44),(R (R Z5538 u56 56) u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3018,Z6448,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3294,Z6672,(R u65 Z68 65)⟩,⟨Z936,Z4187,Z7625,Z936⟩,⟨(R u93 Z1582 93),Z4984,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),Z5737,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z300,Z3540,Z7011,Z300⟩,⟨Z1143,(R (R Z4499 u56 56) u120 120),Z7740,Z1143⟩,⟨(R u44 Z1820 44),Z5142,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2550 113),Z6098,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z510,Z3741,Z7206,Z510⟩,⟨Z1332,(R Z4742 u72 72),Z1332,Z1332⟩,⟨(R u39 Z1996 39),Z5432,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2779,Z6274,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z684 16),(R Z4011 u72 72),Z7489,(R u16 Z684 16)⟩,⟨Z1451,(R Z4839 u72 72),Z1451,Z1451⟩,⟨(R Z2236 u108 108),Z5580,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3082 124),Z6478,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3328,Z6884,(R u65 Z126 65)⟩,⟨(R u84 (R u68 Z1018 68) 84),(R (R Z4239 u56 56) u120 120),Z7651,(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1639,(R (R Z5017 u56 56) u120 120),Z1639,Z1639⟩,⟨Z2435,(R (R Z5798 u56 56) u120 120),Z2435,Z2435⟩⟩,⟨⟨Z356,Z3586,Z7060,Z356⟩,⟨Z1177,(R (R Z4537 u56 56) u120 120),Z7775,Z1177⟩,⟨(R u68 Z1857 68),(R (R Z5188 u56 56) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u49 Z2586 49),Z6134,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z536,Z3823,Z7256,Z536⟩,⟨Z1363,(R (R (R Z4764 u56 56) u72 72) u120 120),Z1363,Z1363⟩,⟨Z2067,(R (R Z5460 u56 56) u120 120),Z2067,Z2067⟩,⟨(R (R Z2836 u103 103) u120 120),Z6369,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z771 u80 80),Z4050,Z7512,(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),(R Z4861 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u44 Z2263 44) u60 60),Z5607,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6524,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3208,Z6578,(R u65 Z19 65)⟩,⟨(R u16 Z793 16),Z4102,Z7543,(R u16 Z793 16)⟩,⟨(R u29 Z1507 29),(R Z4903 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),(R (R Z5659 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3455,Z6947,(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z4367,Z7688,(R u93 Z1083 93)⟩,⟨Z1733,(R (R Z5069 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2505 49),(R (R Z5865 u56 56) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z471,Z3644,Z7114,Z471⟩,⟨Z1215,Z4615,Z7846,Z1215⟩,⟨Z1948,(R (R Z5254 u56 56) u120 120),Z1948,Z1948⟩,⟨(R (R Z2652 u20 20) u60 60),Z6194,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z563,Z3881,Z7319,Z563⟩,⟨Z1406,(R Z4803 u72 72),Z1406,Z1406⟩,⟨Z2161,Z5521,Z2161,Z2161⟩,⟨(R u124 Z2983 124),Z6416,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3261,Z6618,(R u1 Z40 1)⟩,⟨(R Z904 u20 20),Z4155,Z7589,(R Z904 u20 20)⟩,⟨(R u29 Z1554 29),Z4959,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),Z5710,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z272,Z3498,Z6989,Z272⟩,⟨Z1124,(R (R Z4455 u56 56) u120 120),Z7711,Z1124⟩,⟨(R u39 Z1782 39),Z5115,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2522,Z6062,Z2522,Z2522⟩⟩,⟨⟨Z498,Z3718,Z7149,Z498⟩,⟨(R u93 Z1299 93),(R (R Z4716 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1971,(R (R Z5303 u56 56) u120 120),Z1971,Z1971⟩,⟨Z2734,Z6244,Z2734,Z2734⟩⟩,⟨⟨(R u68 Z605 68),(R Z3983 u72 72),Z7362,(R u68 Z605 68)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z4824 u72 72),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2198 44),Z5545,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3026 124),Z6452,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3302 124),Z6680,Z88⟩,⟨(R Z958 u20 20),Z4200,Z7634,(R Z958 u20 20)⟩,⟨(R u93 Z1592 93),Z4996,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5745,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u39 Z316 39),Z3547,Z7029,(R u39 Z316 39)⟩,⟨Z1147,Z4516,Z7745,Z1147⟩,⟨(R u44 Z1826 44),Z5147,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2554 113),Z6108,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z518,Z3767,Z7219,Z518⟩,⟨Z1345,(R (R (R Z4747 u56 56) u72 72) u120 120),Z1345,Z1345⟩,⟨(R u39 Z2001 39),(R (R Z5439 u56 56) u120 120),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2783 u120 120),Z6286,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z716,(R Z4015 u72 72),Z7497,Z716⟩,⟨(R u124 Z1455 124),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2240 u108 108),Z5588,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3089 124),Z6486,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3339,Z6891,(R u65 Z130 65)⟩,⟨(R u84 (R u68 Z1025 68) 84),Z4315,Z7656,(R u84 (R u68 Z1025 68) 84)⟩,⟨(R Z1653 u80 80),Z5027,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u44 (R u16 Z2454 16) 44),(R (R Z5807 u56 56) u120 120),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨Z363,Z3594,Z7083,Z363⟩,⟨Z1184,Z4550,Z7786,Z1184⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5211,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2591 49),Z6146,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z542,Z3850,Z7264,Z542⟩,⟨Z1370,(R Z4770 u72 72),Z1370,Z1370⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5469 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u49 Z2895 49),Z6378,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z776,Z4056,Z7520,Z776⟩,⟨(R u93 Z1490 93),(R Z4867 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z5613 u56 56) u120 120),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3158,Z6533,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3233,Z6586,(R u65 Z23 65)⟩,⟨(R u16 Z797 16),Z4119,Z7556,(R u16 Z797 16)⟩,⟨(R u93 Z1527 93),Z4912,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2326 109),Z5670,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z244,Z3462,Z6961,Z244⟩,⟨Z1098,Z4395,Z7694,Z1098⟩,⟨Z1749,Z5091,Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z5938,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z481,Z3671,Z7127,Z481⟩,⟨Z1229,(R (R Z4658 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1953,Z5263,Z1953,Z1953⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6202,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z568,Z3885,Z7334,Z568⟩,⟨Z1410,(R (R (R Z4809 u56 56) u72 72) u120 120),Z1410,Z1410⟩,⟨Z2180,Z5527,Z2180,Z2180⟩,⟨(R u124 Z2987 124),Z6428,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3268,Z6625,(R u1 Z44 1)⟩,⟨(R u84 Z920 84),Z4168,Z7599,(R u84 Z920 84)⟩,⟨(R u29 Z1564 29),Z4967,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),Z5718,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z290,Z3505,Z6995,Z290⟩,⟨Z1135,Z4470,Z7726,Z1135⟩,⟨Z1800,(R (R Z5123 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2526 49),Z6070,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z502,Z3726,Z7162,Z502⟩,⟨Z1310,(R Z4733 u72 72),Z1310,Z1310⟩,⟨Z1975,(R (R Z5309 u56 56) u120 120),Z1975,Z1975⟩,⟨Z2752,Z6252,Z2752,Z2752⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z3992 u72 72),Z7375,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1443 124),(R Z4828 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2215,(R (R Z5555 u56 56) u120 120),Z2215,Z2215⟩,⟨(R u124 Z3031 124),Z6460,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3314 u120 120),Z6684,(R u1 Z102 1)⟩,⟨(R u84 Z967 84),Z4214,Z7640,(R u84 Z967 84)⟩,⟨Z1604,Z5003,Z1604,Z1604⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5752,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z343,Z3566,Z7039,Z343⟩,⟨Z1153,Z4526,Z7757,Z1153⟩,⟨(R u44 Z1835 44),Z5159,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2558 113),Z6116,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z528,Z3794,Z7230,Z528⟩,⟨Z1353,(R Z4753 u72 72),Z1353,Z1353⟩,⟨(R u39 Z2031 39),Z5447,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2787,Z6352,Z2787,Z2787⟩⟩,⟨⟨(R Z720 u80 80),(R Z4027 u72 72),Z7503,(R Z720 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z4850 u72 72),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u44 Z2246 44),Z5596,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6496,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3378,Z6901,(R u84 (R u68 Z181 68) 84)⟩,⟨(R u84 (R u68 Z1031 68) 84),Z4330,Z7661,(R u84 (R u68 Z1031 68) 84)⟩,⟨(R Z1657 u80 80),(R (R Z5043 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z5813 u56 56) u120 120),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u16 Z373 16),Z3614,Z7087,(R u16 Z373 16)⟩,⟨Z1193,Z4563,Z7803,Z1193⟩,⟨(R Z1920 u103 103),Z5221,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2605 113),Z6156,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z546,Z3857,Z7271,Z546⟩,⟨Z1380,(R Z4774 u72 72),Z1380,Z1380⟩,⟨(R u109 Z2110 109),Z5489,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),Z6386,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z781 16),Z4075,Z7525,(R u16 Z781 16)⟩,⟨(R u93 Z1494 93),(R Z4874 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2303 45),Z5620,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3174,Z6540,Z3174,Z3174⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3242,Z6598,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4134,Z7567,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z4927,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z5678,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z261,Z3467,Z6974,Z261⟩,⟨Z1108,(R (R Z4408 u56 56) u120 120),Z7699,Z1108⟩,⟨Z1755,Z5096,Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z6046,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z486,Z3680,Z7136,Z486⟩,⟨Z1254,(R (R Z4679 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1961,(R (R Z5273 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u49 Z2682 49),Z6216,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u44 Z575 44),Z3890,Z7342,(R u44 Z575 44)⟩,⟨Z1414,(R Z4814 u72 72),Z1414,Z1414⟩,⟨(R Z2185 u108 108),Z5532,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3011,Z6436,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3289 u56 56) u60 60),Z6656,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u84 Z924 84),(R (R Z4175 u56 56) u120 120),Z7608,(R u84 Z924 84)⟩,⟨(R u29 Z1568 29),Z4974,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),Z5724,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3531,Z7004,(R Z295 u72 72)⟩,⟨Z1139,Z4479,Z7735,Z1139⟩,⟨Z1815,(R (R Z5134 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2530 49),Z6084,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z506,Z3733,Z7177,Z506⟩,⟨Z1323,(R Z4738 u72 72),Z1323,Z1323⟩,⟨(R u39 Z1983 39),Z5424,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2769,Z6260,Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4006 u72 72),Z7387,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1447 84),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2232,Z5571,Z2232,Z2232⟩,⟨(R u124 Z3035 124),Z6472,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3320,Z6700,(R u68 (R u65 Z116 65) 68)⟩,⟨Z979,Z4227,Z7644,Z979⟩,⟨(R u16 Z1625 16),(R (R Z5008 u56 56) u120 120),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2412 109),Z5778,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3575,Z7049,(R (R Z350 u72 72) u103 103)⟩,⟨Z1167,Z4531,Z7767,Z1167⟩,⟨Z1850,Z5177,Z1850,Z1850⟩,⟨(R u49 Z2577 49),Z6124,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z532,Z3800,Z7240,Z532⟩,⟨Z1357,(R Z4758 u72 72),Z1357,Z1357⟩,⟨(R u39 Z2037 39),Z5454,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2828,Z6362,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z729 16),(R (R (R Z4034 u56 56) u72 72) u120 120),Z7508,(R u16 Z729 16)⟩,⟨(R u29 Z1480 29),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u44 Z2253 44),Z5602,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6504,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3417,Z6914,(R (R u68 Z189 68) u72 72)⟩,⟨(R u84 Z1037 84),Z4343,Z7665,(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5052 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2487 u80 80) u108 108),Z5846,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z3620,Z7092,(R u65 Z434 65)⟩,⟨Z1197,Z4583,Z7810,Z1197⟩,⟨Z1934,Z5235,Z1934,Z1934⟩,⟨(R u113 Z2615 113),Z6178,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z551,Z3873,Z7307,Z551⟩,⟨Z1386,(R Z4779 u72 72),Z1386,Z1386⟩,⟨(R u109 Z2122 109),(R (R Z5499 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,Z6400,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z785 16),Z4082,Z7533,(R u16 Z785 16)⟩,⟨(R u93 Z1498 93),(R Z4887 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),(R (R Z5639 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3182,Z6552,Z3182,Z3182⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39759 ok39759)
