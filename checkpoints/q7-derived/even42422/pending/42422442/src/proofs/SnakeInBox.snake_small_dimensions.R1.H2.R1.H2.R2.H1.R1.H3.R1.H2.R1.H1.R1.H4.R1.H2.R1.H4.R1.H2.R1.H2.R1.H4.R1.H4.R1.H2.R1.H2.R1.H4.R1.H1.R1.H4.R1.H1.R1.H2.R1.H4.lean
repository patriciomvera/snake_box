import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s20522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362894422) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 105565330604086) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 9076861025044543668262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3416479)) (node (node (lf 13490004101) (lf 1008918473160097808) (lf 13490004101) (lf 13490004101)) (node (lf 3825655861) (lf 139654083887216) (lf 3825655861) (lf 3825655861)) (node (lf 193520556818524) (lf 9076861052532334362712) (lf 193520556818524) (lf 193520556818524)) (lf 3260741)) (node (node (lf 5838659603) (lf 9297933719155262193694) (lf 5838659603) (lf 5838659603)) (node (lf 56630687899719) (lf 9002902895471056437256) (lf 56630687899719) (lf 56630687899719)) (lf 1908841) (lf 3506559)) (node (node (lf 1351717) (lf 8265060173910305767468) (lf 1351717) (lf 1351717)) (node (lf 1663119) (lf 6789077440436839301140) (lf 1663119) (lf 1663119)) (lf 9445818464107210014896) (lf 1008900880973979692))) (node (node (node (lf 1597579) (lf 16912449603) (lf 1597579) (lf 1597579)) (node (lf 62126769446929) (lf 112163071557696) (lf 62126769446929) (lf 62126769446929)) (node (lf 123159866687688) (lf 9002902917461288992816) (lf 123159866687688) (lf 123159866687688)) (lf 3457297)) (node (node (lf 81000834017446539126980612) (lf 6420241642551826022428) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482909) (lf 8707502788712033533960) (lf 1482909) (lf 1482909)) (lf 106994141370981130044981282) (lf 3277145)) (node (node (lf 3825393685) (lf 112160789856286) (lf 3825393685) (lf 3825393685)) (node (lf 48933166948361) (lf 6493920523659648335884) (lf 48933166948361) (lf 48933166948361)) (lf 68727060930661) (lf 112163272884240)) (node (node (lf 12416508069) (lf 7527082325669036064814) (lf 12416508069) (lf 12416508069)) (node (lf 1974497) (lf 1153018271696814102) (lf 1974497) (lf 1974497)) (lf 69826975162455) (lf 900818886352986164))) (node (node (node (lf 10000343173) (lf 1134993975837704208) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 8855401035659521736776) (lf 1482805) (lf 1482805)) (node (lf 8389402717) (lf 1153040264211398712) (lf 8389402717) (lf 8389402717)) (lf 3227941)) (node (node (lf 9961448974183116652550) (lf 7527082315773431414812) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35738356228145) (lf 6125057697579801018376) (lf 35738356228145) (lf 35738356228145)) (lf 7047258149) (lf 3178857)) (node (node (lf 1286173) (lf 7379481350381815316524) (lf 1286173) (lf 1286173)) (node (lf 13490495625) (lf 1153018271025725452) (lf 13490495625) (lf 13490495625)) (lf 1957999) (lf 878297595318222876)) (node (node (lf 15637881009) (lf 9371909855430677545006) (lf 15637881009) (lf 15637881009)) (node (lf 14832836757) (lf 7305703376888051138596) (lf 14832836757) (lf 14832836757)) (lf 1711436586065756268) (lf 13087719478))) (node (node (node (lf 2617434119) (lf 11677319184) (lf 2617434119) (lf 2617434119)) (node (lf 1098979476296204436) (lf 9372026965513663807564) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510338079) (lf 1153055658179723332) (lf 6510338079) (lf 6510338079)) (lf 3195187)) (node (node (lf 1225005488064806924) (lf 117658213859356) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 614467) (lf 8560081958509419560968) (lf 614467) (lf 614467)) (lf 7047274535) (lf 3252619)) (node (node (lf 15100797085) (lf 9297969755648862617644) (lf 15100797085) (lf 15100797085)) (node (lf 12249124504285601153092) (lf 7231916388498450808846) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16040911023) (lf 900806791725080606)) (node (node (lf 11068262641749675245580) (lf 8265060178308352278580) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 65426915254295) (lf 8707908128071660404772) (lf 65426915254295) (lf 65426915254295)) (lf 141304358904033) (lf 13423370312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033172003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071953480082833550) (lf 9298077847537477845046) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9076798002144061472918) (lf 7231952435987167510576) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3383707)) (node (node (lf 2885804043) (lf 1144026463994478608) (lf 2885804043) (lf 2885804043)) (node (lf 12953526455) (lf 1108015258624950299) (lf 12953526455) (lf 12953526455)) (node (lf 15101305049) (lf 1153056759033544792) (lf 15101305049) (lf 15101305049)) (lf 3211591)) (node (node (lf 47832447049751) (lf 7527082316872943042590) (lf 47832447049751) (lf 47832447049751)) (node (lf 12027736550504384708614) (lf 8781623031379431981064) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175145189) (lf 85766403489808)) (node (node (lf 10773348927598900822020) (lf 8855401020266358947884) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1958111) (lf 6789194534027151147028) (lf 1958111) (lf 1958111)) (lf 2007157) (lf 13087637548))) (node (node (node (lf 1089541) (lf 17047249022) (lf 1089541) (lf 1089541)) (node (lf 106114751783085) (lf 117660629778496) (lf 106114751783085) (lf 106114751783085)) (node (lf 761883) (lf 1153040263674527792) (lf 761883) (lf 761883)) (lf 3408153)) (node (node (lf 112711552835717) (lf 8855211860285916020764) (lf 112711552835717) (lf 112711552835717)) (node (lf 2072733) (lf 5534689829625983565832) (lf 2072733) (lf 2072733)) (lf 1876163) (lf 3375457)) (node (node (lf 5973155863) (lf 9371909846634584522782) (lf 5973155863) (lf 5973155863)) (node (lf 13490512069) (lf 8707538819708075819020) (lf 13490512069) (lf 13490512069)) (lf 68726792429645) (lf 131948912074768)) (node (node (lf 11879637129) (lf 7527136368864564609070) (lf 11879637129) (lf 11879637129)) (node (lf 5839151123) (lf 1153022669743390742) (lf 5839151123) (lf 5839151123)) (lf 140204310421687) (lf 963869282075697204))) (node (node (node (lf 11074117765) (lf 819749693805658128) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864357) (lf 131954818023496) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389369885) (lf 1153051259327840312) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 96217938911371) (lf 9297969746852769595420) (lf 96217938911371) (lf 96217938911371)) (node (lf 175926223028272) (lf 8707601867903835865096) (lf 175926223028272) (lf 175926223028272)) (lf 7852564549) (lf 3162479)) (node (node (lf 1279072873654468620) (lf 8855220876281263800364) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 14564270217) (lf 8560181039900245147660) (lf 14564270217) (lf 14564270217)) (lf 69826438291503) (lf 918823944650850332)) (node (node (lf 1044936280432230564) (lf 131953073193006) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 16443482309) (lf 8781442902787499622436) (lf 16443482309) (lf 16443482309)) (lf 1153060609204256988) (lf 918839888039215168))) (node (node (node (lf 10134560903) (lf 1080962874132037648) (lf 10134560903) (lf 10134560903)) (node (lf 65424767508519) (lf 123159664394326) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101321431) (lf 9002983994349209714758) (lf 15101321431) (lf 15101321431)) (lf 3359035)) (node (node (lf 82814444134824463330082835) (lf 131951865233436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1663171) (lf 1153018270757289992) (lf 1663171) (lf 1663171)) (lf 7986798631) (lf 3187075)) (node (node (lf 15033680028) (lf 7896026213243641315372) (lf 15033680028) (lf 15033680028)) (node (lf 12249124504285601103884) (lf 1153022669206519822) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 62129856946281) (lf 1080953531370700830)) (node (node (lf 97318390243469) (lf 117659824472116) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441748167) (lf 7231916401692590342182) (lf 119311441748167) (lf 119311441748167)) (lf 1157564759124345056) (lf 1008918477656555596)))) (node (node (node (node (lf 1335429) (lf 1135030262339436640) (lf 1335429) (lf 1335429)) (node (lf 26941189365777) (lf 9298167919530025418806) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510288983) (lf 7305793455477668479024) (lf 6510288983) (lf 6510288983)) (lf 3293449)) (node (node (lf 1155085) (lf 16107044880) (lf 1155085) (lf 1155085)) (node (lf 1007679) (lf 8707493781512778776584) (lf 1007679) (lf 1007679)) (node (lf 17248821465) (lf 1153055660595642472) (lf 17248821465) (lf 17248821465)) (lf 3457353)) (node (node (lf 118208171532423) (lf 100066161770526) (lf 118208171532423) (lf 118208171532423)) (node (lf 1646665) (lf 9003074032256896827400) (lf 1646665) (lf 1646665)) (lf 7449976939) (lf 94568939094032)) (node (node (lf 10847144912193109418018) (lf 123156845821996) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14966907023) (lf 7969822183543728963604) (lf 14966907023) (lf 14966907023)) (lf 16980549875) (lf 878307492130979886))) (node (node (node (lf 4630585349) (lf 918820090991050768) (lf 4630585349) (lf 4630585349)) (node (lf 12953460909) (lf 123158187999296) (lf 12953460909) (lf 12953460909)) (node (lf 1810643) (lf 1153052358302613552) (lf 1810643) (lf 1810643)) (lf 3473693)) (node (node (lf 918828891447050372) (lf 6715398554930970476572) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8523358271) (lf 7305577260705321746440) (lf 8523358271) (lf 8523358271)) (lf 1892515) (lf 3490145)) (node (node (lf 5973155849) (lf 131951999451166) (lf 5973155849) (lf 5973155849)) (node (lf 14564270279) (lf 9002749775282748817420) (lf 14564270279) (lf 14564270279)) (lf 110016382146554406048989228) (lf 138549404860432)) (node (node (lf 15637733513) (lf 9371810776238875213870) (lf 15637733513) (lf 15637733513)) (node (lf 1728659) (lf 1153049058022850582) (lf 1728659) (lf 1728659)) (lf 1144050111280365782) (lf 1135006073083625524))) (node (node (node (lf 1105927) (lf 11543085072) (lf 1105927) (lf 1105927)) (node (lf 11363716797751741530148) (lf 8855401037858544992332) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810637) (lf 1153030369411907652) (lf 1810637) (lf 1810637)) (lf 3326247)) (node (node (lf 11745353871) (lf 109961632350236) (lf 11745353871) (lf 11745353871)) (node (lf 1581233) (lf 6494001586253917896712) (lf 1581233) (lf 1581233)) (lf 16443580645) (lf 3342703)) (node (node (lf 1302559) (lf 6715425585324827770924) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 1153040261258608652) (lf 1663051) (lf 1663051)) (lf 140203907735787) (lf 10940022812)) (node (node (lf 7181017131) (lf 100067638165556) (lf 7181017131) (lf 7181017131)) (node (lf 990910679371776148) (lf 7969822192339821985828) (lf 990910679371776148) (lf 990910679371776148)) (lf 14093884496544365527102) (lf 1080969474624847936))) (node (node (node (lf 11208351879) (lf 12214255632) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669463) (lf 138552827412566) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114587351) (lf 9003074066341757288518) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 3556941843) (lf 139648446742556) (lf 3556941843) (lf 3556941843)) (node (lf 11953940561512599404548) (lf 8560117987306438590472) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15638257863) (lf 3416479)) (node (node (lf 15033958556) (lf 8855301941074556616748) (lf 15033958556) (lf 15033958556)) (node (lf 15906480325) (lf 8781623034677966864398) (lf 15906480325) (lf 15906480325)) (lf 1657386792527921200) (lf 1134996726899245086)) (node (node (lf 26941189316623) (lf 9298167918430513791028) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441649815) (lf 1153022670817132582) (lf 119311441649815) (lf 119311441649815)) (lf 1157564758318907584) (lf 1135019267223158860)))) (node (node (node (node (lf 1335431) (lf 1135039058432458864) (lf 1335431) (lf 1335431)) (node (lf 62125695688721) (lf 139650191573046) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101272279) (lf 1153029268558086192) (lf 15101272279) (lf 15101272279)) (lf 3211535)) (node (node (lf 24740957921293) (lf 17046683664) (lf 24740957921293) (lf 24740957921293)) (node (lf 1581229) (lf 6124958618387998687240) (lf 1581229) (lf 1581229)) (node (lf 827459) (lf 1153055660864077932) (lf 827459) (lf 827459)) (lf 3490125)) (node (node (lf 963870386419851410) (lf 109961766567966) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 57730333745223) (lf 1153052355618258952) (lf 57730333745223) (lf 57730333745223)) (lf 68727060930667) (lf 105564055535632)) (node (node (lf 12282355879) (lf 138550008840236) (lf 12282355879) (lf 12282355879)) (node (lf 1843405) (lf 1153049057888632852) (lf 1843405) (lf 1843405)) (lf 16443547829) (lf 1135014320159031342))) (node (node (node (lf 2483200005) (lf 810734797835190288) (lf 2483200005) (lf 2483200005)) (node (lf 3691421747) (lf 138551351017536) (lf 3691421747) (lf 3691421747)) (node (lf 1728715) (lf 1153029269094957112) (lf 1728715) (lf 1728715)) (lf 3473695)) (node (node (lf 25839664226315) (lf 8855220867485170778140) (lf 25839664226315) (lf 25839664226315)) (node (lf 4228243487) (lf 1153002877594271752) (lf 4228243487) (lf 4228243487)) (lf 8929278100447367282850) (lf 3228003)) (node (node (lf 1261056277933637640) (lf 139648580960286) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 119310502125705) (lf 7305703363693911605260) (lf 119310502125705) (lf 119310502125705)) (lf 9298240007368016167084) (lf 139646432993296)) (node (node (lf 12416491657) (lf 9298077843139431333934) (lf 12416491657) (lf 12416491657)) (node (lf 16443400389) (lf 6494001601647080685604) (lf 16443400389) (lf 16443400389)) (lf 1144050110474928310) (lf 918834390481076278))) (node (node (node (lf 4764803079) (lf 864786790262095888) (lf 4764803079) (lf 4764803079)) (node (lf 101716973625493) (lf 123158993305676) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832738461) (lf 9003074065242245660740) (lf 14832738461) (lf 14832738461)) (lf 3359023)) (node (node (lf 26939175854089) (lf 8855355975473992138780) (lf 26939175854089) (lf 26939175854089)) (node (lf 17248559289) (lf 1153012773199069192) (lf 17248559289) (lf 17248559289)) (lf 16443547845) (lf 3178869)) (node (node (lf 10671546511) (lf 7896017206044386557996) (lf 10671546511) (lf 10671546511)) (node (lf 1925323) (lf 1153003977508569102) (lf 1925323) (lf 1925323)) (lf 16175194287) (lf 1144021518205829148)) (node (node (lf 26941055082509) (lf 9298023803242437673012) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269854576788) (lf 8707755005684329529380) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 140204243271902) (lf 1135012670153392192))) (node (node (node (lf 1122313) (lf 1135012667535654928) (lf 1122313) (lf 1122313)) (node (lf 135252279746710) (lf 138553498501216) (lf 135252279746710) (lf 135252279746710)) (node (lf 17114587295) (lf 1153055658313941062) (lf 17114587295) (lf 17114587295)) (lf 3522881)) (node (node (lf 12147990677) (lf 7895981169550786134046) (lf 12147990677) (lf 12147990677)) (node (lf 13758931077) (lf 1153029265873731592) (lf 13758931077) (lf 13758931077)) (lf 16040911015) (lf 3359103)) (node (node (lf 352291) (lf 8265042159511796252716) (lf 352291) (lf 352291)) (node (lf 121509793800333) (lf 1153051256509267982) (lf 121509793800333) (lf 121509793800333)) (lf 17248952557) (lf 864785697394393132)) (node (node (lf 91276186993368266130636814) (lf 138550545711156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 135804116164759) (lf 8781623047872106397734) (lf 135804116164759) (lf 135804116164759)) (lf 3227907) (lf 1080981565829988387))))) (node (node (node (node (node (lf 90119) (lf 1135024764781297750) (lf 90119) (lf 90119)) (node (lf 96768768655502) (lf 109963377180726) (lf 96768768655502) (lf 96768768655502)) (node (lf 8191327264458147414166) (lf 1153051258119880742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3482023)) (node (node (lf 109960357789828) (lf 1080976068271767568) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362543159) (lf 9372081028500401651824) (lf 4362543159) (lf 4362543159)) (node (lf 193520556818520) (lf 1153051261475323992) (lf 193520556818520) (lf 193520556818520)) (lf 3293509)) (node (node (lf 3691241495) (lf 9371720695450234617886) (lf 3691241495) (lf 3691241495)) (node (lf 12027736550504451858498) (lf 9076689871766028861448) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1621357445551800420) (lf 3539327)) (node (node (lf 29140078338053) (lf 112161729380396) (lf 29140078338053) (lf 29140078338053)) (node (lf 1827015) (lf 7969669061156398088212) (lf 1827015) (lf 1827015)) (lf 1990771) (lf 1008913530458210348))) (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (node (lf 11216124826914795126800) (lf 9298077853035035983936) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 778333) (lf 9076689893756261417008) (lf 778333) (lf 778333)) (lf 3490065)) (node (node (lf 112710479093899) (lf 6641602571436743295004) (lf 112710479093899) (lf 112710479093899)) (node (lf 2072757) (lf 8781289765007005958152) (lf 2072757) (lf 2072757)) (lf 1892581) (lf 3359067)) (node (node (lf 5972877333) (lf 9298077834343338311710) (lf 5972877333) (lf 5972877333)) (node (lf 57729259970569) (lf 7969660049559096819724) (lf 57729259970569) (lf 57729259970569)) (lf 68727060930637) (lf 117653516083216)) (node (node (lf 11208532105) (lf 8264952088618760306734) (lf 11208532105) (lf 11208532105)) (node (lf 16175079629) (lf 7231952421693516349462) (lf 16175079629) (lf 16175079629)) (lf 69826975031351) (lf 918833285130780707))) (node (node (node (lf 11074084997) (lf 1144001175226662928) (lf 11074084997) (lf 11074084997)) (node (lf 31339638579237) (lf 117661166649416) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321693) (lf 1153049060304551992) (lf 6510321693) (lf 6510321693)) (lf 3260709)) (node (node (lf 9961448981879765196810) (lf 8264952078723155656732) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1441187619047669808) (lf 6493992579054663139336) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852630117) (lf 3211625)) (node (node (lf 1279038238836817932) (lf 7527055302971760164908) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 119310502109321) (lf 8707691942095406694412) (lf 119310502109321) (lf 119310502109321)) (lf 69826572574823) (lf 864780749122306076)) (node (node (lf 15637815433) (lf 8855446057362144362542) (lf 15637815433) (lf 15637815433)) (node (lf 16443449541) (lf 7969786163542802956324) (lf 16443449541) (lf 16443449541)) (lf 1711436586065756252) (lf 1135007172595253302))) (node (node (node (lf 4764917767) (lf 1135002771930857488) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 138552156323916) (lf 1499191) (lf 1499191)) (node (lf 8523604055) (lf 1153056757691367492) (lf 8523604055) (lf 8523604055)) (lf 3391797)) (node (node (lf 1225005488064806920) (lf 9371909845535072895004) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 680003) (lf 8707655911099364409352) (lf 680003) (lf 680003)) (lf 7986864231) (lf 3277175)) (node (node (lf 15101075615) (lf 9371756731943835041836) (lf 15101075615) (lf 15101075615)) (node (lf 12249052438445024641036) (lf 7969786151448175050766) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 17114718383) (lf 918841536971112478)) (node (node (lf 11068532859376786292772) (lf 8855355988668131672116) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 65426780905495) (lf 9076861023945032040484) (lf 65426780905495) (lf 65426780905495)) (lf 141304358904001) (lf 1135017070347386952)))) (node (node (node (node (lf 1106053) (lf 15033720928) (lf 1106053) (lf 1106053)) (node (lf 130853629116558) (lf 8855401025763917086774) (lf 130853629116558) (lf 130853629116558)) (node (lf 9076798001593970114710) (lf 7305739412282139934768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761)) (node (node (lf 9597722763) (lf 14362001424) (lf 9597722763) (lf 9597722763)) (node (lf 105565532897460) (lf 1108015258960576620) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843421) (lf 8781713156148537688168) (lf 1843421) (lf 1843421)) (lf 3260743)) (node (node (lf 100615985488019) (lf 8264952079822667284510) (lf 100615985488019) (lf 100615985488019)) (node (lf 14430052551) (lf 9002983960264349253640) (lf 14430052551) (lf 14430052551)) (lf 15638241481) (lf 107212852920336)) (node (node (lf 11611185285) (lf 117659287601196) (lf 11611185285) (lf 11611185285)) (node (lf 1826959) (lf 7305703368091958116372) (lf 1826959) (lf 1826959)) (lf 68727329415221) (lf 1135001675037114412))) (node (node (node (lf 872488965) (lf 1144052854756982908) (lf 872488965) (lf 872488965)) (node (lf 132503030849709) (lf 9298122889031309770816) (lf 132503030849709) (lf 132503030849709)) (node (lf 778315) (lf 1153049059767681072) (lf 778315) (lf 778315)) (lf 3424537)) (node (node (lf 112711552966797) (lf 94568469331996) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362592311) (lf 6051198663690790535176) (lf 4362592311) (lf 4362592311)) (lf 1876131) (lf 3408225)) (node (node (lf 3825377289) (lf 8855446048566051340318) (lf 3825377289) (lf 3825377289)) (node (lf 119310502125765) (lf 6493992581253686394892) (lf 119310502125765) (lf 119310502125765)) (lf 68726792429613) (lf 1335312)) (node (node (lf 15637815463) (lf 8855301942174068244526) (lf 15637815463) (lf 15637815463)) (node (lf 12470512451469747699730) (lf 1153029266813255702) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 140204310323415) (lf 12080930868))) (node (node (node (lf 13221601413) (lf 864785690750451728) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864341) (lf 9372026963314640552008) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843421) (lf 1153052358839484472) (lf 1843421) (lf 1843421)) (lf 3211559)) (node (node (lf 10671480971) (lf 9371756723147742019612) (lf 10671480971) (lf 10671480971)) (node (lf 1441187619047669808) (lf 8781388844198808289288) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852564517) (lf 3211631)) (node (node (lf 10537312397) (lf 95669054717996) (lf 10537312397) (lf 10537312397)) (node (lf 15638012041) (lf 8707754992490189996044) (lf 15638012041) (lf 15638012041)) (lf 13503521126143666995246) (lf 918841536836894748)) (node (node (lf 1044936280432230536) (lf 9372026949020989390894) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14832672917) (lf 9002803831672416895012) (lf 14832672917) (lf 14832672917)) (lf 2089087) (lf 918841539252813888))) (node (node (node (lf 11208302727) (lf 12080021520) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258023) (lf 9298167937122211463254) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843423) (lf 9076770970644182138950) (lf 1843423) (lf 1843423)) (lf 3391803)) (node (node (lf 10134659219) (lf 9298239962830412316700) (lf 10134659219) (lf 10134659219)) (node (lf 1728707) (lf 7231952413996934955016) (lf 1728707) (lf 1728707)) (lf 6912794663) (lf 3219847)) (node (node (lf 123158188507292) (lf 100067101294636) (lf 123158188507292) (lf 123158188507292)) (node (lf 13758980293) (lf 1153029266276384782) (lf 13758980293) (lf 13758980293)) (lf 62129856946225) (lf 10940039198)) (node (node (lf 11879686285) (lf 9371909858729212428340) (lf 11879686285) (lf 11879686285)) (node (lf 122610110881991) (lf 7969786164642314584102) (lf 122610110881991) (lf 122610110881991)) (lf 1157564759124345024) (lf 13691543628)))) (node (node (node (node (lf 1597573) (lf 16107462768) (lf 1597573) (lf 1597573)) (node (lf 62125695688749) (lf 9371954895824997842998) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973401673) (lf 7969876242132420296752) (lf 5973401673) (lf 5973401673)) (lf 3326217)) (node (node (lf 15944059559947) (lf 1135039055815114768) (lf 15944059559947) (lf 15944059559947)) (node (lf 417835) (lf 1152998479547695112) (lf 417835) (lf 417835)) (node (lf 2105569) (lf 9076870070726705397868) (lf 2105569) (lf 2105569)) (lf 3162443)) (node (node (lf 118209782210711) (lf 8855301933377975222302) (lf 118209782210711) (lf 118209782210711)) (node (lf 48933166964805) (lf 9076861008551869251592) (lf 48933166964805) (lf 48933166964805)) (lf 16040960235) (lf 107213926793232)) (node (node (lf 10847144907794593103878) (lf 9298167914032467279916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040648847) (lf 1153022669609173012) (lf 16040648847) (lf 16040648847)) (lf 16443662517) (lf 1008901984982138926))) (node (node (node (lf 1409392645) (lf 1008892084880637968) (lf 1409392645) (lf 1409392645)) (node (lf 16174686381) (lf 9298167925027583557696) (lf 16174686381) (lf 16174686381)) (node (lf 1810635) (lf 1153055656837546032) (lf 1810635) (lf 1810635)) (lf 3490077)) (node (node (lf 918828892453707914) (lf 7379481341585722294300) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228309039) (lf 7969660047360073564168) (lf 4228309039) (lf 4228309039)) (lf 1925283) (lf 3514795)) (node (node (lf 1261038683465875464) (lf 9298239963929923944478) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 15638012103) (lf 1153011673955860492) (lf 15638012103) (lf 15638012103)) (lf 139104396091627) (lf 138546787147792)) (node (node (lf 12416589989) (lf 109962840309806) (lf 12416589989) (lf 12416589989)) (node (lf 14564352197) (lf 9003074039953478221846) (lf 14564352197) (lf 14564352197)) (lf 1144050111280365750) (lf 1144013272338382900))) (node (node (node (lf 1006706695) (lf 1135001672419213328) (lf 1006706695) (lf 1006706695)) (node (lf 11363716797751741530132) (lf 117661435084876) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2072797) (lf 9002983993249698086980) (lf 2072797) (lf 2072797)) (lf 3391789)) (node (node (lf 783713206178758790) (lf 9371846795140289593372) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2105537) (lf 7305658325498614562824) (lf 2105537) (lf 2105537)) (lf 15638241477) (lf 3408241)) (node (node (lf 10551816850382935736334) (lf 7084360466799689891884) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12175328511995280900106) (lf 9076861010750892507148) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 140203907735783) (lf 10469531676)) (node (node (lf 1417261) (lf 7527136372163099492404) (lf 1417261) (lf 1417261)) (node (lf 1098999269854691476) (lf 1153022670682914852) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 141304358953199) (lf 12886237248))) (node (node (node (lf 11208417415) (lf 918839882200645648) (lf 11208417415) (lf 11208417415)) (node (lf 135801968320663) (lf 139652339056726) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038111) (lf 9076861042636729712710) (lf 14967038111) (lf 14967038111)) (lf 3408193)) (node (node (lf 3557007381) (lf 9372080982320913285148) (lf 3557007381) (lf 3557007381)) (node (lf 13758963909) (lf 1153022668803866632) (lf 13758963909) (lf 13758963909)) (lf 15638257831) (lf 3473789)) (node (node (lf 1335331) (lf 105564659515436) (lf 1335331) (lf 1335331)) (node (lf 13758931085) (lf 1153040261392826382) (lf 13758931085) (lf 13758931085)) (lf 16175194345) (lf 1144003926154002462)) (node (node (lf 61026184060967) (lf 131953475846196) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804250415255) (lf 1153029267886997542) (lf 135804250415255) (lf 135804250415255)) (lf 1157563658807279808) (lf 1135019269370642508)))) (node (node (node (node (lf 1597575) (lf 1135039060579942512) (lf 1597575) (lf 1597575)) (node (lf 35737416605713) (lf 109964048269376) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564384969) (lf 7969885249331675054128) (lf 14564384969) (lf 14564384969)) (lf 3244303)) (node (node (lf 42333143965709) (lf 1144052852273938448) (lf 42333143965709) (lf 42333143965709)) (node (lf 1581213) (lf 6493893499862860808200) (lf 1581213) (lf 1581213)) (node (lf 876647) (lf 1153056760375722092) (lf 876647) (lf 876647)) (lf 3539277)) (node (node (lf 963870385950048390) (lf 9298059819944828796958) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 48933166964745) (lf 1153055654153191432) (lf 48933166964745) (lf 48933166964745)) (lf 68726792478797) (lf 105557613084688)) (node (node (lf 11745419399) (lf 139649520484396) (lf 11745419399) (lf 11745419399)) (node (lf 1974477) (lf 9076861015148939018260) (lf 1974477) (lf 1974477)) (lf 1135041812513980596) (lf 1144009973803499566))) (node (node (node (lf 4630683653) (lf 900806791724777488) (lf 4630683653) (lf 4630683653)) (node (lf 3557187603) (lf 139650862661696) (lf 3557187603) (lf 3557187603)) (node (lf 122060556353738) (lf 7969885253729721565240) (lf 122060556353738) (lf 122060556353738)) (lf 3490079)) (node (node (lf 25839664226311) (lf 95667980976156) (lf 25839664226311) (lf 25839664226311)) (node (lf 8523341871) (lf 6789077433839769534472) (lf 8523341871) (lf 8523341871)) (lf 1876069) (lf 3260771)) (node (node (lf 237595) (lf 9372080983420424912926) (lf 237595) (lf 237595)) (node (lf 128106595147913) (lf 7969786150348663422988) (lf 128106595147913) (lf 128106595147913)) (lf 8855504637150434525356) (lf 878288799225069596)) (node (node (lf 15637880997) (lf 9371864819434403758126) (lf 15637880997) (lf 15637880997)) (node (lf 14161584277) (lf 1153012775078117412) (lf 14161584277) (lf 14161584277)) (lf 1024123) (lf 1080963977066709046))) (node (node (node (lf 1543626759) (lf 918829986595848208) (lf 1543626759) (lf 1543626759)) (node (lf 134702591025301) (lf 9298167931624653324364) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353181) (lf 9076861041537218084932) (lf 16980353181) (lf 16980353181)) (lf 3178801)) (node (node (lf 26939175837705) (lf 112160655638556) (lf 26939175837705) (lf 26939175837705)) (node (lf 17248559281) (lf 7231916385199915925512) (lf 17248559281) (lf 17248559281)) (lf 15369543845) (lf 3277173)) (node (node (lf 14966579343) (lf 8264952087519248678956) (lf 14966579343) (lf 14966579343)) (node (lf 1663115) (lf 1153011674090078222) (lf 1663115) (lf 1663115)) (lf 17114718443) (lf 774708756708950046)) (node (node (lf 59926672416805) (lf 9371810779537410097204) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 9002902910864219226148) (lf 1761367) (lf 1761367)) (lf 141304359002353) (lf 1144019869408149568))) (node (node (node (lf 1140924423) (lf 1144019866924613648) (lf 1140924423) (lf 1140924423)) (node (lf 1107986675685179542) (lf 139653010145376) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1843297) (lf 1153056757825585222) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 810733704834072708) (lf 8264916051025648255006) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15369543813) (lf 7969885227341442498568) (lf 15369543813) (lf 15369543813)) (lf 16577781959) (lf 3383707)) (node (node (lf 417827) (lf 109962706092076) (lf 417827) (lf 417827)) (node (lf 8707854107422429315212) (lf 1153052356020912142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17248952553) (lf 963864884028997667)) (node (node (lf 91277957943850287122169894) (lf 139650057355316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804653068487) (lf 1153040263003439142) (lf 135804653068487) (lf 135804653068487)) (lf 3293443) (lf 1080981569252753494))))) (node (node (node (node (node (lf 155659) (lf 1144031961552699459) (lf 155659) (lf 155659)) (node (lf 130853696299174) (lf 7896125297933001785398) (lf 130853696299174) (lf 130853696299174)) (node (lf 9076798002144061571222) (lf 1153052357631524902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3514795)) (node (node (lf 1138699) (lf 13690830864) (lf 1138699) (lf 1138699)) (node (lf 4362543157) (lf 139654889193596) (lf 4362543157) (lf 4362543157)) (node (lf 193520556802136) (lf 1153052360986968152) (lf 193520556802136) (lf 193520556802136)) (lf 3342661)) (node (node (lf 5838725143) (lf 7895990176750040891422) (lf 5838725143) (lf 5838725143)) (node (lf 12027736542807803314182) (lf 1153030365385375752) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 13282160193960349040712) (lf 1335363)) (node (node (lf 10773348927599370608674) (lf 9371864818334892130348) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1958087) (lf 1153003977911222292) (lf 1958087) (lf 1958087)) (lf 7986913395) (lf 1080958479508570156))) (node (node (node (lf 1597587) (lf 17046986878) (lf 1597587) (lf 1597587)) (node (lf 11216124835161333678096) (lf 9371864829330008408128) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 761931) (lf 1153030368069730352) (lf 761931) (lf 761931)) (lf 3522833)) (node (node (lf 112711552835723) (lf 7527046286976412385308) (lf 112711552835723) (lf 112711552835723)) (node (lf 1417373) (lf 9002650693891923230728) (lf 1417373) (lf 1417373)) (lf 1925349) (lf 3391835)) (node (node (lf 3825393673) (lf 8855401012569777553438) (lf 3825393673) (lf 3825393673)) (node (lf 57730333745161) (lf 8707529812508821061644) (lf 57730333745161) (lf 57730333745161)) (lf 68727060930605) (lf 123156241842192)) (node (node (lf 15637733541) (lf 98967723868206) (lf 15637733541) (lf 15637733541)) (node (lf 131956429390024) (lf 7969822184643240591382) (lf 131956429390024) (lf 131956429390024)) (lf 13798700558169410289718) (lf 918841538447507508))) (node (node (node (lf 13221568645) (lf 783720896249823248) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 9371909869724328706120) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369933) (lf 9003074058645175894072) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 9961448981879765196806) (lf 8855247889082935050268) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1441187619047669808) (lf 7305649318299359805448) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315693637) (lf 3309929)) (node (node (lf 10478164980977407000588) (lf 7895990184446622285868) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128106595131529) (lf 1153022669072302092) (lf 128106595131529) (lf 128106595131529)) (lf 69826572574767) (lf 878307490923020316)) (node (node (lf 15637880969) (lf 123156980039726) (lf 15637880969) (lf 15637880969)) (node (lf 14564237461) (lf 8560081973902582349860) (lf 14564237461) (lf 14564237461)) (lf 1711436586065690716) (lf 1144014371850010678))) (node (node (node (lf 4765048839) (lf 1144009971319816208) (lf 4765048839) (lf 4765048839)) (node (lf 31339772796951) (lf 139651667968076) (lf 31339772796951) (lf 31339772796951)) (node (lf 6376054815) (lf 8707836089169320017990) (lf 6376054815) (lf 6376054815)) (lf 3359031)) (node (node (lf 1225005488064790536) (lf 123155772080156) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1614019) (lf 8781442887394336833544) (lf 1614019) (lf 1614019)) (lf 7449927751) (lf 3342711)) (node (node (lf 15101075613) (lf 7084369473998944649260) (lf 15101075613) (lf 15101075613)) (node (lf 12249124496039062568972) (lf 1153018271159943182) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 9372026984762366017710) (lf 963857187447791646)) (node (node (lf 11068532859376786292748) (lf 112162266251316) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 103366625961301253300994070) (lf 1153051257985663012) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141304358772929) (lf 1144024264971190339)))) (node (node (node (node (lf 1138821) (lf 15033172035) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 117659958689846) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 7969822198936891752496) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 13624254603) (lf 15033171984) (lf 13624254603) (lf 13624254603)) (node (lf 516139) (lf 6493884492663606050824) (lf 516139) (lf 516139)) (node (lf 17248821465) (lf 9003074085033454960744) (lf 17248821465) (lf 17248821465)) (lf 3293511)) (node (node (lf 118208171532435) (lf 98966650126366) (lf 118208171532435) (lf 118208171532435)) (node (lf 14430036103) (lf 1153040260990173192) (lf 14430036103) (lf 14430036103)) (lf 16175145161) (lf 86865915133968)) (node (node (lf 8412526040113556504708) (lf 9371909854331165917228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1958031) (lf 9002803822876323872788) (lf 1958031) (lf 1958031)) (lf 68727329300533) (lf 1144008874291871788))) (node (node (node (lf 1409359877) (lf 1144052856904466556) (lf 1409359877) (lf 1409359877)) (node (lf 12953460911) (lf 9371909865326282195008) (lf 12953460911) (lf 12953460911)) (node (lf 778267) (lf 9076861030542101807152) (lf 778267) (lf 778267)) (lf 3375389)) (node (node (lf 774704907278172292) (lf 9297933718055750565916) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362592303) (lf 6124985639985762959368) (lf 4362592303) (lf 4362592303)) (lf 1925351) (lf 3440993)) (node (node (lf 5972860937) (lf 123155906297886) (lf 5972860937) (lf 5972860937)) (node (lf 128106595147973) (lf 7305649320498383061004) (lf 128106595147973) (lf 128106595147973)) (lf 59930162339885) (lf 548880)) (node (node (lf 12416508041) (lf 105564793733166) (lf 12416508041) (lf 12416508041)) (node (lf 1761491) (lf 1153030366324899862) (lf 1761491) (lf 1761491)) (lf 140204310323383) (lf 12080144436))) (node (node (node (lf 13221666949) (lf 918828887084204048) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 138551887888456) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305037) (lf 1153056756886061112) (lf 15101305037) (lf 15101305037)) (lf 3227943)) (node (node (lf 96217938911367) (lf 7527136358968959959068) (lf 96217938911367) (lf 96217938911367)) (node (lf 175926222979120) (lf 9002749773083725561864) (lf 175926222979120) (lf 175926222979120)) (lf 6778560549) (lf 3244399)) (node (node (lf 1286293) (lf 9297942734051098345516) (lf 1286293) (lf 1286293)) (node (lf 128107668906121) (lf 1153030365653811212) (lf 128107668906121) (lf 128107668906121)) (lf 13503584177088541573166) (lf 1080949679992627228)) (node (node (lf 1044936280432214152) (lf 138550143057966) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 16443285653) (lf 9076590807967389319204) (lf 16443285653) (lf 16443285653)) (lf 14093884496544902529086) (lf 963875879145463872))) (node (node (node (lf 13355786375) (lf 1135006070465789968) (lf 13355786375) (lf 13355786375)) (node (lf 65424633159703) (lf 131955757547606) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114603743) (lf 1153040265150922822) (lf 17114603743) (lf 17114603743)) (lf 3506491)) (node (node (lf 1220629) (lf 9372026939125384740892) (lf 1220629) (lf 1220629)) (node (lf 97926681079912863791333380) (lf 7305739390291907379208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040927463) (lf 3375485)) (node (node (lf 123158188507292) (lf 7896071249239915102252) (lf 123158188507292) (lf 123158188507292)) (node (lf 13758980237) (lf 7969885230639977381902) (lf 13758980237) (lf 13758980237)) (lf 62129856913457) (lf 10603749406)) (node (node (lf 1062946280693858444) (lf 8855446060660679245876) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804653084887) (lf 1153018272770555942) (lf 135804653084887) (lf 135804653084887)) (lf 1157564759124213952) (lf 13690830915)))) (node (node (node (node (lf 1138823) (lf 16107044931) (lf 1138823) (lf 1138823)) (node (lf 35737416622097) (lf 131953610063926) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510288969) (lf 8560172052492199690288) (lf 6510288969) (lf 6510288969)) (lf 3178765)) (node (node (lf 24740152582155) (lf 1144046255204073488) (lf 24740152582155) (lf 24740152582155)) (node (lf 11585104751532353863706) (lf 5460875831733246869512) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 876645) (lf 1153052362329145452) (lf 876645) (lf 876645)) (lf 3391821)) (node (node (lf 819742003734659206) (lf 105563719991326) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 57729259987013) (lf 1153051256106614792) (lf 57729259987013) (lf 57729259987013)) (lf 130857723322570) (lf 98966985670672)) (node (node (lf 10847144912192639614982) (lf 131952938975276) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770662473870) (lf 1153040261795479572) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16980549861) (lf 13087653934))) (node (node (node (lf 2483134469) (lf 10469212176) (lf 2483134469) (lf 2483134469)) (node (lf 16174817457) (lf 131954281152576) (lf 16174817457) (lf 16174817457)) (node (lf 1827027) (lf 1153056756349190192) (lf 1827027) (lf 1827027)) (lf 3522845)) (node (node (lf 918828892453707908) (lf 7527055294175667142684) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228309023) (lf 8707529810309797806088) (lf 4228309023) (lf 4228309023)) (lf 1990851) (lf 3539297)) (node (node (lf 1261056275651919880) (lf 9372026940224896368670) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 13490512009) (lf 1153012773467504652) (lf 13490512009) (lf 13490512009)) (lf 139104396091621) (lf 138551552344080)) (node (node (lf 11879620745) (lf 9298059828740921819182) (lf 11879620745) (lf 11879620745)) (node (lf 16443449555) (lf 9076861016248450646038) (lf 16443449555) (lf 16443449555)) (lf 1144050111280234678) (lf 864791194952532022))) (node (node (node (lf 1543577607) (lf 1144008871808172048) (lf 1543577607) (lf 1543577607)) (node (lf 12416622741) (lf 9371909871923351961676) (lf 12416622741) (lf 12416622741)) (node (lf 1810589) (lf 1153040265016705092) (lf 1810589) (lf 1810589)) (lf 3457325)) (node (node (lf 9346855575561) (lf 7896125283639350624284) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526449) (lf 7969741112153366380552) (lf 12953526449) (lf 12953526449)) (lf 15638241445) (lf 3457393)) (node (node (lf 10551960982613777399830) (lf 7379508371979579588652) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1679563) (lf 1153051256375050252) (lf 1679563) (lf 1679563)) (lf 17114734831) (lf 13087506460)) (node (node (lf 24741897609229) (lf 8855301945472603127860) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098997070428668052) (lf 1153029267752779812) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 140754603131102) (lf 12885450816))) (node (node (node (lf 13355901063) (lf 1080969471201902608) (lf 13355901063) (lf 13355901063)) (node (lf 101167352037526) (lf 131956428636256) (lf 101167352037526) (lf 101167352037526)) (node (lf 2089183) (lf 1153051260267364422) (lf 2089183) (lf 2089183)) (lf 3473729)) (node (node (lf 10537312403) (lf 7084324430306089467934) (lf 10537312403) (lf 10537312403)) (node (lf 125907571875973) (lf 8707745983091911983112) (lf 125907571875973) (lf 125907571875973)) (lf 16577847527) (lf 3506557)) (node (node (lf 303139) (lf 9371810775139363586092) (lf 303139) (lf 303139)) (node (lf 14832738445) (lf 8707908115977032499214) (lf 14832738445) (lf 14832738445)) (lf 16175194289) (lf 810742501865848876)) (node (node (lf 61026184060943) (lf 9298239976024551850036) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804116164807) (lf 7969885243834116915238) (lf 135804116164807) (lf 135804116164807)) (lf 3195139) (lf 1144026466477916236)))) (node (node (node (node (lf 1204363) (lf 1144046257687216240) (lf 1204363) (lf 1204363)) (node (lf 62126769446957) (lf 7896125303430559924288) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709622509769) (lf 8560181059691454447664) (lf 123709622509769) (lf 123709622509769)) (lf 3375377)) (node (node (lf 42334217707533) (lf 7526983236581629083676) (lf 42334217707533) (lf 42334217707533)) (node (lf 2072769) (lf 7305550239107557474312) (lf 2072769) (lf 2072769)) (node (lf 843843) (lf 1153055660998295662) (lf 843843) (lf 843843)) (lf 3162451)) (node (node (lf 963870386419851398) (lf 7896125284738862252062) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 57729259986953) (lf 7969633027961332547596) (lf 57729259986953) (lf 57729259986953)) (lf 68726792478765) (lf 107215269134352)) (node (node (lf 8486322024707295297670) (lf 9372080991117006307372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1843401) (lf 6493992586751244533782) (lf 1843401) (lf 1843401)) (lf 2023543) (lf 819754099167117364))) (node (node (node (lf 4630814725) (lf 963857187447488528) (lf 4630814725) (lf 4630814725)) (node (lf 7717953587) (lf 9372081002112122585152) (lf 7717953587) (lf 7717953587)) (node (lf 1810525) (lf 1153030368606601272) (lf 1810525) (lf 1810525)) (lf 3178789)) (node (node (lf 25840603766799) (lf 9297942725255005323292) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523341855) (lf 7969669054559328321544) (lf 8523341855) (lf 8523341855)) (lf 7852597349) (lf 3309923)) (node (node (lf 253979) (lf 6641611587432091074604) (lf 253979) (lf 253979)) (node (lf 14564270277) (lf 8707655913298387664908) (lf 14564270277) (lf 14564270277)) (lf 9298240007368015970476) (lf 774708756574732316)) (node (node (lf 15637717129) (lf 8855401021365870575662) (lf 15637717129) (lf 15637717129)) (node (lf 14832836805) (lf 6789194542823244169252) (lf 14832836805) (lf 14832836805)) (lf 1040507) (lf 12215148598))) (node (node (node (lf 2617368583) (lf 1008901980485435408) (lf 2617368583) (lf 2617368583)) (node (lf 12148056213) (lf 131955086458956) (lf 12148056213) (lf 12148056213)) (node (lf 6510338135) (lf 1153051260133146692) (lf 6510338135) (lf 6510338135)) (lf 3211569)) (node (node (lf 10035244958226898321416) (lf 9298077833243826683932) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 565315) (lf 7305703361494888349704) (lf 565315) (lf 565315)) (lf 7449944167) (lf 3162487)) (node (node (lf 122056462221454) (lf 8855247897879028072492) (lf 122056462221454) (lf 122056462221454)) (node (lf 1679437) (lf 7969741115451901263886) (lf 1679437) (lf 1679437)) (lf 16040943791) (lf 878297595452440606)) (node (node (lf 59926672416781) (lf 8265042163909842763828) (lf 59926672416781) (lf 59926672416781)) (node (lf 65426915254343) (lf 1153030367264423972) (lf 65426915254343) (lf 65426915254343)) (lf 141304359002337) (lf 963880277192015939))) (node (node (node (lf 4899086345) (lf 963880277192015888) (lf 4899086345) (lf 4899086345)) (node (lf 135252212498582) (lf 9372081019704308629600) (lf 135252212498582) (lf 135252212498582)) (node (lf 1585320401457348696) (lf 1153049062452035672) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178821)) (node (node (lf 1237015) (lf 8855211861385427648542) (lf 1237015) (lf 1237015)) (node (lf 8412634141899923931268) (lf 8707754990291166740488) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781927) (lf 3408255)) (node (node (lf 1351843) (lf 9371846803936382615596) (lf 1351843) (lf 1351843)) (node (lf 1663175) (lf 1153055654555844622) (lf 1663175) (lf 1663175)) (lf 16175145137) (lf 963864889196724268)) (node (node (lf 97318524477583) (lf 7379562420672666271798) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976533143) (lf 8707908129171172032550) (lf 122609976533143) (lf 122609976533143)) (lf 3326211) (lf 14362632278))))) (node (node (node (node (node (lf 286731) (lf 1080987063388209219) (lf 286731) (lf 286731)) (node (lf 130853696299150) (lf 112162400469046) (lf 130853696299150) (lf 130853696299150)) (node (lf 9076770979996205891734) (lf 1153055656166457382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567)) (node (node (lf 1006739467) (lf 1135019264605519888) (lf 1006739467) (lf 1006739467)) (node (lf 12416639157) (lf 140749836845083) (lf 12416639157) (lf 12416639157)) (node (lf 1843423) (lf 1153055659521900632) (lf 1843423) (lf 1843423)) (lf 3162439)) (node (node (lf 5838921751) (lf 95668115193886) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821732469624815622) (lf 8707836055084459556872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1621353597059760200) (lf 89620666875920)) (node (node (lf 10773348923200854310916) (lf 8265105209906579554348) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630351) (lf 6493992585651732906004) (lf 1630351) (lf 1630351)) (lf 16577896691) (lf 11544059948))) (node (node (node (lf 7158066364012550996100) (lf 17046683715) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702701) (lf 8855401031261475225664) (lf 11879702701) (lf 11879702701)) (node (lf 1007709) (lf 8781623053369664536624) (lf 1007709) (lf 1007709)) (lf 3391763)) (node (node (lf 112710479093893) (lf 7895981168451274506268) (lf 112710479093893) (lf 112710479093893)) (node (lf 2072749) (lf 1152999579059339272) (lf 2072749) (lf 2072749)) (lf 1990885) (lf 3318163)) (node (node (lf 5972877321) (lf 117658348077086) (lf 5972877321) (lf 5972877321)) (node (lf 12101460469257547055112) (lf 1153002877862707212) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 62129722466349) (lf 131952334995472)) (node (node (lf 12416589991) (lf 7084369475098456277038) (lf 12416589991) (lf 12416589991)) (node (lf 1728595) (lf 8560117995003019984918) (lf 1728595) (lf 1728595)) (lf 140204310421719) (lf 963869287243235380))) (node (node (node (lf 10000375941) (lf 810742494416699408) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 123158724870216) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241755165) (lf 9076861034940148318264) (lf 6241755165) (lf 6241755165)) (lf 3326245)) (node (node (lf 9961448981879698046982) (lf 98966515908636) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 175926223028280) (lf 7969732104954111623176) (lf 175926223028280) (lf 175926223028280)) (lf 7315693605) (lf 3178861)) (node (node (lf 1279072873654468628) (lf 8264925065921484406828) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15638143177) (lf 8707745985290935238668) (lf 15638143177) (lf 15638143177)) (lf 69826438324271) (lf 900827138327379996)) (node (node (lf 828759099600830600) (lf 9298167915131978907694) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16443449493) (lf 8707655926492527198244) (lf 16443449493) (lf 16443449493)) (lf 141304224719085) (lf 900825483422752832))) (node (node (node (lf 9597689991) (lf 864790088797028368) (lf 9597689991) (lf 9597689991)) (node (lf 31339772698647) (lf 9372081008709192351820) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523603999) (lf 8781623065464292442182) (lf 8523603999) (lf 8523603999)) (lf 3424567)) (node (node (lf 1543675923) (lf 9298167905236374257692) (lf 1543675923) (lf 1543675923)) (node (lf 1630403) (lf 9076590792574226530312) (lf 1630403) (lf 1630403)) (lf 7449927719) (lf 3449251)) (node (node (lf 12886196380) (lf 7527091331768779194412) (lf 12886196380) (lf 12886196380)) (node (lf 12249124504285601153036) (lf 7969822180245194080270) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1974385) (lf 1008893184392585246)) (node (node (lf 11068532857727317475340) (lf 9298077846437966217268) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215151126) (lf 1153052357497307172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224686273) (lf 963882476215304259)))) (node (node (node (node (lf 1204357) (lf 15033983072) (lf 1204357) (lf 1204357)) (node (lf 35737416622125) (lf 123157516910646) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287348809) (lf 1153022671488221232) (lf 53332287348809) (lf 53332287348809)) (lf 3227913)) (node (node (lf 111060205011083) (lf 1135030259721961488) (lf 111060205011083) (lf 111060205011083)) (node (lf 516123) (lf 7969624018563054534664) (lf 516123) (lf 516123)) (node (lf 1843417) (lf 9076861061328427384936) (lf 1843417) (lf 1843417)) (lf 3342663)) (node (node (lf 100615985488007) (lf 9371756724247253647390) (lf 100615985488007) (lf 100615985488007)) (node (lf 8486466154191170060422) (lf 1153049057083326472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1080992019110461640) (lf 107212987154448)) (node (node (lf 10846928735012479320070) (lf 8855446056262632734764) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624729743) (lf 1153018271562596372) (lf 13624729743) (lf 13624729743)) (lf 1675403390463279156) (lf 864786796906020910))) (node (node (node (lf 2483101701) (lf 783712100156669968) (lf 2483101701) (lf 2483101701)) (node (lf 16174686383) (lf 8855446067257749012544) (lf 16174686383) (lf 16174686383)) (node (lf 104576584825608356753915930) (lf 1153051258790969392) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3391773)) (node (node (lf 918820095354028164) (lf 9371720694350722990108) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362592287) (lf 6789068426640514777096) (lf 4362592287) (lf 4362592287)) (lf 1990887) (lf 3473761)) (node (node (lf 5973155861) (lf 9298167906335885885470) (lf 5973155861) (lf 5973155861)) (node (lf 110514274869385) (lf 8707601870102859120652) (lf 110514274869385) (lf 110514274869385)) (lf 68726792233005) (lf 1597456)) (node (node (lf 15637880999) (lf 9298023799943902789678) (lf 15637880999) (lf 15637880999)) (node (lf 1990867) (lf 1153040261929697302) (lf 1990867) (lf 1990867)) (lf 140204310192311) (lf 13087703092))) (node (node (node (lf 13221798021) (lf 1080958476085461008) (lf 13221798021) (lf 13221798021)) (node (lf 11363446580124630417428) (lf 139651399532616) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16980386013) (lf 9002902928456405270596) (lf 16980386013) (lf 16980386013)) (lf 3309863)) (node (node (lf 10671480967) (lf 105563585773596) (lf 10671480967) (lf 10671480967)) (node (lf 1581241) (lf 1153011673687425032) (lf 1581241) (lf 1581241)) (lf 15906709733) (lf 3285391)) (node (node (lf 14832345229) (lf 9371729710346070769708) (lf 14832345229) (lf 14832345229)) (node (lf 8560262138234951729288) (lf 8707836057283482812428) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13503584177088541540398) (lf 1080971123422527516)) (node (node (lf 3154485291) (lf 139649654702126) (lf 3154485291) (lf 3154485291)) (node (lf 1098999269854691524) (lf 1153018272636338212) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 14093884496544902398014) (lf 1008911880586788928))) (node (node (node (lf 10134610055) (lf 1144013269854748688) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407855638) (lf 9372026971011221946454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 1153049061244076102) (lf 1827031) (lf 1827031)) (lf 3350935)) (node (node (lf 1946329107) (lf 138548935098396) (lf 1946329107) (lf 1946329107)) (node (lf 11953940559313576148996) (lf 7969822176946659196936) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577798375) (lf 3391869)) (node (node (lf 15033958558) (lf 8265006130714777223212) (lf 15033958558) (lf 15033958558)) (node (lf 14832738501) (lf 1153030365788028942) (lf 14832738501) (lf 14832738501)) (lf 1657386792662171696) (lf 13087522846)) (node (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 7969822193439333613606) (lf 135804250415303) (lf 135804250415303)) (lf 9482770506746634698944) (lf 13691805772)))) (node (node (node (node (lf 1204359) (lf 16107724912) (lf 1204359) (lf 1204359)) (node (lf 62126769446959) (lf 138550679928886) (lf 62126769446959) (lf 62126769446959)) (node (lf 1549291054346977352) (lf 8781532981377116962864) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3162383)) (node (node (lf 24740152582149) (lf 16912449552) (lf 24740152582149) (lf 24740152582149)) (node (lf 1581237) (lf 6051171642093026263048) (lf 1581237) (lf 1581237)) (node (lf 942181) (lf 9076897092324469669996) (lf 942181) (lf 942181)) (lf 3457357)) (node (node (lf 963857191810515078) (lf 9298023791147809767454) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 40136939708425) (lf 9003083039456151584776) (lf 40136939708425) (lf 40136939708425)) (lf 1941613) (lf 107214463729680)) (node (node (lf 88859811120685952352403462) (lf 9372026947921477763116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679561) (lf 8707908119275567382548) (lf 1679561) (lf 1679561)) (lf 16980549813) (lf 1135002774548742190))) (node (node (node (lf 4630618117) (lf 1144000075715018768) (lf 4630618117) (lf 4630618117)) (node (lf 1080969475564880044) (lf 9372026958916594040896) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1827019) (lf 7969876246530466807864) (lf 1827019) (lf 1827019)) (lf 3359007)) (node (node (lf 1171471) (lf 7895990175650529263644) (lf 1171471) (lf 1171471)) (node (lf 8523341879) (lf 8781316786604770230280) (lf 8523341879) (lf 8523341879)) (lf 1990819) (lf 3195235)) (node (node (lf 1261056277933637652) (lf 138549069316126) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 128107668906183) (lf 6789194529629104635916) (lf 128107668906183) (lf 128107668906183)) (lf 9298240007368016167116) (lf 139648916504592)) (node (node (lf 15637815461) (lf 112161863598126) (lf 15637815461) (lf 15637815461)) (node (lf 14564352149) (lf 1153052356557783062) (lf 14564352149) (lf 14564352149)) (lf 1112522164304265398) (lf 918834384642424867))) (node (node (node (lf 2617319431) (lf 819750793317302288) (lf 2617319431) (lf 2617319431)) (node (lf 16443187381) (lf 8855446073854818779212) (lf 16443187381) (lf 16443187381)) (node (lf 16980353229) (lf 1153049061109858372) (lf 16980353229) (lf 16980353229)) (lf 3522861)) (node (node (lf 26939175854093) (lf 8265060165114212745244) (lf 26939175854093) (lf 26939175854093)) (node (lf 141300197695665) (lf 9002758780282980319240) (lf 141300197695665) (lf 141300197695665)) (lf 15906676933) (lf 3482023)) (node (node (lf 10551960982613777399822) (lf 7527082324569524437036) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13758980235) (lf 1153052355886694412) (lf 13758980235) (lf 13758980235)) (lf 140203907735727) (lf 1135014318951071772)) (node (node (lf 59926403964965) (lf 105565196386356) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098999269451923604) (lf 7969885242734605287460) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 140754603065566) (lf 13087801408))) (node (node (node (lf 13356032135) (lf 12885426192) (lf 13356032135) (lf 13356032135)) (node (lf 135252279746726) (lf 9298240000213807661152) (lf 135252279746726) (lf 135252279746726)) (node (lf 1826975) (lf 1153052359779008582) (lf 1826975) (lf 1826975)) (lf 3506497)) (node (node (lf 10537312389) (lf 7527046288075924013086) (lf 10537312389) (lf 10537312389)) (node (lf 15369609413) (lf 9002893888271801679880) (lf 15369609413) (lf 15369609413)) (lf 16040911047) (lf 3539325)) (node (node (lf 319523) (lf 7896107278036934131756) (lf 319523) (lf 319523)) (node (lf 15906480269) (lf 9076861011850404134926) (lf 15906480269) (lf 15906480269)) (lf 16175177961) (lf 819749701120606252)) (node (node (lf 61026049777679) (lf 9372026952319524274228) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211661586583) (lf 1153030367398641702) (lf 118211661586583) (lf 118211661586583)) (lf 3219847) (lf 1144026463994478659)))) (node (node (node (node (lf 1335435) (lf 16912769148) (lf 1335435) (lf 1335435)) (node (lf 62125695672337) (lf 8265060184905422045248) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101272265) (lf 8707755012281399296048) (lf 15101272265) (lf 15101272265)) (lf 3408145)) (node (node (lf 42334217805837) (lf 86871887822876) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482925) (lf 7969633025762309292040) (lf 1482925) (lf 1482925)) (node (lf 942147) (lf 1153056760509939822) (lf 942147) (lf 942147)) (lf 3359063)) (node (node (lf 1543675913) (lf 8855355976573503766558) (lf 1543675913) (lf 1543675913)) (node (lf 57730333745221) (lf 1152999579327774732) (lf 57730333745221) (lf 57730333745221)) (lf 59930564993069) (lf 112155286855696)) (node (node (lf 11879637157) (lf 7379508373079091216430) (lf 11879637157) (lf 11879637157)) (node (lf 1974473) (lf 6789194535126662774806) (lf 1974473) (lf 1974473)) (lf 69826975260759) (lf 864790095440904244))) (node (node (node (lf 9463472261) (lf 10603446288) (lf 9463472261) (lf 9463472261)) (node (lf 92487031301390908245950482) (lf 112163608428616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510321741) (lf 8560262128882793775160) (lf 6510321741) (lf 6510321741)) (lf 3195173)) (node (node (lf 81604190059559036492267526) (lf 9371729701549977747484) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1581121) (lf 1153003977105915912) (lf 1581121) (lf 1581121)) (lf 7047258181) (lf 3342691)) (node (node (lf 221203) (lf 7084333445201925619756) (lf 221203) (lf 221203)) (node (lf 15638012101) (lf 9002803818478277361676) (lf 15638012101) (lf 15638012101)) (lf 9298240007367613317292) (lf 783715955829489692)) (node (node (lf 12416589961) (lf 117659421818926) (lf 12416589961) (lf 12416589961)) (node (lf 16443482329) (lf 7231916400593078714404) (lf 16443482329) (lf 16443482329)) (lf 2072701) (lf 12214362166))) (node (node (node (lf 4764852231) (lf 1080959575597105168) (lf 4764852231) (lf 4764852231)) (node (lf 134702322458773) (lf 9298239989218691383372) (lf 134702322458773) (lf 134702322458773)) (node (lf 8523620447) (lf 1153052359644790852) (lf 8523620447) (lf 8523620447)) (lf 3244337)) (node (node (lf 1224988445433233416) (lf 8855401011470265925660) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 581699) (lf 7969786148149640167432) (lf 581699) (lf 581699)) (lf 7047274567) (lf 3228023)) (node (node (lf 12953313437) (lf 98967589650476) (lf 12953313437) (lf 12953313437)) (node (lf 59928551661581) (lf 1153012773601722382) (lf 59928551661581) (lf 59928551661581)) (lf 17114718439) (lf 864780749256523806)) (node (node (lf 59926403915789) (lf 109963242962996) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 1153040262869221412) (lf 48934106488855) (lf 48934106488855)) (lf 141304359002305) (lf 13422362691))) (node (node (node (lf 9740205138888510980100) (lf 13422362640) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348696) (lf 9003074076237361938520) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195205)) (node (node (lf 2080563219) (lf 94568603549726) (lf 2080563219) (lf 2080563219)) (node (lf 1630279) (lf 8781541966586139164680) (lf 1630279) (lf 1630279)) (lf 15503777959) (lf 3441023)) (node (node (lf 1368227) (lf 7896125292435443646508) (lf 1368227) (lf 1368227)) (node (lf 1958091) (lf 1153056754067488782) (lf 1958091) (lf 1958091)) (lf 17248952497) (lf 1008900885470511148)) (node (node (lf 131403519221927) (lf 8855301946572114755638) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804116066455) (lf 8781713119864653971494) (lf 135804116066455) (lf 135804116066455)) (lf 3350935) (lf 14362001475))))))
set_option maxRecDepth 524288 in
private def p20522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x128635e84a08cc31aec25046278d721282217c6a3085d17e6352842e87571a741d543538d260d4a14ac66b052908fe330823e81d3189c07440098bf200222fdc5fb0011350e02f8d709a5701946ae418d82fa06320c3c4c7030d1b2e0328d2a8c8f01d4323430f85ce0c3a17ec2e505f90fee23a83fa89f713ec3654cd980ee3362027c2e5009d35061b982fc9a470eb42004d03863e350a343c27119c9065627081771a46065200ec14b01f60074056466f86720b9c1f78d408cdb05440b7464989be19246818d308c6718cc14a86b30cd9194633786508c9305dc16f86490d0e06546b183069b170b640b74d89808a361e03380829a4b05dc0f9856d1a49350e01d8d430169348e69185069b0b352c28242ef85ba12fc1774d47998e0b0a373c2df1a8d0f2e1e586e69b0705dc0fb81929a871b0c16e84bf1a8536060bb81949a6f05dc2708d369aa705dc6b881f71aa535fe06a807e833b01cc0bf82730339351e1ef83068dc305dc6a346df89c217d22e3c4bd1a6114de2e3853687f7158c2ec43f587f60fd235fc651094219bc35f433780ea0cda1dbc3b708750e461c8843a8d970b9c03a83ff061d1ade2a584a10d961bac35b46cd8a22152c36686e10dbe1692687c45f1a1d35f60a08d7b857e059a6bcc355087535b6264858e9ad3030430bc6e90c2d359637086cc8cb7196c1114d598622020a368c6510cde1b4269fc045010519a623a8cc48c331bec33482948bfb13c46b245f582ee35621ecc04101050f5669c80c0832f16946b6865082130f5421883d8817f13ac032817705be021c0f88d3f0bfa17ec2fa866f0d4e1bac347864f0c320c1c0cb8109017d19fe33f86eb00ca35a232dc65b0c9135de01f80829a6f099c0ca4d2f82ee34ba1bcc14b015d0cde27882e7066e34da196c2e709a6012c19682fd06f2009c1d8843a9acb134c6b243f587ea10ea6bac46f087535ce16e82ee9ae313941824d6f8296011c0574d6d8cde1b926b5c6eb0d6e128236cc5a50db21b7637486dc9ad31a246954d6782ee015c697c4e91a5d3596196850e9ac70f6c131811a9ac30b7401882ee8c2700c43094d5f82ee13a413681949abb05dc27581949ab700b43774d5983e2064a6abc26307b616da6a9c68d1aa6064a6aac3ad0815350e3758d429aa71a9c3274d518b7219f26a7cd490a0d35362838d4b860a352669086c09a8f07cc0c9461385ba132417744098c2619bc3478304880f101c21a84089a8b0eb42024d438cfe0bba308c6a70c21350627d806d061d34fe02d80870011346e0ba8d1a9a7b046c00780829a7705dc0f88193017e34e6326861b8dc2186a69bc3f1061d34d609e85bd08be0af42e78cad02a914fe237830b0801047619f84d30a1d046608e8017023114f607580fa894b14fc252853c9a6716ec222809d1a2a14bc0f286f30cab1b5c32a46578cf6195a698c4df0a0d063626d818c8dff09cc13881c88dcf0eec21d45b98dd21a1c182418782ea00d40ef81868b6b16d425785b889fb05fc0cec4fd0339199e13786ff0dce199a27ac4f50ba616ca377c0590ddd34be13481949a5b006425c4d2b89d60c1616f83049a53015c0328b008c87190c36dc6cf0db5349e33c860a8cbf1b8432f4d258a0a064c691c6790d81196e374865a8ddf0b7c182807f0d0e1ba430546d38b761b4a162c2ad0589180637786010d5611fa176c2dd05d90c0e16f83029a431ba43434d1f82ea061a68ec069010517062dd85c09a37091c2608039031102d625f831f0a0d02ce23c85d6801b02cc00680b49a23344423f4d1988e216bc2ea4d17827a0ad408181548b2b0ab416445918b2a164425c4d158a5e1712689c4811a230b24212c6b10d6619da1b4c229040d0d961b2842506d117de22285230da50db600485f70be90236046836d0161343e24085d11a1b1be43544d0b8d5a18ae373862a9a1313040c3464785ce191a1e4c3b9079210ea683c3bd08753416173833309e20c3a681c6e90d81340665188db19ff02744554cfd81d6046a67dc2db092605ba67cc451087533de67985068d931ba43644cf586fa0e0c1fb843a99e718fc361404f89b6013c17e46838d4e1a0a678c159022a0074069463f8dd618fa672c5870b6d191e1f88331061d17fe2ff86468d431b3c350463799ca18da677c541040d182631b860919db1aa42404ceb833a13e427e85d899d305fc0ce4ce7844e081a672c6fb0d51338e07b80f5004d3386068820699bf11441e84cdd99a6120266dc4750ac6175a66cc17f09fe067266bc6eb0cfd1a7e37d869e99ab18bc35546538de2194a669ccb50d55334634186a70c89333e2898538999b13bc28746d599521bd2301c6030da9332e37c86ec997716ec65d4cc9997a0b1a663c6730c5f1bc43174623997a0b12302c6050c45198e3788662998b0ba4175843a998714940f24cc1889214942e24cbf827611240a34cbd996a19ca65dc4490b8532e631e86798dd21922303c6070cf1196637d8658996f0eb41e946d38ade17143698cb58de21bba659c13d04420abc1648157196319c4657c6fb0c6d32b6380863b8d6618ea37cc6fb0df132ae16486f90df619c2654c6050c65329e0708ca58c5e1bc430f4ca39946260c04d88509947026404f8884994304ec2218146890b04f423082af02a9120e242842309050b2e14182ab0595) (ReplayFast.packedGroup 6 0x32040ca8c2d01fe31cc1fe8be300c600a4022803f18b62d4c18981d91075018e03180691ab2320403180ff18e60ff42038c8f17c601a432484cd0c8119262038c8f17c6192435e8c5b01d600f45cd8d730d0a17fc0c482471b3d1b8e03284eb0dc11af603486bd0c961a240d88c0100ca13ac6958d63060d1af60348cd719d219063208c5a8c9301a4320c3450105101e5f184df063213043208407188e141c36186c119ae18fc6908d1b173633a462d864904921a0e1e68c968c93062400083048c8306546168029008a00fc62d8b5303b21b8a203c31909be01a40ca8c2d010606b46008065080e0d0462d4407807a13043718d730cfa335c33c86c30326084c28243fd81fe31cc0318c81037a323c1fe81a318010ff6021831900d201941fe8b9b01d6020c3248341097e316a1fec04309be01a46818c5b0682020a1fbc1af188d03fe03180691902065461680ff00520114021803f18b62f8c5a981d9080e1b8c64786cf07ee0ff40ec84cd1076347c35e86410c8a2ddc32f868306fa0e1406b82f10876324c1ae81f50896088c2b383a48dc70c7c41d4407862220ea07fcda900c502fe2b68d4e80c7018c639806d017e2d4c01f8da680c72ed40318b7700b602fc5a98c8107be03fc2038c010362323c0d184df06322f8c18384c11a91101e1ef805b007e065461681f109d6101c64786e907be0c1c18986bb98b6134c353440789d60c64371830681ff2ed41ef8b7700b6065461683110696323c26f83070d1e194407f85f5180103fe2038bb480c72ed464080ff17c6334418886bb180206c464784c1066a31cc03183df09be0c1c6a4cd491a611aee188806101fe2f8c0ca8c2d1ae2071464784c10d7636261c68c9299a302fc5a9883d80ce35da07fc1b91ae102fe5da8c81017e2ddc07f883c90fb010c041483d80ce362241dc4cd1a3e33446b946bd8626368207fcc8106222ed40ca8c2d080e30040948c47037207145f18c8f006a07643518da50c7902fe5da8c81032a30b404380d7107602fc0a880ff1802101e0d68d7081ff065461686bd09d61384639833b191d02fe41d8311032a30b406b8bb519020cd4639840707be04a441e8c4701fe21f405f81ad180121f601a81b917c520ee0ca8c2d01ae02dc5da8c811a7a366c5da883b0826222a41dc87d020a20ea6cfc1c5188d366e203806d1b13020c0208123173506560ca8d9e9a6f138467b41b5988e0b5c64d41959a6e06545cd81c3037e06d46478c4717c6138468d8cf31b3535760e981e90d462f8a69bcd5d16ee01740ca8b9b1b1206fc6238dad18b600ec0da8be3099a091c0c4863d0cf2070c64784e11a6e0c540c98bb518e607dc32384f7192536b66d681b517c536b60ca8b9b062236240df8c470786325c1258d5d16ee017401c84cb031218f433c8dab0386323a6d5cd3f1a6e01a45da4d899aba2ddc02e8195173632040e18c8f0632138463981bf036a311c5f18d1b0c7a19e40c981f71a9f0e146494195832a31cc0368d8919020ce41ec41959aba2ddc02f8d89190206a46008d4f07b206fc03481c3036a311c5da8c8f17c613040ca8315078a316a0cac2670329353e6c48c810686316c1a68c8f1aba2ddc02f83111a9d36260208d5d16ee36245da806901d636a4639805f01060c440e181a9036a323c6008be3098219226d4c0691b4f0cd40414d89837e35c60948c469abb070c6478d7118b6357418a8da09abb06d45f181c3191e06fc62381a91802369c0208b9b1a3618f46ae8da09ae3070c6478da9035230046c48311065e31cc6b88d9a9b5313846cf4da780ce020c0e181a9191e30042708d9b0d8236966ae833518e5368e2468c9a9b430e1c6394d9f835230026cec3730749366e0da8d9997c613042834d978726324a674c03d1ae51bee275806509f307cc37d4201840213e467443b787820eda373c0630dcd125623f85f90d55031624a8d96818710444454003818a000c0614d9783ea152a6cac47b02dd364e2088a6c9b2311ec0b4444f889e17226c7c62f194136360a081709ae31b046aecd210d95353e26f8305097e353a6a9c163143535060b38231015934f623b815c801300240604d3b808a34e626982fc8dd707c43754d25808a01b404140098c36002268ac06d0d9d0d5e23c815c811f0d5c0474d09995e055236fc05d0dbd33c6270819299d712fc2824cc189ee0c3a37dc6e30d951bc60fb86eb818234e40c946e983e21b8e347865103251b5e27f830e8d9f13c418740bf81ae02fa35ec05d1a7501be0378d3c8bef16ec2fb401d808e007235dc4e11a491ae62728d528d6701bc67846b182fe33aa353c2e51a81171e18c85c68d4b015c2fa46a382ea342234ec5bb1a29051e09d814682a704f40a94157827a055a0c2c175030906260ba8188829304ec0a441438276050a0a2c13b02890bc616e82f082ab04f40aa418f82ee063a183c2df060d064e0bb8192832305dc0c845cd8b7a17322e7c5bd0b9d19ee2dd8cc08b8716ec2e1430985be0c222e2c5bb0b8917462de85d08c6b19ec31a46258cf6189234cc6b30d611a5e35986988bf71a9c2fd468d8d4e1a3234ac6d70d2d1a4636b86908c431b5c31045f98de217e214ac6f1052903a637880e88d271bc434a442f8df610ba332c6fb0cc919ae36786e2847f1bac11f43ab8dd20eaa1a9c6e906a5)) (q (ReplayFast.packedGroup 6 0x2c4c02c8c930006323c26e808b16ee1ae46a18c010d1a1b1405086ef01b230b40cf8d988143000c6478035162600bc018802d17c6316c5cd84db044a0cf41e68c810b8e325a045c08b006a2c4c0508031005a316c5cd837306f1028604580351626028462d837305820de4640812d17350b061de83b307020e2c21d40a1806a2c4c02c8c930006323c26e8d510116000c64784bf05da0d741bc8b9b0006323c25f80351626016464984dd023e2ed46a581590a0a15b4616804399f6326a001c0351626010c61680a101b62d4c001838718e634c464984e500b20b0427c8c00858300d4589823f18b60e1c6398d3100b206945f182c10b7218f2160c4cd006a2c4c01881891a3e09040e9801d1736340c1fb423f89a60cfc11240a1800600d458980a118e608fc18d83171902316c1e28b9b006a2c4c08f8bb502b2123c132c169053605ba11fcc93014231cc0218c2d047e1bec600423f9926028463984e5006a2c4c0d28be3005e1bba112c04b0d4d079e01886ee81430e1c0014085871e0e42031c4e70dc1000e0218c2d192600d45898b770006311c0318679010a06bc60040638006311c03180351626010c61680d900a6324c30586150c7a01fc0f38b53010e02845cd806f18e613940d786eb180102860f38b53062200d458980a118b60c5c1908c731902123c21083eb06fa0eda050c06309a601340dd82fd17c60d740ec80a083cf0c440318d3118e601bc5cd804703762f8c35d8d3118e601bc5cd84cd0312347c12081d30039018e01a8b13005e06ec5f14003806a2c4c0018031005a316c5cd83c500a1000e0318b53006a2c4c0218c2d01b2324c0fa8053036e1834305863f0cf234843648085180213cc0f38c730666000c24d8567034a2f8c0028007192d079e6988d42810b139c352400784923532002c4d10a1d000e0218c2d19262a2c54481f5006a2c4c06c806300a606dc306860b0d92183c32f86170006030400380050112079c04286790c7e2d4c23382bd0a86173c2fa86fd180205fc03b81a517c60e0c1be832d18b613340c482430529079e31f8223044a126c16084670b9e1bf43808653052a18ec0f3824302aa06241328497047d126e2a6849b0a9d018e01a8b13008630b406c8c9303ea014c015808700c606de01a8b1300fe04c4092812b19022ed45cd8337078a31cc18b8c5a8087324c01a8b131a4e010c5a981c10356311c60084e7036e33cc5bb808701aa1bc2679cda1006a2c4c18d831719e506de64981ab1802139c0e08c47036e2f8c01a8b1300862d4c0158d270afa064c5bb838718e616e433e8131025632045cd8347091e0f141d28c5b06ba1334176419389ce00ac06a81929a9b132c0c44d49862e0c126a0c19518e5349e01a8b1300ae06ac6004043992600d458981c10356311c6008057024a04c40958d27176a32045cd8b77066e011c63980430d7134c601a8b1300860c5c0258c5a9a4f022c01a8b13024a04ac5da8b9b02b2011c0a58d4099e704ac62d86bd1901064e0fb807f1a4e064a01fc03f176933460968c8086731a341824195870e2dda037c0351626047c0968bb5066e3202031cd690c1501460988c80808700d45898311062e1aea01fc11f173500d60318035007e31cc03683391aed00fe0378c47007e137c021403f80de311c01f8043838a323a01fc035007e018c0378c47032a30b4021801500d6019c6008b770dbe192c31f81b917c6014418a8c5b06e602c41e281d3173600e4351405180c60654616804300d630040338b770dbe0d24327868d00a20c1c1ed81a39b461082021c035007e020c1a48062806b01bc62381ad180206546168043176a01840e28c8f09c206e45f18b53006a0764351863d0cf217d45bb819303e63622021cb5300de311c0ca8c2d037207140d68be3191e300426084e1107618f433c86df16ee018c1a480431b4102fe247842080df068c600806f09d6139c6a78c7280df02fc037483b806a076468f40bf80c602fc5f184cb099a334205fc0bf037a323a037c0bf191e068c600806f176a0d0c325863f107606f45f1483b80c633cc62d83c3078a325c5cd824b107533ce698806280df02fc6478195185a068c6008063066e31cc032806f16ee17d4325863f19e6316c0de8be31a63340c01e8b9b031209241e38c969a0700ec123818899e702fc647806307860f1464b8b9b037a092c5f1883b80720622037c0bf191e018c19b8c73069a068c600804380ca01a40ca8c2d010600a4021803f17c62d4c0ec8d1f0c7a19e46908d2b04c601bc1ed8308868701841338d80817f065461681a31802018c270834318e60ce405f8cf30a061b0433c86df10762ddc0308393176a324c1f881f30322098c0374cf380c612fc674c4bd19a3316c1e18c969077138436f819316ee07cc6cb4343834630042708195185a018c032883b18b60f0c1a18c97097a34fc6d580670cf22ddc36085030ace326c24683a506e62d4c04380d70dd520ee0d18c010c93019427084bf062a35320d1c0630692018c0d18be30c9209241238c970dd30f1c5cd46bd878a2e6a324c1b1191e192403580828c9301140218c5b17c612fc0ca8c2d007a19240c48c730c7e02fc361850309ba353a324c03d062a06246798d308c8318fc3618504880f0eb46ba43fd807a13346b9824701ff1a142ff818880c7) (q (ReplayFast.packedGroup 6 0x124c64d402d8096320401a8b1316ee036461680d516a600b40a58035162604c40da817080972ddc01a8b1301aa2d4c01680d9185a052c247804985a205c2021c02b18b6000c01a8b13062e010a015c02d00560f14640402b80562d4c024823f191d01260158b53005a00a4600803516262ddc192805500920364616814b06e600340e981e917c600bc69b86a2809301240158b53005a013401a8b1316ee014c03f8127026200bc5da8c4700962f8a02ac25f0059012601a8b130c221b1402a8c8f064a012202ac02b047e2d4a024c02918021384016825f0a0d00ae5bb803516260354015802d005230041e28c81009231cc275831b0ddd00b601a8b13173601545cd8035162633440378c8f018a30b401a8b13005a00a46008b7700a6000c04a80d516a60b5424785750142316c19184bf01d60cc463986cb0d121a3c31f86511aba33c40f7823681d7000c1d2838506ba31cc33f82ec81430cf46ce4095806a2c4c08f8b7700de323c01a8b13005a014c0148c01014201fc2708d5b18e6000c3068cd7176a01d41f88cc106560252062c029180200d4589802d16ee014c00180d90dbe193c308807f023e04b418e8bb5190231cc27b864680df00d4589802d005230045bb8053000613b40378c7309d6070461680d90bea193c308807f062e316c060c573023901463658c728053014464783f7006a2c4c0148c2d01822f8c0178051191e2ddc02980d9036e183431f8007192e04c409586e91901030602881a5191d028601a8b13063a0282028c051014301246394051806a2c4c0148c2d16ee036418e84df00a2320406080a118b5030626f803516260c740148c2d16ee03640f34051806a2c4c18e84df16ee014c0148c2d01b2102402840a1806a2c4c1e28d5b1735014601a8b1300fe00bc09882c117c501261c28002807f130441d4029805206ac647402980062ddc01a8b13005200fc18e8043870a31ca01fc00303fe00d458980a116a615d40f582d1046d00a6014819f17c500a601a8b13005e183431f81a7188e001c64b8d1b17360f1c0284003800603045bb40038006323c649804900862f8c64d802916a6031401f8c2c818b130426e856d0c8220ea01fc03f176a056467d40c18006323c0218be3098201240148b531926137401a8b13018a028601580531afd02561778c5a80ab04ac62340438086182c69080491926015404a80c116ee350c6394095812a010a02ac043006a2c4c02c80ea808700d4589804300a601646a04043807e2ed40248035162600a45a9802b00fe035406d8b77185a0564021403f809200d4589802916a600ac02a803f17c6028403f812501b606ca050c60b1a4200fc5f180491926000c64784dd0142320437380eb98e603060758c5b06520302075c60d19ae012401a8b1300522d4c015800305de323a060c003191e324c30886c500921374027836f06d6141c0018c8f097a325c1dc80ea814318443628003191e324c060856d014230b2060c0491926000c64784dd0a0a33ac67440a1807e2f8c01a8b1300aa01240148b53192602545bb8193033e300204ac60b1a4201246498003191e13741c3830518e500fe01a8b1300aa01246498003191e137401f8c730812000c6478c930092130426e8035162600a45a98055007e31cc04a8505193615b46168567005601fc09380d519022ddc24782db19f617c40ad85d8812b0b7c0ba805500561b0c36086c50c7e348430886a3060e01fc080809506d900fe01a8b1300522d4c01f8003191e130401a8b1300aa01240148b530056324c26e807f0c1a182c308863f0c2e1b14351883b0a0a074c616856719360e1c5bb8087018207bc16d8236809301240508bb481d70e0c21d404980522d4c0018c8f006a2c4c18e8c73064a32040248c930c8e13fc1c38c0116ee015c0fb808707aa0892050c003191e00d4589832519020c8c62d811f0d79022e1f583e90875012601a8b13007f03540ca40298006323c01a8b1300520c74192832318e6320462d808b09460f14323803e8053000c647804917c6130464984dd014200a4062c6110d8a141a050c0351626014c12e4029814200a46398035162601fc0628c2d01b20652062c003191e01245f184c1014200a46398035162603ac5da80c50116316c07f8b9b025a320419883f1034503fe023814b0a7a090407f8d7281d700d4589811f024e04945cd8c81188e052c24782d502e1031625180351626191c640812d02622e6c6238047029603ac12a80fa8093028401a8b1300922e6c0c68b7700a6031403f812b01b206ce62381b3185903160c68b771926000c64784dd0c16184412c86c90d8a30b42b680c50a090b060d08c4684bf12f43414049809209765bb818d80523682024c0490142063412e8c2c831b00d458980531926000c64784dd0ada07d406c807f0c1e184432f86c5044633ac28281d318b612f40c6825f192d09760f4825d0039096601a8b1300a6000c6478c930c1619e40cf8c01044b07dc67840a1805231cc01a8b13005e00c45f18c5b09b6022e19482248097052c075825901f500a601a8b1300b2324c0018c8f09ba022c014804b0092011c62d8be3173612fc6c28c930006323c01a8b1300b2137419c8003191e324c64d856d185a159c25f864f0c8a340c3518c4703a60b5c11b81a703de33c4600408b806a) (ReplayFast.packedGroup 6 0x3626251859a9b0b34b4461895b0dd227b200bc041002e03ea654c6f5195204ca6bfc2eb05ca0f3a6baca0f14f6168c5344c4d872a0c2c1d240b1802a002c05845b58b6a31326b9c467057a05522a6c2bd0a9935c6228837b08720f5a6b4c2c71962330252bc52f14ad358e2a082249abb11e406886a70ac60fec678ccf1072e13ea051c0a3011d052e2c4814a9ab70ddc2524b5381a2356a517cb5312de087c5174d5b8ab208226a4c8e514ea35243758c5b198535661798cde8d771aec6a8c15900a1353e2f78c0e9a9b1bec2e8456186b2101a2aec55d0ac212e26a5c3ad0836114417983ce8217043c08580269a93264404c88e49a8f15fc3224d4382be28c26a0c067010534b61508d2c9a7716742054d378736296269ac2db167934ce62d81e483f70aec32c81fa9a630ac41644d2d852e05c2693c1cf03c1261e6708615130d346e2ce85cc9387271c4a386e91385345665e82c89a1f32f465d4a1385660aec5094d0d8bc61c0a681ccc7058d33f665280e4828b026c0a24cfb8ac6082a640c2bd08ce32040f54cad857a32b2033c06900cd18de22486369573048c55c4a5b94b62ba2679c0731a7933c61aa839499df0d2c0414ceb857233a2029c053197d32b61018205016e1504656854c96772cec56f80d516c5141e188850699d315141358cad995a07aa670c463032508ae1158c9284f3044c13c4cdd80fa0392668c46f0b5e325a660c4671a2d329e1558283058d190e321858e805711e40154c9b8b5e176264bc5550bb1324e2ac8ce094b72d0406a8b648a0b149c52d42d78a0a0b5a038c19d0c4900ae038802b1625323e04d8ca68e0715540db46fb8df61c0a640ccad02a910c6218843906f52ed62ab80b283cf07ac0f3854c945b158c516426b88ce2ed20fdc26b03f5181630280e280e7033c0394c738572055a066c44918e6051a064c0cd019131ce36a8cba98b71954318438b85e60e2a62cc45519891ac608d815c82a732c40a9419d998e0b22065ccb1059101ce065802680e30674358807106ad00ae01586b100e605723c1ca7513221ba447240c98192009a3bfc77f0f0612e2623c525130130b619e837a945b034467345ad8b5a28b2302c6050ced300666382cc97c7086c3774bb5817a055a5cdc4a7094616da29dc53b1a2d2dde05b80fd1a79019e033835696a7088410d898e962711e42ec4a8b8b1e1b6c3304a89842a1652516c5a90971217e322816e8dfb336c11b46e78a5e1b9a37dc607058d1bc631786248ddf068c69986f7051a181c16441e98a4607a2375c44906091ba633d84490daa0c12373c09d03c91b8603c80e48c1b16f468741938576064a2fac4cb0c1913de10a84f6875701742fa413f85c60eaa074c13f01d10d4e17083528d7b119c35e4095856e0252014c4cf0051184e19086128c47188c2e046a788ee1a9a36bc3451a7501de03b86d6880b0af465786f908ce1af40aa859d01fa101236fc43f09010ee622383b88d8b111c6a383b88d7b0af42e746bb833209d204ac46301291ae610d82c28c4b111c31246a781a20572352c45f08fd1a8e2f185d68d3b17cc66d469788ba110c23f442d822634f2135c6f90ba21734216826b0c311a360ab803501c51a0e232810502a919fe20884828cbf11fc32ecd0d0b9d196e23c85d48c9f109424046458aaa02ca320c449029118e608181528c6f052431a86f70b8913f603884fc8c5318240ab46258136052230bc05719e118562288355080d18460348cfc8c1f041408389108c1b09340c444cd807a133468f460b803634b224bc33f092d066e0cd82028b8f0ca424b45b999ba17122baccb91a3d153e02c867d1a4235222a6c46702ad150e22485c48a7732c416345058caa19d21f4cca31069088e1f4822289f315ac0f9865b00c5135e27583088813135c0228341081113b627684f71096084c43a44f7841e085c42744ed908a217c10e8858823b133c08e853a89b7027c422449b82fa05fc0e4449789ae10261b882fc87ef193c346830887d7011402083d0818313b406043e98c7e197219dc46106750f5602b8062878f0c442dc43c5855e0b1a1dcc09f02910ed62218132872304340888026871f117c2de813b088617e21c5c3ad08360f421bcc45d08be28b21b9c44306090dbe221830519aa11fa1b6c443060a0dae66a848086c718dc24143618c4a1ad219dc157067318dc23f432d8df232bc15e81eb02ae150405b839486570eb4237830b083614fc201859d01fa34d2182c09902910b5e10782d685df10fc300869c85af073c0f242c1833209ea12fc5e104bb155c2eb425983320812112c207034e082a100c1cf042234ca0f5c2bd08ce17420f4c4450b89079e05b8cee836f11d42eb41b5884617120d9c1cf042607920d1c4450d39067e2a085d0832b0ac42e741938a8a17420c6ccbd0b8901be037836082eb1be42e8415b875a100a0a5c0ed04c104ce0798146823b12b428740ff816e0da2075c42b06cd031629788ea81430ed421d40958b46173a03fc07f06c5014e029813280ff1a54318406f8d2e1bd202ac6f30d2a0d9a029c62f0c5101460cc82028097055c021c0e1006b188431c402d86763452014c4d109a63162001c003071a00a2015c071040100a6021803516262ddc029802b18b600c4016807f0c1634840148c0100060e14028402d805a)))) (q (q (ReplayFast.packedGroup 6 0x119c19645b9888216e23aec2b7134d148615d875c82eb117c0ba847e8a3314645ae8b7103e62d8a28cc5210a322faa53bcd0302910cee05e833a9087117c230884294af1b540d14a43855e1a0a517c0bd18e527b631288ae880711bc2014505886a141203ac075061d263e3558480930f1054527492b967624ac54f80db1639256e60a83171839251e5708adb062a2b72495c0d701b22a3a219c43908660f4a2b2c5650e01197632e848082eb05d4354490b88be0ac468948fb8906201e21282cc8f030ac4306476788f6182c15182970bd91bf620a887e827301f409c46e788be12022e6c5cd10e51afe42a8865041e21ea32fc45f0cbd18ee0be863a8d771104221843f11b91a36220843f110d0efe2088415148502861df80a08ccf28844b983b9119d18ee0bf81c68c37118419c81548c170a842f1860588f605c22e6c85b041e21322e0c441087e248a2d9c4410b8516361d6840706fa100a2c5c441087e288a2b2c699090114ae65e82cc8a4307d40f88bf88a3307dc61345139a2a170a19dc2b90675141621c8394880b1a642414327882a01f419342c18c0a0b3214ac411145106760ce83b88367027c29381b283ff18bc65a86410a860244661418b8326332c0f44181911a022614a808881a734dc06984b8811305bc0c082a50111035622a83d081130604696808903fe057c059865b145e0354607828b04e2062a0ffc181054a07fa135c38d06ad08f6138828a83ff022437e815f0301034e305802101a507f623a83850bad07ee04d8cfd0c49074605e868c834f0aec1354089811229ea0bbc1f717d902262b280891a5a0afc06ac66713dd02260c082a901120a940c040898aca0afc51782cd0ce219cc37c80891a9e29d406a82bf02ee05ba06ac2bf145e1be40d38c2f01aa07ec4e38525128d035606a816e834f144c35d40d5834e03542928987128d03564e385450dce311c61840898aca0afc53a8a2f01120b3433886f90ce632d453c81e90b662962044c565057e08dc53a80d5145e0b3433886f90ce6022431d892d02ef0ac465a8a7902ee26420dac46f0809069e52b8505132505de29280d10b8a108c6b185d081ab089c0ff81fd034e06ac0d48c4b16d2310c57980d50ad22d146ad8c48818f0afc0b74089833234b40bb8221181e0b3411386710ce61be465a863b011227c44ad890b0a4a06d40634089856206645f882cd0ce21be42e68673196a303c1138a8704c607bc2de8089125e1d9c47d852503a102261668673196a19c437c8c0f044e06645f882630562031c2118463011229ac0ebc1130d4d022604485c4818f066415881950ba216742a082c102b2082a044c1ef0df217340c8864d0c362a1c2de85210a3214943c080d10d7e2da411e805d018e022430c417783322fc413182b10b7a0afc69689ed14ee0b1c33886730df217340bb820d145e32b459b892b0a82346c370417783de06443258cb50cc6201c0bb8a87181e089c4c781d703a317042c6858b048a074435f41d78a5614740eb8d6a8b9b139c27485cc8d7f05dc35f819083af08f42c581d70c3107ee2a28c310df2144c61781fb130e295a0fdc5bd1422264c0e781fa930f14944c34d4d88aa101a058c0b11aed350e0cc8ccf845e2d4a626c46f189915960c08d4302de0a5614d8180848b194c14a824503c5144e66785130ac9311e1c6842c94af295c2918c4694af295c4c74d49850a30040994d37803e0064069426f850209ba661c51703d9316e15e8d68971b089c0cc8cac966f089c12c4a13856235324e1c2210bed079e65786f903cd268e10c80e08b67283c04a85b2918708540384783850a340c099418b871a34f20c0c18102e102a60c580a903d915962518564839b041c0e646e794ee338453546bb938a29d410c85451861060614c81808c6732bc37c854d03d602dc3194667850a28c231dc2b108ce0b243388caf0df2055435e80fd0b3a09f2319c541041516ce30a8a688b0f161c2d9418182e20a740c041b38366316c1dc45a98c66050a159c19904f908160cc822d056618ec38081eb0a820812159c22d04a3153405b805083af075c1284181830205a2149c21b059906060c0817084870aac35c418194f2060415941e183322d4a0c0c8e5132206040f086eb0c6a1bdc0d18d3683c31e0c2f441819322284c35d8293046a271437586310caa188404c8d2d04220604286850903c233744ee41e1839e1bac3188655013208440f08d2d0486196c2d4859b181e09241238b3f003a2e32121c1cf04221bac3188655013234b40798b37048629ec15d86668527270c10881cf1a91090e149824303c1060610881cf03020782370cd5105811aee11686ba856726446cf8d2d0566268c4618211039e026437586310caa330c3738da113d90ace6cf89c5141e073c11c82b311ca199e2dd813b0c661baa0e6c2b70b46199c04a418183021b840e64a139a5a26446cf8a131346230c10881cf0dd6361431886550dce36826d1c5e30c89284e6cf8a1311ca264404c86eb0c6219543c18645138608440e78cc314e9284e1448991138a284c0e788e50b7604ec375862d0c3208e45074bb58bc62ed23c1c5e30f05367e1168d9e9b430e6c4f04d9f99261e0a029c0f300a5367626a81ec966f2cdc00e8b889b3711240994d9985560b1a0f3c2bd03cd365e31286d503d1) (ReplayFast.packedGroup 6 0x17623aac09d013622ba3a7c883109a213c291885281970abc10a80cb145d16ae21f8c72858b083c16245a7882211fa25cc5ab0b4e12e234bc4110d2d1d2e2308a2e88070c2c2014747856232da3a2ca5719f11d060768bea8e7732bc24245758562157e22487828ab7157c2ad84b880af00bc02b85751b011b7600385850c7a1b742d2472f81121c9238ec21b18020c120a4c0dd194a0522085c4691a45004e009810a8abb004c2ae470f802633ca039c01300e5032600980c88b5b004c2d6439180260e42351c01319c5164600985908973004c25c40278026009a341c5e901110096220845f004915962b2868312ae148c4ae46838a5e14944f1456593ce258429389f48a430a0c62d44b597f218f2254c0451a39116e1428668879f0eb420c83ce834f2a2465881a681ab0884689401b84360b22009c01b0e761d54009840d1706004c206845b01f2035222dc01308f612a425a88010b36116c23984710ac910f611088fa802714843eb80130e7611ec3aa872f10521a0c351876f087a205a009c72f00261c3c41140138562117c00984410d4a344435a82150436181c3ca8789194e2cdc3e0470f8e761d54158871d0e1e0b1c202c4050ced1cee23d85211b191c866c786aa8e3b03e460f464f858e10fc3274207841a081a341c80f00261a8c34180b28e1f14843eb82850f5d1a0e29085f30be211e422d4363857a1a0c20883628e17117c0c94601857632b20bbcb6502ee30c22b2c80f0fde2004414876f06561f82290c29d053634da1c4c525184d0bae15e868285d3180426240258c021712009c0130037256c40740138a820bac00982e919921e042a082eb0026006c1c482e919921f2c3a2845f004a1202174c2eb05d20aa467e42e980360ba21c4c7210e161c7200dc01308be0bac2a0838900360aa40af8cfd0ac9006e1c4801308be0bac2a08cc90e1e1834240873b05761aa437c845f0a421e640af801b0e811cee23b882c85d3004c22f82e9090115962b2852183d614842e8401380261a8c41442e98026150435486f905d11cd60ed8b328e1710fc3c04457928e0ed21c4c55900250bae1cd801285d3174415882bb0ab21e42172c2af1639004e1748d610026123c17485410026115c2b182eb08ea0b9468f42eb901e11d420682eb0e821c2c10c8171053a1d5c1c48523183a1d2a22bc2e908ea1d3c00d881b05ca004a1c4ca8709050ba6009848f07120ba418883a505d63072174c38905d20e9466f874708ae3312174c38900261cd439d42e585d20b9417583b701422d3239ac397101e103424186ab196a20b414d87350e9e1d2c0f487568e771cec0b8475983ba052239ac01b19921d643f9845f09021cd4012c6f10d55004e3b1873b004a004c59c82a301f520b62298cc48ec71cec69b47598eb220b239dc38918b11c3e664845f0c1a120415e86ab0e1e1cec3788762970711546bf412b82562e0a334ca4319620f1221ec22118e610f4334433988220ce45214d638822041430d46a38d46358623a8c58884b10941634d5b8c161c0a6a8c5db0e051a8e3518d4f857e181269bc7551a3f006c41146a388ea155435187d699fb110421f87f299bf11646624cc9888610fc3a541d185720742663ccaf145d32de14282c681ab0b9417580d4983f0b941758597169b114c1eb4b498be2022259cc2e505d6114c1e8445b88b6331252bccc7028d251e66a84828fc70ac432f475980361d623a3c7e300361d1a3f7c415101d131e60f8bc103be2ce2244c4c709111e960ed84cc8e2f076c65e4713880a1bd236ac471087515ce65b84828037256c00d42e7890e10ea0ffccb9000d006e00d880e815f1b5465f402194ae0ee200dc2e500360084355862f196a32fc3208cbb0a8603b4048858919910086241840d19bd006e0098141004202bc67e8311074a006c0ff87ef0c4a1cba0ffccfd05ce18bc31a86ab0dee120c2a1831f06261fbc1af8b490af62d3200dc44900361aac240842b0fde1cbc0d2c07f0c49006e67e83110c5e006c0d283b50e2d006e00d80130105069665a85430c5e190467e82e705ca1d9c6288af9063a315c2b9857d18be251c0ee80db0e260bb40ff81a517e51c5e38b86250f49251e17382e5183215ec4a34629857218a268dc2170b293456224806f0a85337e17282eb19be033468a426f847209ba67eccfd0fc20e7c40b8d970e5d01fe04d807e9a2b11446bf4cfd8fc20e5c3f7495b8916256a67cc2b1058d200620888008dab1b542a140cd8b1203b40664cc98a2e35c24adc4871989251e4ad8946898b149422085c4806f131401b4cc38afe330a27cccc90a8505ae0a0816a85db015c27c4037806e0bb2665c6c319ae12fe25f83231ac10bb61af82ec9987124c2f44cbd89d60eac65c84cc8913076c68f408b8912022a449c5230b71220e65e88930a5e220a65ec5270a4a221a65bc4251b3132b62a2860c8c5302f43144c73855e11846894c478a4a16e2314c461088218a2613c4610b7130761aa8cf8982b00f40034bf99a420c225f5c62f197d1bee37d819496e3117c2b2819496c711a40ad465d88be1972311c21d0a4a188a5aec103056a186a59dc44b083232da0e6c23903992c7610e82c895c30874292818d831a0b22543c56f0c061aba4d3c4431069256e4ad8323063a30420a2c447028917d601c85f4865b)) (q (ReplayFast.packedGroup 6 0x1dac0bf8633057a19c437682c90fb20e643ca4049812a1d0c3bc87d10e321ba43ec4023845a006613b804900220b5401182d100321e3a011c117009208c43da401984ee004416881730022012413b82d505a21c643af80bd0022012408b827705aa0b443af84b7095612cc25880d30032008c08a810309262d620a9c2cb0206054a1d1c76b1a2e1ef216ac2a5012909de0248277054a05c213bc2310091045e024823104ee045c0b84277854a012208bc0490022045c16a823382e60a940b341178022045c0b181738cd21f4a08bc17f0032008c0b9827504ee16bc08b417380920a941198011012a0b440b942338466012616880491b2a08dc00883a10a2901262ba85b100920b4411b87190ef21e3c3e7820107461f22024c5750b620124295873f02be1e3a2d8c01105a21f62295c575009214ac38c815f0e0d14ae1688575046e14ac3bc457f8afe08da024c47b028201222bac5750cf616c415f8237002208343cb86450a1a1e6a2bac67b0b620afc11b8011041a15d43c586450a1a1e322bac011041a0ab41648673196a19ec2d882bf046e18d435c81a30c8a15d235cc645105518d6286839b0c6919ee0088669057e08dc28ac39b0a2919a60b080948b630b6c11b839b0b6118d63f8843f121516c616d8011103e16c438c87910ef116c616d82370b621cac5f187868b630e6c3f5457587361fd2295c20107361f2228ac4b3096212ac25b872510221e4c3bf82010fd11436220890a875f03f469d40878a461114158818c80b711040c6400980b6021c00442238912076c111411b875e3072007c00f0016046a27cc21d0a56171224dc2af163a1d5c570414b82960ed2236c0130d4d10de3388673195e18bc2428123028d10965c8811f15dd031e23d80c6880700ec17841cd850207321e7c5db086d042e20c810a86eb112c1e7414f829e0dd400643fd875a106c201436b855e006a169c42508fd098610682d316f607c4602401180221caa0cac44714ed05ce0b981950f1d096e22f836a84af0aa40b840118552004412ac29d02e100461548010848f096c145419585721d7a008c29d0fa60e84008417d991e1892008c2bf02ce0654008827f059a19cc31783990ea218943f5401189261e240ca82bf0962004401184b7054e0a8c07d817d1726303c5a2873d046e026404e87490c2a357435385b10f3105f6011801101f605f428a8b33164e091c3d54195853a0a9c38841738f1e1c643e8875f19d21f6a0a5c62f0d561a5a04ac0950ea2095440f826107fa05fc0be81950296095c13b85af02e5095e0be82570eee00842ba87b907461eea12bc2ab1b3213e435c41958dde05fc0be827504ee16bc12b8195041a126a130c0950956004401184b7053e098212bc2ab05621dcc08987c4848716241214255812a12ac0088023096e098412a825716750ff604a84ab0022008c25b82618b3603ec59d419588920b2427c8512812b1d4404a881f032a0984236844910260ff43c3829f0f563524110872a87fb112438e872a84c30a143d5829f0f0e11b440986e90e5506560ca85e10e0606560118019022e0afc0ca826104fe1d8c1fe426188921dac15786690f061e9a0cac50d197e03b4130858919761bdc30381950046006408b817f04fe09d465387bc8a1b008c00c8117057e05fc31a86f70a86065413f8275053e14320cac29f032909860be8261053e09fc0cac195055e1da43ad8575843a14ac33d419588920b1c3398cb5032a19a43b48ae10eb513e62c486730e8209820cac77d0cf61fea0b9c7350f19052e15884490d72052c3a240958ea212c40b984b70b62025441282b10e0a207c3fe84630e6e15d467c84f90d7219c426186f90ba2065428885a10b3e2a2a39bc17f04fe1e6413d473588921c7439b4095904a1bbc67c86710df20252377c2830f7902563fe80950f7911b62f0864484bf11b412f45398b3a14fa286c50d050614e235ccd0f058d18ee5868baf023e2e5200fc01f0e550a1e220847e848703b459d40ad8132050a00fc0ad0546207c24d827f003e02b414387870f7a090c339862f0dd60a843a84287859e1f4a056c01f09360b3c145401f859e1f4c24d828704fe0b3c3c3821b003e086c154814d103e02b40b0880b059a1bbc33987eb196a13141cd8812815b12ac25b859b02de1dac15786b90ce232bc5218b3b0ff9007e3d580110046007c05685150ea203ec0798b20893718ec24d8011003233ba393c3f308411c4639a87850e22087439347358e321f4410f87788e2b04845c343fd8ede0ff2286c77905061dda1fec79d050a1ed2169c54102ee07d40f98b5e859f0a743c382d305360b3c1fe850c8a731f0c29287ba8a1b05f42868735168214360be81df03ba2f3a1a2c34503be07745e543fd8022007c05643459662076c59f42cf859e0a6c14b87070e621c542248ca90a850b3e3cf8345059e126a1a2c29b052e14540e28011003e02b425984ab0032008c0be808301f60c4428683450a722d1c5978b4307fa2c923cfc2cf0c751e660bf8019004609dc08d479585921f440f487c88f0b086c11087848f231f24100878e84df168c1374773855e0ac43b947898022007c15380ac8edf0a04141879e8ec705fc13a47578ce2108c684473d8eea03cc39e45338b5e0fea28ac75101321e1a21bc5330bae10dc28a45578aae) (q (ReplayFast.packedGroup 6 0x81e14d8168834b0e6c5294193924e040c506416b8562085c655819282831e044858541040d01fe2f28cda80df01bc03f81410b2d03362d7813c80ff0e3c295806f053a20840d2840d02d6104420a88050fca0eb403f87f71a9603346ac407f82d60e3c03f873882d705ac3b6806f053a20842dd852b088604ec1c9828f034a14ac22e84150b22114c3f341a58a5601bc22182e305c20a7441085bb027612541c781a507161ce403f86150fed069614e882105ba01bc0a081a502d10b76295806f08860b8c17085bb0276125422e82dd05be0e4c1e783e10fce120c3578691064e114e1cb87dc87c30e4c2c843cf8a5601bc22182e305c216ec09d8495072611742b98722872701bc03f8da307c21ca203fc07f00dd05ae0b583930b7620821c9c06f0a56110c230813b051d05ae0a8806f053a05aa1c7c52b08be01bc22182e305c20e3c4c7438b8a56117422f8804804f114c01385c8836b0eb40da42918aa20f3a13ccb13075a11e41c9835684170bdc17c820b0ab605cc6788b12848f0ab4461416b834a05aa037c06f0a5505762f98088827b11d42aa409588e602540ae406f8ea601bc2ba40f98a4a13e2037c13d0eda03e4413815f04f2104420a87df0ffe1f5422a84b300de0e7c40a406f8b7e069416e856700de17cc3f68d1905e60e2c1238d4a827b11842dd8441027a0a3e17082e3085e33b207cc0f904f210443ff40f984f2103420a845f088216ec17182e109021aa435586b5085e32d4303828f027a170c2c48455075a0f4c07c829108be110424086a90df20b8417185bb085e0a3c29c85ce85231d843d0815f196e1f1a13cc2910ea609e429585ab0b62110422f85bd05c60b842cd8499092a0a3c32f859d088211fc357869105ba0b7c28a815f064e1d841d685ac893316f422085b108be0b8c1708495051e197c2ce849908821c6c23f86af0d220eb416e82df064e16b43e3449988820b8c17085bd08be125423f86ab196a170c35a8607051e197c24f849d0932157465386d90b1d16c6220845f0b7a0a843d485b10eca057c2ae87cc8b6311042cd45ad883614fa13cc2910ea609e42d5c82105521d4a2c8c6150fd90e4e1c9840a8ae7185438f42798ffe209c29585910e5a09e43ea815f0ed909e6295876d04f21eb4142843d102a33442b987be84f316ac13f82830f7e16bc13c45ab887a356c40a45558baa17642aa85f28aaf155c2f9459b85c60b8409e84610929164623085908b2f06940b84591827a0b8417185bb088217e4355828685231d4c295829b0faa0a4422085748ab7156c60e457585522082148c45d08fe1ad430382e305c20a4424a828f0ae90a46148857589660b1a2aec28505c60b84169828f052212522adc3b100e514ae0d2880c8a2b057c38644b78bba336a258c0bd134506960d284b70fa906960b28515096214ac22383a1034912c628a875300fe0d74258452b87421d320d2c7290e9a0b7417081a4896312dc38f870909620f843994243996a18bc65f8243197512de25b851587321fb225bc3a1096e2052123c247187112de0378821055212da037c2dd05c201ba25bc4b702a235ea25bc4b700fe1cb21f0c2dd05c20f82281c38518bd12e6110807080df1114291806f03d112de3b681610ea512ce142875305421eb2258c29d0e3501fe16e82e10c4a111c03f44ab8b2e10ca242c221004511b6291854287c3148c68a43a388e6056a02bc26d00ad0e4623a8c96819303240ae42d582be25ca168c15f1471018622a806107ad0b3e22286e6859703cc6818142844f0a0414189d680a3089c028427d8aee333213bc43f0dcd09d669689dc8047148c011418f83e201740c74233849a190c0c442258982140a008c01108d9082e008855a833f004425c40138022004a0bfc0110ab905ce008870e80e7004403940c9802203220a6c0110b590256008839080c3004435140278022164200fc011004d00660308d5e8023006400f8299012a00440b8409580320a9400f40118022006400f8095046504563058644812b006414c82ce8093345c65882ca804711140c64019804608bc00c4023803200441068049012a1cc440c8023044e1f640a6877102e620ac068811482e705fc22f82b1059219c406886f9033e082a0a6c78b08c232cc2d582e5016e1fc43388677195e1be434c84850906045441586150d7a0f84401411582fe33ea04ac049012a04540a68095003208b43e8414d8032089c11687790fb6045e22f8c46822b012423d801900220b4434e4095812a012400c820d022a089c0a682a1022d05362208673196a17140a6852512161e320a6c4411216207208bc2cd1a620a143d9411580320afc024847b00221a72069c4410a4a1b4a04acd4f0093025416d8049002217ca024c09505b600442f5804905b60044119404985b6004425584b700920584150859b029a034c3ec87710f62116c59d880281a7004416d8049095612dc0a682a10b36058408a80d3102504563bc875b0eea116c59d877c81a70b6c00c872b01a60a2c3b587d304fe14940bf84f90936108c07e8cb304fa02dc2e9822481a71f4c3b5817f055e126c1728ae101fa19c42118275195e0e8a04ac09519b6006204ac72f0022083401180950fb620ac40e86690ee60b243398cb503d20e643fa40958e5e0064113801100460064106804902c2) (ReplayFast.packedGroup 6 0x15ec0e5453988f614c612b85f28a570a2c0e54529994e21220e5c1c910fa072a28ec2610afd09e608985af04f1146e37e8899065620fa28ac59d0cb9144e4488893112d12ce30a83a480af13a402b4261853212ca0bbc26102ed04e6685813889f30dfc6a644e3899e36721f5c4711935056e2418481082a117c5274069875a0fac041806900da056a06dca5b09c62a9c06d8b1e89c7296c06c80d71525130e220843f1371130615582ad10ad09ae13580b280e701cc24e44b3854a181224ec49d014a007a24fc1211881089e24f82271401128611082151391127e113828513a11276047801e89370aec3ae4453888210fc531436189060d84072444598722bcc18b8c3c885f09245ef43a3875a11cc1d1840b081a167432f442989c616cc2e280d50b0a1b321c9c06d1b4d0e2e65b890c85c70654170c29d00dd065617183a105c60e640ca42b3812233720caca6d14a6222c03782e314520acc1548195056212e44704195832a336c5394195844217744718625097218c4317828d0caa19cc0f282cd131a0a140ca42b3911628a417082b286a702f40a942e382e20b86154806e859f10fc04e852705c21b7c21583670d36181c32b82ce85c31aac35a86530c0e0b3e0f2828d1639079604e852703c90ace4df8a53048e238212ec62519aa0b3a105c479183a0ec408d820a8457178c12e41eb8882120466981a2831b1184304874a82a70abc0a9406f80de29c2043c6f10c3d01be049839911160694043809300de08ac17082e306a6063410682210726156412c418d91160694043809300de08ac17082e303de0acc2b3818d17c6294a0c6c2b1059219c437c897f0ef623e422281eb0d7a0634289851109c61614294854b1aca1272159c2b111160b243398cb50ce21be41a9839303d225fc48e849b0d7a03f42ce82b286a70d4c5f18a050a4224721a9c9690a4223e2171c88b02c204fc21442e194aa2f8c4c6422b9116097c171839304420d4c11586730c5e32d40f482a105c22352115c22b05910b8e12f888b07260584171842886a710bc37b8607059a0a144f4408781260e6404342038986163c36d8452810f0694043809300de080c44583a1093e294c1c58352893f088453789250a422e3450a438b85620abc4944353859219cc65a86710df211140f4818d0a261fe453789250a3614a40f586bd0a42138c2c285a50cd6114a101c25f11160a94101822114d9080e4708353055e080a115c2af124d021e037822b012601bc0d280871115065614f89e8810f058451680d1032a021c1c582b1040701c45294195841a08841018a5114de237c0cc809b0562282c1418194810f235446f808711c50e3e211816a80df0e3c1cc8092801301bc004449d80de189a24cc06f094112560378d6a88a701bc330443380de17ea1c7c09307420e3a214c8d517c6229a1c7c1a5071e024a1c9ca5117c626221c7c88b071e10a4536839304420b243398cb5085f07a45294393855e0ab4482438f91160e4c1c7888a885310a40b088de885310a411082c90ce632d40f4816111a910a61568161116d0e4e5288247137906960d2839287c30ecc60e43cf824631f21c9c09307320e4a1dfc07d01c50e4e1c983a101250e4e4708a531116365c536438f9b2e294a1c5ca6f1b2e29521a9c9251b2e2472193cb3d05b62d52147c2190bed078e65280de834b024c0b28a28806b153401a80de8087010c2a641898bc21c0a0a0c48f161903ae249848f18a9034e05e80e10c3a187c657869301d628ba049c09314d1025e15682c30ce616ec5708525039e188c2148244812729c414783270126222c04b8be30349025e152898a812729c419382650126222c220821b1216025c5378be314a235740a040978436110457080f901a61314292828d050a1bcc37a86550c061a640f281e30ae2120c04b84c10312137420a8cf68283222c5f18141137a294454486770d32120c20a839714810506220835315c1024e193888b14e20a3c0498265071603441c783bf028226244c682210a190506220839302810efe5168d5d12fd0e3e06884410d3a0e3c0a0c14114dd0e3e110850d0bee26342a08ce687170e2c1c7439384420a7c28689eb14aa0a1421e8415072e29121c7c38f054a26221c7c39311160a944bf8959050a10f420a838e87270e4c14f89448727222c54486770d32120c20a829f12fe0e3e1cb89768717222c53684410442148c0c68353855a26fa193c09314510bce10d890a851f05c4049ca6904ca29c4049828f02be28b45da888b1aba238453682e38dd2365c4bf428f94e2099444582e302be0a64147898a85c7024c538826502be0e6c115813f11c10b86375862512fd04fe4c5802114a5024e53882650126057c4458d0d027e23845368d9713d2294c1708456827f3434470888b053e04fa170c397077d04fe4c586e914d903be17984210865024e53882651116024c539844114da18044df409382be29cc17089bf03a6110422f84810d5632d431786a90df2159c2dd82bb0c1a173c2a388e1027618943208cbf1976150c04980ef0986161429886c706a604fc21742e18882117c24086ab0c5e23841b68625073625fa147c28f08be238c3748a6e85bf0a0c29d42dd80de0af422084810c1a1aa435586f9196a1af42e185c50b0a138c261851d0d6d0a3e623836d11bd))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5410f8d34806f146c12d815f04ba00dc04e8055147100de43d845f006d0976130897284b70984261845f09f9068e28d81a30552098416a825b02be28f443d809d00a9096e22f81eb05a1068e0d18261087e0a7412d41a384c210fc261845f086e0e7c0ad86ab0c5e32d412e82bb034623ca261c43f09021aac317825d03d60ee4477425d84ba27b444c425d84ba130a0ebc51b03ae00aa12dca3b04b6199a27ec4fd150906760ce818d851a06321a8c8fd0a5e24ca070c527043e0d9c070856f06a202dc2a08c4c8a3711ec0b785158536364227cc1a3142d13de27b8a84878b27e40d1895e867313e419c83c50c5a04a439d44f999420ce409783c489ef068c4cd44c982660ee44b044c182660ee44af447182660ee44b1422b88e208aa062c527018911be2978a82857719041dc899c831b0ee404f8d3280570aec4db818d057600ac14e84028657110c46d418d857600ac195888502be0634490441b8e261312195c32b04c20aec01588851306106c214c29d14c5106e52e83a38dd2236a195c02b1a1a0aec532841b057600ac195802b0576106c1d1833b08510e8e15d888486570e8c195842982be248220dc02b05760984686888514ca260c46d845f06d90cb64d0813311690aee21482bb08360cb404e89cd00ab10fc02a432d88360aec130842900560cb4431441b857609844a542bb887e00ac21482bb0836063423782010982057c49b44c1805610a415d841b08de080453f81b311dd11be20d8261133211bc0af843f031a23fa237c8ab1b2e265220dc2610616225c196c1eb08c220fc0af84c28617098442842bb857600ac1858d0d139d0c2e15d8261085210fc22f84810d5632d4182c9cd0346252a15dc261085210fc0158d0d065a106c18282bb06160e7c4c3430b887e09dc355862f073e057c27b841512f50aee23786fd11320c2c1d682bb0a2a1002182c41b00563434214830488370cb40158d0d087e106c28d818d075a130449c853f0576145220dc32d005634341308429087e120c3578621083606341cf88ff0402084404e8cdd1235106e24186ab196a1aa413084291086132442882ef036a2102196c02b1a1a10a4206832d060b057c24186ab0c5e098421f841b09f227b4182820111e513e624186ab0c5e10fc12e84f7860a080447744db8c5e1894455425d915609744cc441b84c2130a196c40d087e0984241832d031a1abc310841b1232151c47f432d9b22103424186ab196a00ac686826108520cb4264c89b03462152196c40d09061aa46a6883f06fa0cb2261c851112e008441a44c1882a24621d7c5230a4e2402196c6f9195e11bc1968d730d7a10e41d7449b8936026c04e88a08937136c41744378eaa20dc04f885488530a7401544038882298a1d1c415147d0e2e090872083cb087c0f242cb850a0b2a19cc443086d0c361868538834b16fc0d2427d899e09f20a7c2b7029d0cbe1978d2484df1324201426b88de16320a7c10704dd039e232833880b7016c35240db88820b4a067c44305a500de13080368013039c004405b8d6a181c14f838a806f053c439402b9b2a0fe41ed803704c2016c26189cd019e00ac13180db04d60ac422f878116e21204669842884d726ec5f1894e81b7211442d84f910c900ae01584c110ca117c2a840cf84f2016c015886080b7098401b826b00b6033c532850d042a1732067c03704d60ab402d80cf085a11ec0b8811308820fe41d182ad04c2036c42a86bf0935033e02d826b0882098401b802b019e19cc33b8cb50d321714240845f10aa14bc44440cf842614a202dc3f908f603341358037055a09841fc80cf0056191427b874f00b509ae01b826107f2147413580db842a036a135c89b0d1a09ac429451d87f211ec06683f90056225a27ec8f113360084532403787f2162c01b89a9135e098442c893f0a5601560f581a30a5e10ac02a403787f2162c23d8261006e1474089842d02e213f415d83a3875a0e8c22a808489fb13f443d403784c20fe423d80cd019e00ac059864510e621e44258541006e21d22a8c02b10ae216c141864e8a9b0a0c4b545478422027466e451d805621da27cc45f03d5126e297805a84270ab4109426b841e242a109c20f0591053e43c81eb109500de10985f68057098401b8973029e00ac13583f988f6095a135c45f03d628e2015c261019e00ac01b847b10be095c27e414f944200de130803708f6147412b80db88a6036c4858a6517c62a1206dc9990a1a266a01bc02b019e11ec42f402b88f6095c130802b019e11ec2c5817102de00dc27e849b0c1a26b42a28a34806f13e4059402b84c208dc067847b061a00ac12b84a508a630bc2a38a650a1a298a015c47b04ae09841868237019e11ec2528c2f02de0e94135865b016600ac188830b0d660fe41bf8bed184a1b54365814f0d12036c5a08cd7068200dc60c45478a8e0b3c5f1890b1505151e21f890b0a77265c291899c8a7314e44d5821f127d14e610c821112e114ae49f809d1351147610d8215129513f651e89b112ea0804512430d844213dc10d8948819f033c23d839f0a61033e23d816f0a7211ec067860b0a8d033e29c857b0a9a033c29d851d08de0c3429584fd1aa9153623d853b06ae151a186ccd9061a14aa29dc5390ece14e423d851d0a76151e12b85ec8a770a2c088802b0397) (ReplayFast.packedGroup 6 0x5d45038441018e1ad43038ca7144105d60a6815f0409033e0ba82a9019d05d601b8175003e0b8c01382271442104422e8a070556100c1694175819e057c0a6c01f05c6009c01b84111242281c2018b5c819f009c01b801f019e0a7410140cf844e294c208845d140e288415580cf11b504de2658232804f009c150801f026e07840ca8411029a00dc0f5813702e9078609b8027006e007c0ca8a21082211741528a6313ca22144c18287050a067610d8806826f04dc0af8026826f04dc1508026826f04dc6ca414d9aa2039a09bc29d003e00dc013813700de100c06386ab196a298c52e84c5054a260a09bc037003e096c5298137088217042c5845b13cd04de06386a9195e0962013c20505460814073819d006e007c14e813711aa23044668411050a009c0f088d8804f176c14880b30cb605342a98535004d04de221813714a5067610282a3040a00dc00f819d11aa2274460845b053a23320cec037003e110c0f7819d018e1aa43558caf0c5e04cc109419d943a067448e41ef888608140738037003e177c52980c70d5618bc0f7802b19b60cb212dcd0d01cd0816102860484b3288452189208427274c52181ee840b0a5c101c6bb003e00dc09b806e83d72974442822b13c9078621e883083af19dc0d1c6990cfd05d601b8a2081cf039c1548453006e29940ba80e7006e007c52980c70d6a181c3a382a113c905d60ba803714c905d60738037003e0b8c040892102be2882073c0370656007c01b80e702ea294c06386ab0c5e0a8c12d417591b6294c53280c70d5618bc0998cb508220ac43f181750b3e16840eb8a6303460a7c4c141d78f46279c01285c30a22080a0d1c2b108be344435280250d5618bc3ac40e7806e0cac01b80e7026e0a5c5104137818e1aac317825a81cf007c01b8a52818f11742d3403781ce0aa401b4055842e224201bc43f003e015415f8037032a104422e847f0d6a181c3558cb508f6068c06385f319b604fc2ca8304818f068c02a82bf006e031c23d813d087e007c0ca841108ba11fc35a86070d5632d408a8ca7078a0a1465b82cd055a08341828b530d4e09cc27c813683470a9407340c7818e015209fc30d09d904de653896a81cf353c02a405b855a32da02ac01f04c201543028195052a0aa422e81d680ab016c0af829d087e00dc0738261026e104422e847d0d56343414b80548187087c4b94055894a003465a862f087e030c02a81eb09b504de00f82e080b7039c23d816f053a016c00f806f053210fc208845d08fa1aac317862505361294006805503d6224c45440e781ce21da07ac0ed01ee03d409b80fd0191039e01b801f11160a7422e8d0d0a25030e26481330aca150a02dcd0d006f007c01b82bf00b604fc0ca867f0d6a181c10280c304b20b3410d899a8187030c150803700b6068c01b805b027e007c15f8195087e039c33f86b50c0e081413b8213082210f4166820d043607844cb4277920609dc4874213840a00dc00f82bf032a19fc35a860700b6266c10989ce84ef0a14149425985062862115c2850879081615280c2827f226402dc05b0542030e6a7803680b700dc06182770d6a181c3a3843f0f02150400f82bf032a2dc42d182f300b625444858a89041a096449e405b806e030c13b86b50c0e1d1c21f801f057e065420882b108be0b4c6888a89041a09fc15f819516e2168c2ce841101ce0ac44e8805b0dc22692061c037003e21ac158845f087e0a1406182d2806f04fc00f8037032a0de41fc841103af25cc1778a38827f0a943028037806e04fc00f82e303ae0aa421f841108ba11f43558cb509ed075e152813f803e098414b88f1087e11c431786ab0d2e29ca01bc29b006d043614b8838806f0a7414c801f006e043202ac0551159043614c88ef08be07ac4554081857a358a01bc43f006e1a5c355862f09820a5c3334037827e29c2015c2b91ac5007e10282a9045600ac23d8037003e020401bc037021a09840eb888514c6281c4c18a6504361104155845f1a25097615782de821b043401b8a20845711ec086816e840b0434302419d88861184157833908fe0b4c1c5861a82b732d4262410d80560434102819d08f6007c0ad419d833a081601b892104c2043401b846114ba260c623842883df22740998908821b00ac115810d02b700dc532410d88be04340af815a821b00ac115803714ca364401b810d0552100a086cd910552117c24086a9195e09842b38037005607bc086802b006e0814490425b91b604cc4f2419d82be117c0adc261006e22144c1836d11b504364908d1714121edc16e896681c3149c10e819c806f146c015847b006e007c040c51b01c200aa00fc6a707f6158c0688c4d021a04441ff83f3074a0d641ad801f033e0bd4040850b069d03866a38c92806f00dc0ad80e104b6226410d82cf1501096e130899a82b700dc21f80e103ae28641418d990cee1a641cf815a83470a144fd40e183ae10fc01b80e105e609dc35a860704c2153467c40e1806e10fc0eb889908be120435a860719f20a0c4384037806e0aa40d1825b04ba0384478809d087e0db41dc842b0c621a541b385271501038604e843f08f6117c13b836d0d561abc34986210c060384474425d84b609844cd826104ee136c355425b861610fc44c845f09021aac31783b91069015604e80c511d6)) (q (ReplayFast.packedGroup 6 0x33408a88bd0b72145c1cb88b3183a0ec4009820d015205cc0878072802733741df8091016e10c469e808f0025033620880a100b600dc24186ab0c5e0a9c12740a1803e00dc01580e700b6024c066882e806f00ac0738355006e007c23b805b012611ec0af80ef0406065420882a90bde0a94186823718520f841db80a118322e3c619826f0496093433e8c0f179e19e40d081bb03722fb4615861715d103be00f815f0192016c04988590e8e19dc34c82030cfe222a064c01f00b600ac4e580f5019203bc07340f5812600ac43280e702be26c4142843d082203be30a89c080b700ac073839b01de00ac073861500b61044170405b8906007c077815f00b6024c35486ab0df218bc1da821281df00ac07380ef0c2a19fc0ca40ef8056039c00f805b01261aa435a86f90c0e1d1c1cd870b1469016e07785bf0056039c17d802b01ce007c07a805b012603bc22085bf0296104406386ab0d5e32d431085c50a2e096c08b839b11d9045e03e802b01ce0e5c228835508ee086466e83bf012202dc1bd8d3d05f20f8468e892b19862c3207ac01f02be007c04980ef0b7e00ac073861500de11742088217147503be00f80ef02be00ac07380930c2a29cc015814b11e103be122847b02e200ac07382ef00b6007c049802b08220aa451e822b1505016e02d802b01ce007c0498837019b052c066405b80b6057c00f405b8056039c43d80cd003e024c0eb805a8193045c015814b117d007e12280c9003e24c2064c259003e03bc064890681df007c015893881931c2c0d18700803f09641b1801f0056273a00fc0c90e9632bc354801f0cfe0a52064c861003e0324066c6151115032606488910a8a0752064c899005700ac19682b3012500ae015847b02e20aa4101832d08f20334220830b003e00ac23d819508ba104406386a90d561ab435a869f196a18ac30385c50b86145c2c4813f050a085c16681ef0586167422c80f501de10ec1d383b107ce03f406482d3014e30b421041ef90c2086c152894a827f007c6ae802b10ee0654208801f08b20d54105839706f6286c1cd8091015601f409f8360819b007c066893704ba00ac51c8285055a0b1c33b8699003e07bc1cb8a4c84bb35744e640cd805628e423d846108b6097453880cd142d0cb60158d9486171814015c51500560ace6ae801e80570a7400f82fb0056024c185832d0882007c0af8d0d0296031c35586af196a18842e2851711d222ec10c845106aa082c1cb837b05662342196c01f05f600ac0af8093029623ba185c02b0126007c17d814b02be20d217dc61500dd00ae130801f1a1a0bec196802b0616106c19cc411052900ae220801f10c220fc0158294865b110400f8891139224c419d86151b250bee00f8d0d14fe225c49b8999139a118410f81d100fa0e5c17d432b9a9a0b8a185c8ff0c52252a13dc4f304f504e6208813908ba103c23e4305917e0734458425b872e234a10bc285055a036a0bec4770ab504de110817c814b114412d408f814a023a04bc217012d00e601c813684a7117412942fb923229241c48a4c845f21b4623886883c308bc0f042f58a4a299a179c913188e245a06ac25112ba258422080d485df18540ca42df926a131449d42dd85f60f4216acd0107d10b4e22883d302120ec417c80c884a7103c12942d194561314513425b8762096a167c53b13090b0e23c85570cb50a5630a82e2852316642c9817e825704ac55e425b88ea35e201bc35d006d096610182e284a711041744117934a0a5c0498d94822b22fc45c88a1022e22f2049c1150522024c073861504b20984129886084b310444df425382be120c355862f049f22ec1b9894a8127007c23d829d0c2a024c0af824f0882031c355862f196a094c45d424f853a2732102c4af1b110456130829504a2045423d8259049e211c4d38867003e0a744368d0d10d2131437a86990c2a0812127c259003e094414a847b0c0a0a74161861501261174208824f04b50b0e14a82591a1a181215dc2bb1191093e22e8441018e1aac3178cb50b86162415d8cbf0c82150c0768091049d0aee4518c4711890a56128827704b227ec4f986010886231a149c15f13b50a46128811513ad09de1cd80e684b723241b7896084b3094408a815f13ad03be21c80ee84a7190465f8cbb0a8602440768589049f145c1274251852e0942077c45101de0f5a128c2a10c09084e38588e8841f083c6934115842604544d2424f841635c208ac21310c20a8c10982bf08f62734220824f022a17cc4e484a1016615043698525053e252a127c213139a11044e7845f056203544e482458736007a109c213049e0ab400f839b054e27cc4af8b1d0cee1a64122424f842621ac1308213151219dc34c8673196a0f144f2824583de0e5c4ef423384160422113c5ed0b69084e1508d4e840b031c04942038c2a007a0f7c415090507ae02682fc82f705ec534400f801e14f20f0ccaf04a1004e17c801283ab0414640417985560b0c339813b02f105ee2098a4682f303cc11c86630c5e051c0a1824f04a6109c0ef81d5048905d60bc817b0c31053622583d2819f0df41fa40878a820a3a025c0871345009e211804a803f007c15180ce803f033c01380e7006e007c23d8093082205d4503814d03c2221c5118283087a045452f41e1806e009c23d801f0126) (q (ReplayFast.packedGroup 6 0xa9c4bd836b019619c40f089b281eb2f8c0d3897b171a26ca078c093140603c44d980f50442292412f8521149d03d604982af0092293c12f84b71492121452640f1940608541a940ef94860d5419540e982c22342063c101047603c41d480e88093119c02440a7820e0572051c1a30146095a04fc251013e03ba051c1130186031c2f185e7014e028c0ad8d2d01f2073409d40c78226030c14e815b014e19140618d2d01f2031c07a81d503ae324a07ac0a3056e093411c815f034203cc08a829901e904ee029813e822b04ec04c81cf0b51044e336811182a2081a06ac10f09390336226835505cd027e06a817f013e033206ac09d0132035207bc4e71b05037e225840681af2e846148123171d02564c183a314c50006274800081232ebc24f8b9480c32e4c0918ba880a7014c154805308aa0eb4048837d00a6057c1d68455019200ac1cf809106b615841c080610bda04f40cf8357012a1c9c07b82dc80c3014c0af8d2d075a1154064802b073e02441c0842d05160dfc1ad815508e60f6c3228c3d18962da4272805f06121a3c3288061040a161c200840b078604440498c39088a35dc18a8b451886035c2be8c0e80c3312c049807d15e6360c5f8806b036206a403084090b010246239843a80a70324696824f0b7e014c2168113016e08b413c83fd0122037c101811500fa189404d81e281bf366c3188621012601f40ce809b01bd02461cd820a80a708b430a819d0192093c019815d0502014c6cb8021018605c41cf82990121014e04d8d9b0c62188403e80df16ee014a128c09b19fd08b61168170849f09540d1424d8b7a16ec051418b94ae2a22004c18b08ce16f4004418b88ce062a125c2b10df509161c3835709f60e1458940098276148c004422d82be01ca0ebc22d046a09140ba81d6848b08b4125829d049a08c41068165073222f4122886313720ee4318839d0c4233744da424d846208b44a5424b846208b4106824b02ca0e6442288a11286126c3128631073a188466e894084970b6c1258231046a08b40b283990a4a16fc252800d16aa126c42d86e91169092e11682351391091643188bd01322532095c245025604c40978aa8848b2aec5d2812d170108be167822f0a4e0bd2117c46f14c108ae452852511b9085e1d788f70a4a248a109c351123d031645480c511b105ee14e874e82eb0b6c0444157843207420aac117050a00ce6968104801311b405786370dda00cc657817502aa00240ab400184d2161436e85a500021b943288d2e802300440bd420b80221a0a101c01104e907be0088b48830300440c04089802202220ebc01110b9075600889c68377004440441a3802229e20d0c01111cd06760088a5882ff004444041738022105a0aec011141d056e0088a1082970044534413f802229aa09cc011125904d60088a328237004450f4117802228c208ac01113c1041600889ee81f300444f840f58022264a077c0111301039e008896e81b700444c840d58022235a066c01110650326008888c818f004444740c3802229d2053c011125d028e0088a7c8143004453d40938022291a048c01112f1023e028838d166d0206068816680e700444724025804a030c51a405b85ae0b1201bc011138900ae008815c804b088410d8994803f35d4008c251005609dc00f803708be004402d8261004a0db44ae402584c20044012805b003e1ba44af405b806e117c01285bf003e09841178846802300dc22f80250b7e007c0088261057500de012801f002200ac43788cb13ee1ba41308962804b007c02d802508be00dc436836d04c22582012c01f0049016e00f8011118d007e00f845700b6004413088ab08360914474405b806e00444774037853a1814008c02b01ce0e6c01580e7067201cc02d803704c20aa4158845f00220354202801a80e70044128807304c2211a039c01104a221a401b805b043a1434154886c80b7016c0af807308be004412889d5054a254c62382a913b101ce02d801104a200ac149405b806e00ac073829504a200441b1890c806f00441288025805627ea008c02b01ce0e6c01580e70c2a004414282e308ba104401282b101b60aa453f841100220a1421e8896804b104422e8011050a00ac1548025112a2a0c1528287033a265a012c41100220a14015843d1136110415280f910a9007e208825880230a6c0084013855224da008c245006e16fc01580e70022104417d4011805600dc2df801f0882117c073847f0d5632d415280110c2a016a008c01f08be00dc2df80130056039c0128517088211fc15286a90d3e0734040807306aa0e5c06884770d4e028c60e811b01fa0e9c1f282ff072a05fc17b8431014e00444fe89ff04a62592039c2f311e9016e168896c806f0aa451c401f848a00dc00f802b01ce01cc02d84410b7e00ac073845d0822031c15286ab0d5a32d431585c302be024462382df020a0e5c0478a4a8123031c356862b082200ac0738903020a0e5c4be808f80fa04e4125813480e700ac073889500b6110401580c7054a1aac0ad8854806f00ac00f80e7006e016e30a81a4806f00ac51b844108ba104417482a512e9007e01582a91509004e122805b0056032422f80e7006e028430a801304c222dc1b689448027007c23b80c908be00ac07380370142016c049814b08220c1424186af0c42) (ReplayFast.packedGroup 6 0x2c5463a819f18b904c600d819f18c9031606288ab0a4e08aa08ec0f30065035611a82db030102b623b80a9183a05f41d880d51a79022604480f301860574056811d0142177c08b8221027604c208ec1cd023a052a056c62d015a04c615380da823b32bc66080530271046611a817482273064612819f15d1042e56f819f182503a658781dd15f103065868b0f03422c1205fc21f0432252a05ac21f0442039a059c4a1135a086451a4005800a01660ea82e2800b01641c3837d070a02d41c2801b035e001405f83a1042d00161c3820909e215ec00285fd06ea2d8460b80b317d102fe2fe8c18816b2b9454d80df035e082456880b383ee00da02cc059034e062456d823f151a02cc2bb8371023a09f41528ae707ba0e940858a5311c2026c44540b380b2069c0c48adb047e006457181ed034e062456d823f151a077c26980c115ca13940598ccd0a1e2b9c27983dd15a2061c03284b480b32b7400d8c1109a608fc02c827d199a07b407480b38742036a02cc01b1822134c00c8c23016a15dc24b804d1716309428784ad00b202cc61040b58036304411f81ed01d2309424980da80b30dc429b4019817e2b0c02c8b9d0032049c5e14059817e2b0c00c8bc3025a04c45c38bbd00b202fc5618173178204fc5df80b5178a00645e183db07ba2f3427786871796184c34086db040604642db85831ada0904007815f047901660b98bc1016a2f140d78bb909d602fc561805900322f0c09f8bbf0226006a0b9c019178602fc561813f177e006c05a8333178904fe05a8bc5017e2b0c00c8bc309a605cc0d38bc1070604fc0d64173816a0cfc5e240b5817e2b0c00c8bc302e62efc0cb8ccb0169065e28080bf00322b0c5e18179069e13740cb4173817e2b0c00c8bc302e60f340d6c12d170d05ce5e584bd02e62f0405f8ac300322f0c194817882e702fc5618019178605e402c84df0392141a089c1e50d161a840b940bf822600645e1834b066a2f040d68bbd025e2e1c05f83dd07be084c5e686ff173902fe00c8bc302260d2c5e28341177e0cd45e084df016a044c1a58bc5066a2f0426f80bf0d81084e00c8bc307b60f7c10941ad82260d2c5e28341177e0cd45e081ad0c922ee2109c6111739080e00c8bc307ba0f7c1018bcc822700645e18213178206845e28189177e1b5c1cd80191786084c5e081a1178a044c0e28bbc822700645e18213178206845e28189177e134c6668bcd03622ee41348d2b00322f0c1098bc103422f140c48bbf09a633345e683dd03622ee4275811284270df4109801917860e6407a8bbf03ba2f1406f802c81eb011407a421380da08b4187861504362f1410983a4843701b400c821b178508b60368019178613c45e2821b83ba34fc5df40f585fa128c07a420384e22e7200cc01906922b0c1988bc1067a2efc10d8bc5040600641a48ac304362f1419e84bf177d080e26f854e83c70b642f941c9878e1b0205fcd2103c5006610d8bc500322b0c0d481e117822efc1d9838306fa341a00cc1c9177a00640d68bb88033086c5e280bf00322e741f88bc1031a12a45df401984062efc1e18bcb081202fc1ed81c9177a086c20c83bd076600645e683ed087612cc1bf80531b16160200cc21b178a138413685850031080e05f821b178a07245de818d178219bc0368385179a35dc1368b2b08322f3c30a815d033a0fac1af8bc70af20a242f841c984362f140e48bbf031a08b45e041c989522e7413f821b040601ac0e4422d84fe086c0368203173a191c27f81c88437123c10d8ac3069a1084113c05304c9086e1a3848f042f01f40644197870a2f2200cc1970031084e2bd8bce84070f6438a41eb82c603220a4c0bd01ba052430e8423198d05ce188817283cb0c4418341e386220c0a00dc32100350786191801a83bb0c7c00d41d58826006a0d4c31d0035069e18d801a83430c6400d419f862e006a0c6c31500350626189801a82ff0c0400d4179864a006a07bc05d01ed056e1998244827f013417e813d8776307209dc28302f104ae26981ea80fb01f400d4121842e084a080cba7187e049c57840f9820203e40954115850a21aa089c06507ed040609584250246049c55740f9824204a40928ab281eb01b41be80df061d005e00b83d881e310d41d886b081d3131c0748b2d03b62d2a074c1d903ba2f62065c15d0502041200fc01f044d02ce2c28038812709240ed8c0e80e30634362401b90fe040404988d10166293c0748a1b056228fc00d807104360a7c4bd4093812603a450d80f112320e6406540f182c2024a074c0e914920e8404940e981d20a7452640e98532024c43f897b0dd203c2059c09301ea354c07a8093016617842ee8a49149a21fc0808a3f1b2e03a2059c10110fe024c51f80b3149a0a9c154897b11a2086c31286310c5e195433982c9051a0ab40f289b304be2922059ca3f10fe03d4059854101f2270c52440f98c8a03d608988d10202246404980f51436179407c8d0d1491044e08089190126059407a8a1a81f3040451f891910fe026c31286310c4212c407c41018732024a07cccdb1365006e312862f0ce60ac400d8a89088e329c5018783133e023c4aa40f5819621fa078c16511a1032e06580f1147d032e51f82af0196292425c848511a20aa452640cb8126032c0c48a4e819728fc23380f5149a)))) (q (q (ReplayFast.packedGroup 6 0x19469780ab16fd00b6284801d00ea0554251850b09a2133c26984d5000a00c400084bb18c230645ea824903b60614016863d0ad619e462f802f071a2daa017cc511832113c1ba806f02fe0eac5f981b1016900b603a801d09a6134463084d517aa092460c850913e60a7c012889080030e1c1c28001036201dc0168af918322f545b58c5f01b200bc0fa810a805b0df41c2802d014a15ac58c801b190a022e0458154814b2ba400d8c290c8e04945d0402d86ea030a000c1c7041205dc01683db029600045dd8bed180e301412481db0ad6252414f89f28003065c00084e701ee02940c884fb04d22dfa000cc31193a2f9c5bd8001031e327c13384fb176d065e325864d0c7e35940ba87a502fa2f9a0bac019182a30ca0a5cbf318322dac62f817d0da203da018c075003a001426a84d309a2142428581c3035600c457c8c6117e62f5401780070c7a19e46908d6718c602ac6288387070a13ec0528c5e8157128c2538d2b1aae052a018c18109a600c405a40a998ee067c58c40318302134426a84d3070e0e140548031003602ac2478c8481570e1c268818109aa134c0ba80ab038105d62478b72815703dc05580fb891e2f7a055c64b0c7e001c2478c8681532a9c0ba8ad8814b139c07b834316b101d62858509003a001426a84d3099e30e46248075181e070c0c08af30036065a03acbd30f4a18f4364807503622bcc0cf801b187a31041c2837d00ee312c045856b018501d65f8817d18960e141c681cc803b124c00e404799ea01d200ec0c9008e079426784d10a12142c1d2801d054e00ac1188d2d09c602a405581690466029407d401d8a12142c1d284510a12142c1d2804709a6133c268835506f60424696801c83cb124c28485e9053a17c20efc35f03be260a0f1cc19184a062461441c983aa07220e6cc3d17e22f4c38b8b6883930dd44c541ad835a2c6a05ac15b0169070656c8bf3003606be2478bfa828306245fb40b5891e0502059c0b5016506b6630819f18f1065e2478c4082eb2bcc58c8b1b15f22b3c07b803d03fd05ce5778c37033e30ea0adc15b034e006c628415b960a062457c40b5816a2bdc0c48b008283050407580bf833e31b205ac1a70036313a059cc5318d2067c585408d9812302c0c48c0c80af02fc4e48211132900ee2478c7e800b133c28481c5000a00ec02b808d016a03640598b14816b023402b803b000a06bc2678385016a07d40f88bfe816b00ec1c381af03820e141048860811b00ec28480b50166023205ac03b0a1202cc0ad8057016a00ec00281af038a135456c8acf0f4a18f433c80f7070a2c620adc0b509aa142c00d8bdf00ae001428580b5003606bc06c8bfb0076076c1768131870a321202bc0b500760e1c284850b0262006c02b80b316e5015e28585090076056c0988005035e0cdc1c384d5097602cc247842116b62d7c5ac83ef03b6015c5bf415b870e133c0598b78826302d401d8387000a06bc0e284d5099e2a6454b8aa10f4a18f4364838502fa2a8a05ac03b09a6133c28480b318ba1424002803b070e02cc26981c515f202d406c8b6a816b14242698005007602cc448856b0a0502ce16c84930be6056c2f8403b8076124c0028509018602cc14e82a7016a0322059c50903c600ee2848181007607142698af918a2142c0d384d3007603aa031cbdd0f4a31d201dc03b0a12018c046c48f0301018e01d848d008d00ee285803b033e006c00281af038a135426784a702622fd45eb87a50c7a19e41ea8c6718da0e345b6818f0756098c27484f518d500ee00281af038a135426784a700762b145698afd032e1e92023c5090a16023201dc1af038a142428581890076018c56a848f011900ee01d8005038a135426785090a1618f40238ac9158e123c06184210ad60f04203837f1595011e00281c5099e142428584bb099a1e9441d81d3160e2a44023808d89661082023c04708d602341db40638a1607140028189007619e427583ab00ca018c690814b07b602cc210846b02e62a8c1c083b682e70dfc1db40b382ea2a7a01dc005035e071426a84cf09a2142c0d6803b016605cc5808ad71622122438b8d290c7a2a9433c8063071a2c5a0d6cab1155a2aac55a8065007a122438b863d152a19e4031838d156d02ce0598005035e071426a84cf094e2b145698afd0bea065e31e86790d9205f457f838d153a063c1d5826309d22c0c27a8b0482fb15ac28881f309ce152a059c03b000a06bc0e284d5097602cc178867d0d0a19e42ff85f51582019427583ab00c62a5c1c68aca8167142c0c4850906ba0e9405981c509aa123c56340b386ba142428583a5031200140d781c509aa133c2fa863d0cf2123c0988ad503b6019403180b302eb0e34584414b80ca135a085c56b044500160e081c509a61424285814b070e001408982d90a61001628584d309aa07140e0814b070e123c002810b1835052e26a81c1035e0714269850b0296123c0028adf1826067c0ba83851835052e0a5850905b206020a5c509029605b629881808297123c26a81c1038a134c284850b000a2b7c609819f1836052c06481ef0056056e0ad82a902d902ce54f8ad5158e32f457d4055816621dc02a886082eb08240028adf0a3201f4430413182622bf40c48b0682e72f6c0cf8acc8297124c614413f946a25cc2938a208277) (ReplayFast.packedGroup 6 0x320a001c01f000602b40498039009e0e1c1c28077000e02d402c409386fa024a056c05f18b901665f08b7519162ff46468b9701ee32e42fa4003815a2bd40018b110073016c1be83c8800702cc58380390006029c02c40398b0a007c0278ac900722ad405ac05b06fa0f2a059c047162902b6015817900be320a055ca3b05d62452042c05d075a0212018cc7518ba0624641402f805e00c463e81e118a902a60ad8c55017e2c32034c07900ba01a2053c05d019d02960ee8c6e814706340c48c7c8143068462b400581ea001204fc14d0009024e06f8004811b0334002408b896e0012044c0eb000901fe03f800480f7090c002407988d2001203ac41f000901ce20e800480df1774002406782c20012032c5e50009018e0b1800480bf124c002405d8916001202dc4870009015e1d0800480a718ec0298ab9157d014e09681271709011e2488004807b0e74002403788320012019cb63000900ae2478004803f0e64002401982ca001600280c88023000428740078d9e002c69c4005803204e400880051a1a0afc003815f00a6007c03981a5089200cc099862d0cca02840a7815c803f00142b380a3000e081c008401980320012008c16f02aa00142b38007014616fc696828b00a6007c0158011084201f45778d4100ce0f640228109040a33941c8402b873e0012007c07d01c90016002816f001e001c01e82a9001f00ac002c0050536001c0b440058536044400280c3043e08640238139006e28b406d40059a5a0a6c0028181044e0b8c08c82d902d2001c0658b89001e029c5cf4047841600f60398089006500ee6438c7903423242018c1790036315a017c0e9161900b6014827b0a1d00a60008ccc8013002444881eb003220fa004c009110a148c0648163015e03cc0864009910a0af4004401d856a18e200cc3a102a205a414d83a10cd9005e6218c39031a30f2003c017000e343400c800701920a740af8073018600140d186e91b2e02bc06d819d0a2e02b200cc0d5000f001c0cc8ccf02d9001e0b68007002e0d5c08783910c8a09c4139839f1a8e072a003c171055200dc0648019026a007408d8201000d00761cd816c803305b40aa80c9006e085405b801c802f00a400c802d1a5a057c064802f013e0034029839f01920014210807d00222c8c00b8a8e805f0e6c016c01901920a7410540298532006600c80a0803b0e7c03e82c0803305c408b8d2d020a06ec131801d006e014c15280db039e0ac40648215059219cc0ca80c708c619d431086530ce219640aa81ef0736067404e805b041e14b428f81831426092c2a4859f092a1264325802901720062014c1f901ba01ec6c0401d8192350c0f74019817610ca003c2a501cd001608e80728003000414c84cf000e142400e8005000206041cc84d30a16128c247848b02ca003462482d5168e2d3c0c481291696011c59440078032001c284801d09a21354002800103020e6414e84d30a1600a4106823103ae05ec11781630242119c03e81d08053060414e82970532123c0b28565001a060401481c905aa024c5994029885e310200cc509003a134426a800103020e64269850b003200a414c848f02ca00341a281c9190d00a600e84d109a6142c0e181ad0a120004268801d053a06041cc8019046205ec0eb838702c6048405e8b7c8033142400e84d1000a0604267850b09463114014848b007606240948c71008e2eca003c509003a13440c084cf0a1607f40038019005231c40c4803a8033001c000801d0a12134426a818102c605940fe8cdb0732134c285848f053a02cc03c81c3053200340bd80c502420d144a582d500ae0522003c01d000207f428484d5000a060426984cf0a16001c62e8c750312123c6414007836e0e340fe8cdb053a06041cc80070032123c5ef8249052e0a642b24019881a056c0e1829903c6015c0bd4007830230f461c81890032001c2478c368033123c61d4007891e05cc5b38bd1038606c4046871717dd000603a850b003a135426984cf09a2000462e8c9917ca00f4003863d0cf200645bc8387071a04ec63a8c95038606c461786e31805006662e8019185e00b409d8c750362300c27583aa805b0e141be8c9501ee300c0d88077162a006c0458c828033070c0d5813b18060e1407b8c94800301d400e800509aa134c26885090a16128c0188001005a00640178175184a044c31e805f036219e46908bed1a5e02ac61a402f8a12007403a815509a2128c28584d309aa00140188001016a00640168509003a01d40aa84d10946142c26984d5000a00c400081b100c600bc02e87a50e2e18f433c818f1a5e098c63d83751735018e0a081ae805f2f740c480fa803300b4284801d00ea05541cc84a30a16134426784d309aa001401880010032019452e835f00c618f433c86c9005e0e3403781b1107a2cd40be8b5680df142c00e80310946142426884d309aa001403a8001016a0552031c0630f4a067c5ad8b33107a2b3a032c50b003a00c4251850909a2134c26a800500ea00040aa8399005a00642b580650c9618fc3d28b5b071a2f9a00cc4d509a600645b28113107a138c0ef8b4080cb00b4284801d00ea05541cc84a30a16134426984d5000a00c4000856b005e0e340548be7107a138c0ef8b56805f007426a850b16de2d6c0cf87a5154e18f40d88d2116be)) (q (ReplayFast.packedGroup 6 0x18bc0098011003619040a1800f14c603b403a84aa8037000400f8067053e0b5200cc0130022001400080630a82158c53282b11a6219c433986f90c5e17442118463028e35240ca80ed13ca0eb401b8291013d005e00f801c802300140008063041a005c012802101a2014400e819b00220232009c0050002018c021862f0ce6329c0098019002e009401080510069006602186310c4200e40054013800a011c000806700c602dc040804b0065002e0228030800b0004031802d00ce007c01e802b119e288402082a71471000600f800b003200840008013000a281c0a980490076299401789b6800b002c15f81670016004c15780050032013415482a51331004e005801900022444490801b113e0aac02680128037006400580e10082006c47f40018016000415f82a102cd000600582bf02ce0a940004045807a014a00dc2a7126d000600c800b0002248447f80e1007e004c44f4001808a260c4f2800b055e006458e8671195e0afc521828500020654532801b0a66298c04b89b6808b002c1578019008a013400288ab05522662002c0190016000e001800480ab0254002400f801e0012029c07d0009013e1288004804b001402b8024809b1214002404b826e001200bc057002d011e1238004808b12e400240438c4a0012020cd97000900fe5f18004807702f400240398136001201ac057142900ce02b89c880630394002402d80ae28d2014c05711d1009e02b823680430884002401d80ae297200cc057001624c400c88e9054a001402b82bf055229fc1578025132a0b245f1867114ba32bc0774001857e32bc00e8a431ae6011c0008194803335f4005c01f004e0a7402b800b004e297400c88e914fe008414c8994804f059c00cc0570016006451a400b805200640058914803b32bc0da82eb0329002e02b80050052006400f8a21001600740128973027e02740178005135a00b405e82b9004d00761538057000a00a400c801f1442002c51c803d00fa00bc02a89ad017a055c14780e308ca150430e819507d632bc00e8a00805f017c66d402d80ae001402a80d31359002e01480190016007c510400b80520a9401e8057000a00a400c8973013a009451d800f0c3a32bc055800b032900a60b3829d0052001449b889f1b2e00b2014c005005e059c018801f0066365c014403380b6001446d803311e201fc03285d7010e22ea019c00511b633ac45d822903ce1bb40f4403191de007c0028a63013600c410c89cd011e01fc50b8a85007a040c03e8c81006a150407f4031800a026c0188a8500fe273405e804a8063001404d8ceb0086273405b822906d2079c2a0861d0c5a3204072811f028900be0028167053a00c400f80951b2e266410f8527005d00c600288ab043e23bc292801f005f015c16a800d094a0c9a016c01f124100ae02b8005119e25cc04c8025144204fc33381fb0c621a54301836503c215c2014c0050532025200ac005071e062a004ca89000b001443b801f003200542e5829d0011005644c8057002a006441a807f10c2007c442889103660a64428401590ee001602b80050546007c4428891054e0aa44288835043a149c08a8070800b015c44b8891003e22140f486f70c0e00546538d1b107e21c443082e50009005602b8891003e221444b8523005218dc00a8ca28053019c41a401b80de346200bc2bf00a9005605780f3053e21aa008c3ad01e1002e01b81b4800f021401b8032800b023c428400181fa01cc0004003813a087458e86750c4200f400740018002001c0018005001606fc0dc80110056035c03b838500da35dc00b801516a2048c5934017879e2e6200ac015007e18fc361801718be0774642401789ba15b4112401597aa07745ef401180820e4c0158076801700040038003000a002c0208393002e04a4015803880170014015809102520182000c02b00060714005800500020242005c003038a06f40e180410726361c0d880070006001401581e3001600060948000801731b40448bdf17f62dcc65e871703a60764018802d16a1001e015800308120114002832f01060054035801f00d234e402782fd05c6075408384d9190631b45fd8bdf1a5600ec325863f030e17d45a88d6f1729000e0158007005e0014029804d0006075409382e3018201e40538d44800700bc02b8b0d18fa06a403e8c6d1122171c00185690261001e02b800705fe00cc17181d5014200a46444007800a004400381271609001e003800b01263412008cc6d00ae0042003c057000e00440544007803e34e2002c01f007a02940038bb103ba06840bc8bab175a001455f4007800e0d2c36b8bab00b600ac5d7818900b22eb2003c02b007a2afc5d7801b034e2eac5d6800700ba09aa052c02b175d01665d7805907260cbc0208bab170a07745d881c5025e2ea202ccbaf157e006c0bc8bab1762016402940a187c60f745d7402d86ee02c2008c4f10021000600f80a501f20754056810102560004093801b1745000602b805d157609ac0ca8063000200b405040ad834205e40ee8aed016a2baa052c1d500d20b8a01cc03918d901a601b80688147016c21d40a18c1e064a03bc03918da029462840398146028462a4009913220d400488968007000c01c802b00be31d40d38c8280b304f40954003800600e602f8b148007017c001801b0056) (q (ReplayFast.packedGroup 3 0xa9c45d88ab055a000a003c0050002019c031801300120564040801f003a26dc006816b08c6001c0ca400d8002018c03380090102004c0068a648013007c0078013000a0004031801d136e002433886730df20034532801519c203cc0ca89e500f60a8c531400d800a004c4db82ad002200341538a630abe0a7c4f2400d803a00040338063001a0b54013805500de2d02007c0130002019c00b801f001e29940458a2d00a9003e0008063003e006435380fd0026004400282b11a6219c434f801b13ca003c1d383ad0a0a065401e82ff08c607541f2401b8002001403382cb19ce0b52007c05d003e028c33a86210ce6) (ReplayFast.packedGroup 2 0x70002019c00188f10052001400f88db00160084004400b8042013c69886750c42002a004c2b100460a9c4774003800e0004033801f11b600140148021000623bc01f802311560ab451688ba800700040038067003e236c01480050116))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20522 : (runProg 6 (evenMask 217) (s20522,get4 s20522 0) p20522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h84 h94 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4684 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,(R (R Z5660 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2236,Z7625,Z2236,Z2236⟩,Z3331⟩,⟨⟨(R u84 Z183 84),(R Z4871 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u12 Z1416 12),(R (R Z5870 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7825,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3637⟩,⟨⟨(R u12 Z516 12),Z5220,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1773,Z6853,Z1773,Z1773⟩,Z2628,Z3885⟩,⟨⟨Z883,Z5476,Z883,Z883⟩,⟨(R u104 (R u103 Z2007 103) 104),Z7177,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z2888,Z4351⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4723 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1221,(R (R Z5722 u60 60) u124 124),Z1221,Z1221⟩,⟨(R (R Z2293 u76 76) u124 124),Z7657,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3395⟩,⟨⟨Z270,Z5088,Z270,Z270⟩,⟨(R u94 (R u93 Z1532 93) 94),Z6743,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,(R u49 Z2505 49),Z3729⟩,⟨⟨(R u12 Z568 12),(R (R Z5282 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1833,Z6905,Z1833,Z1833⟩,Z2745,(R Z4016 u72 72)⟩,⟨⟨(R u84 Z1017 84),Z5512,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z7342 u64 64),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3016,Z4431⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4782 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1307,Z5775,Z1307,Z1307⟩,⟨(R u45 Z2332 45),(R Z7717 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3491⟩,⟨⟨(R Z323 u39 39),Z5118,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1611,Z6793,Z1611,Z1611⟩,(R u49 Z2526 49),Z3793⟩,⟨⟨Z671,Z5421,Z671,Z671⟩,⟨(R u104 Z1857 104),(R Z6981 u64 64),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2787,Z4136⟩,⟨⟨(R u84 Z1033 84),Z5576,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u106 Z2175 106),Z7503,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4504 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4823 u60 60) u72 72) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1357 u89 89),Z5813,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u45 Z2386 45),(R Z7767 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3555⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z5180 u60 60) u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6823,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2579 49),Z3854⟩,⟨⟨(R u80 Z807 80),Z5441,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1945 u40 40),Z7108,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u103 Z2832 103),Z4215⟩,⟨⟨(R Z1116 u30 30),Z5620,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2199,Z7552,Z2199,Z2199⟩,Z3298,(R (R Z4580 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4697 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1199 u95 95),Z5678,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2240,Z7633,Z2240,Z2240⟩,Z3341⟩,⟨⟨(R u1 Z206 1),(R Z4875 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1444 84),Z6681,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u104 Z2472 104),(R Z7832 u64 64),(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3644⟩,⟨⟨Z531,Z5238,Z531,Z531⟩,⟨(R Z1791 u39 39),Z6865,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u84 Z2667 84),(R Z3979 u72 72)⟩,⟨⟨(R Z907 u20 20),Z5495,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z7227,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,Z2946,(R (R Z4360 u60 60) u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z4728 u60 60) u124 124),Z35,Z35⟩,⟨Z1229,(R (R Z5740 u60 60) u124 124),Z1229,Z1229⟩,⟨(R u45 Z2301 45),(R Z7672 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3433⟩,⟨⟨Z292,Z5098,Z292,Z292⟩,⟨(R u94 (R u93 Z1536 93) 94),Z6748,(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R u113 Z2509 113),Z3758⟩,⟨⟨(R u12 Z575 12),Z5302,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u104 Z1845 104),Z6927,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2751,(R Z4035 u72 72)⟩,⟨⟨(R u84 Z1021 84),Z5533,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u45 Z2096 45),(R Z7352 u64 64),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3038,Z4447⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4801 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,(R (R Z5783 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u45 Z2339 45),(R Z7726 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3498⟩,⟨⟨Z340,Z5125,Z340,Z340⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6801,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R u49 Z2530 49),Z3818⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5427,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u104 Z1862 104),Z7003,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2805,Z4154⟩,⟨⟨(R u84 Z1037 84),(R (R Z5581 u60 60) u124 124),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u106 Z2179 106),Z7508,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R Z3205 u125 125),Z4518⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4834 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1369,(R (R Z5854 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u109 Z2409 109),Z7779,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3589⟩,⟨⟨Z429,(R (R Z5187 u60 60) u124 124),Z429,Z429⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6828 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2590 49),Z3866⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5448,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R Z1950 u40 40),(R Z7127 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2841,Z4238⟩,⟨⟨Z1133,(R (R Z5640 u60 60) u124 124),Z1133,Z1133⟩,⟨Z2217,Z7568,Z2217,Z2217⟩,(R Z3311 u124 124),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4702,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1204,Z5700,Z1204,Z1204⟩,⟨(R u12 Z2249 12),Z7643,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3357⟩,⟨⟨Z247,(R (R (R Z4898 u60 60) u72 72) u124 124),Z247,Z247⟩,⟨(R u29 Z1476 29),Z6726,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2480 80),(R Z7841 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3656⟩,⟨⟨Z556,(R (R Z5255 u60 60) u124 124),Z556,Z556⟩,⟨Z1818,Z6875,Z1818,Z1818⟩,(R u49 Z2682 49),(R Z3990 u72 72)⟩,⟨⟨(R Z958 u20 20),(R (R Z5500 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z2021 103),Z7241,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u106 Z2978 106),Z4380⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4759 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1238 84),(R (R Z5744 u60 60) u124 124),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2314 109),(R Z7684 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3455⟩,⟨⟨(R Z296 u72 72),Z5103,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1557 29),Z6755,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2514 113),Z3762⟩,⟨⟨(R u12 Z585 12),(R (R Z5307 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u104 Z1849 104),Z6956,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2757,(R Z4042 u72 72)⟩,⟨⟨(R u84 Z1025 84),Z5541,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z7387 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R Z3046 u124 124),Z4462⟩⟩,⟨⟨⟨Z88,(R (R (R Z4810 u60 60) u72 72) u124 124),Z88,Z88⟩,⟨(R Z1329 u30 30),Z5803,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7740 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3506⟩,⟨⟨(R u103 Z346 103),(R (R Z5154 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u94 (R u80 Z1646 80) 94),Z6806,(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,(R u113 Z2550 113),Z3825⟩,⟨⟨Z724,Z5431,Z724,Z724⟩,⟨Z1871,(R Z7021 u64 64),Z1871,Z1871⟩,Z2815,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨(R u29 Z1051 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u106 Z2184 106),Z7515,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R Z3235 u64 64),Z4538⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1396,(R (R Z5860 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2420 109),Z7788,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3614⟩,⟨⟨(R u12 Z462 12),(R (R Z5191 u60 60) u124 124),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1737 u42 42),Z6833,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u113 Z2604 113),Z3875⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5460,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u104 Z1962 104),Z7154,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R Z2866 u40 40) u64 64),Z4246⟩,⟨⟨Z1154,Z5645,Z1154,Z1154⟩,⟨Z2224,(R Z7587 u64 64),Z2224,Z2224⟩,(R Z3315 u124 124),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4714,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1211,(R (R Z5706 u60 60) u124 124),Z1211,Z1211⟩,⟨(R u106 Z2269 106),(R Z7651 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3384⟩,⟨⟨Z261,(R (R (R Z4902 u60 60) u72 72) u124 124),Z261,Z261⟩,⟨(R u94 (R u93 Z1528 93) 94),Z6735,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,⟨(R u49 Z2493 49),(R Z7847 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3677⟩,⟨⟨(R Z561 u76 76),(R (R Z5274 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1826,(R Z6880 u64 64),Z1826,Z1826⟩,Z2736,(R Z4006 u72 72)⟩,⟨⟨(R u84 Z967 84),(R (R Z5506 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z7282 u64 64),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R u106 Z2992 106),Z4416⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4771 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1255 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2322 109),(R Z7696 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3464⟩,⟨⟨Z303,Z5111,Z303,Z303⟩,⟨(R u29 Z1567 29),(R Z6763 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2521 113),Z3769⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5311 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1853,Z6973,Z1853,Z1853⟩,Z2782,(R Z4047 u72 72)⟩,⟨⟨(R u84 Z1029 84),Z5557,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u106 Z2170 106),Z7489,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R Z3050 u124 124),Z4478⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4815 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1347,(R (R Z5808 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u109 Z2364 109),Z7760,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3536⟩,⟨⟨Z359,Z5161,Z359,Z359⟩,⟨(R u80 Z1651 80),(R Z6817 u64 64),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2556 113),Z3842⟩,⟨⟨(R u80 Z755 80),Z5437,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7067 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2823 103),Z4188⟩,⟨⟨Z1107,Z5606,Z1107,Z1107⟩,⟨(R u106 Z2188 106),Z7534,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R (R Z3263 u95 95) u125 125),Z4546⟩⟩,⟨⟨⟨Z141,(R Z4857 u72 72),Z141,Z141⟩,⟨(R (R Z1409 u89 89) u95 95),(R (R Z5866 u60 60) u124 124),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨(R u109 Z2424 109),(R Z7795 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3619⟩,⟨⟨(R u106 Z504 106),Z5216,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u106 Z1756 106),(R Z6847 u64 64),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2614 113),Z3880⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5468,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1968,(R Z7166 u64 64),Z1968,Z1968⟩,(R u104 Z2880 104),Z4326⟩,⟨⟨Z1169,(R (R Z5650 u60 60) u124 124),Z1169,Z1169⟩,⟨Z2231,Z7614,Z2231,Z2231⟩,Z3321,Z4677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4686,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1195 u85 85) u95 95),(R (R Z5669 u60 60) u124 124),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨Z2237,(R Z7626 u64 64),Z2237,Z2237⟩,Z3335⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4872 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u12 Z1419 12),Z5871,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7826 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3639⟩,⟨⟨(R u12 Z518 12),Z5221,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1786 u39 39),Z6854,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R (R Z2650 u20 20) u60 60),Z3886⟩,⟨⟨Z900,(R (R Z5478 u60 60) u124 124),Z900,Z900⟩,⟨(R u104 (R u103 Z2008 103) 104),Z7181,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z2893,Z4352⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4724 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1224 u20 20),Z5723,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u45 Z2297 45),Z7658,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3397⟩,⟨⟨Z282,Z5089,Z282,Z282⟩,⟨(R u94 (R u93 Z1533 93) 94),Z6744,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R u113 Z2506 113),Z3733⟩,⟨⟨(R u12 Z569 12),Z5283,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1834,Z6910,Z1834,Z1834⟩,Z2748,(R Z4027 u72 72)⟩,⟨⟨(R u84 Z1018 84),Z5516,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u104 Z2070 104),Z7343,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3018,Z4433⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4783 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1309,(R (R Z5776 u60 60) u124 124),Z1309,Z1309⟩,⟨(R u45 Z2333 45),(R Z7722 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3493⟩,⟨⟨(R Z324 u39 39),Z5122,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R (R Z1627 u16 16) u30 30),Z6794,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,(R u49 Z2527 49),Z3794⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5422,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1859,Z6987,Z1859,Z1859⟩,Z2792,Z4146⟩,⟨⟨(R u84 Z1034 84),Z5577,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u106 Z2176 106),Z7505,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R (R Z3181 u30 30) u64 64),Z4506⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4824 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1360,(R (R Z5814 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2394 45),(R Z7768 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3564⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5182,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6824,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2586 49),Z3855⟩,⟨⟨(R u80 Z813 80),Z5442,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1946 u40 40),Z7111,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u103 Z2833 103),Z4220⟩,⟨⟨(R Z1117 u30 30),Z5621,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2209,Z7559,Z2209,Z2209⟩,Z3299,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4698 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1200 u85 85) u95 95),Z5694,(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨Z2241,Z7634,Z2241,Z2241⟩,Z3351⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6683,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z7833,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3647⟩,⟨⟨Z550,Z5242,Z550,Z550⟩,⟨(R u103 Z1796 103),Z6866,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u84 Z2670 84),(R Z3980 u72 72)⟩,⟨⟨(R u84 Z921 84),(R (R Z5496 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z7229,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,Z2953,Z4362⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4730,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1231,Z5741,Z1231,Z1231⟩,⟨(R u45 Z2303 45),(R Z7677 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3434⟩,⟨⟨Z293,(R (R Z5099 u60 60) u124 124),Z293,Z293⟩,⟨(R u29 Z1554 29),Z6750,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2510 113),Z3759⟩,⟨⟨(R u12 Z579 12),Z5303,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1846,Z6947,Z1846,Z1846⟩,Z2752,(R (R (R Z4038 u60 60) u72 72) u124 124)⟩,⟨⟨(R u84 Z1022 84),Z5538,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z2107 u42 42),(R Z7361 u64 64),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3042,(R (R Z4458 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4802 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1323,Z5785,Z1323,Z1323⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7729 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3500⟩,⟨⟨(R u103 Z341 103),Z5126,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6802,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u49 Z2531 49),Z3820⟩,⟨⟨(R u80 Z708 80),(R (R Z5428 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u104 Z1863 104),Z7004,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R Z2810 u39 39),Z4156⟩,⟨⟨(R u84 Z1040 84),Z5583,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u106 Z2180 106),Z7509,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3211,Z4520⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1375,Z5855,Z1375,Z1375⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7780,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3591⟩,⟨⟨(R u65 Z434 65),Z5188,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6829,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2591 49),Z3868⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5451 u60 60) u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u104 Z1951 104),(R Z7136 u64 64),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2844,(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u94 Z1135 94),Z5642,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2220,Z7571,Z2220,Z2220⟩,(R Z3312 u124 124),(R (R Z4610 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4710 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1205,Z5701,Z1205,Z1205⟩,⟨(R u12 Z2251 12),Z7645,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3359⟩,⟨⟨Z249,(R Z4899 u72 72),Z249,Z249⟩,⟨(R u29 Z1477 29),(R Z6730 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z7844,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3661⟩,⟨⟨Z557,Z5264,Z557,Z557⟩,⟨Z1820,Z6876,Z1820,Z1820⟩,(R u113 Z2708 113),(R Z3992 u72 72)⟩,⟨⟨(R Z959 u20 20),Z5501,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z2022 103),(R Z7247 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u106 Z2982 106),Z4402⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4763 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1240 84),Z5745,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2315 109),(R Z7686 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3456⟩,⟨⟨(R Z297 u72 72),Z5105,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1564 29),Z6757,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2517 113),Z3763⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5308,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u104 Z1850 104),(R Z6958 u64 64),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2762,(R Z4043 u72 72)⟩,⟨⟨(R u84 Z1026 84),(R (R Z5548 u60 60) u124 124),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u106 Z2164 106),Z7389,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3047 u124 124),Z4466⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4811 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1330 u30 30),(R (R Z5804 u60 60) u124 124),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7751,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3528⟩,⟨⟨(R Z347 u72 72),Z5156,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u94 (R u80 Z1648 80) 94),Z6809,(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,(R u113 Z2551 113),Z3827⟩,⟨⟨(R Z745 u16 16),Z5432,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1894 u39 39),Z7029,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2818,(R (R Z4179 u60 60) u124 124)⟩,⟨⟨Z1095,Z5599,Z1095,Z1095⟩,⟨(R u106 Z2185 106),(R Z7521 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3242,(R (R Z4542 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4850 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1406,(R (R Z5861 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2421 109),Z7789,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3615⟩,⟨⟨(R u12 Z471 12),Z5192,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u106 Z1749 106),(R Z6838 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2605 113),Z3877⟩,⟨⟨Z830,(R (R Z5461 u60 60) u124 124),Z830,Z830⟩,⟨(R u104 Z1963 104),(R Z7157 u64 64),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u104 Z2872 104),Z4250⟩,⟨⟨Z1155,(R (R Z5647 u60 60) u124 124),Z1155,Z1155⟩,⟨Z2225,(R Z7596 u64 64),Z2225,Z2225⟩,(R Z3316 u124 124),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1215,(R (R Z5714 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u106 Z2270 106),Z7653,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3385⟩,⟨⟨Z262,(R Z4903 u72 72),Z262,Z262⟩,⟨(R u94 (R u93 Z1529 93) 94),Z6736,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,⟨(R u49 Z2495 49),(R Z7848 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3679⟩,⟨⟨(R Z562 u76 76),Z5275,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1827,(R Z6882 u64 64),Z1827,Z1827⟩,Z2742,(R Z4007 u72 72)⟩,⟨⟨(R u84 Z968 84),(R (R Z5507 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z7285,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R Z2994 u124 124),Z4418⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4774 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1260 29),(R (R Z5751 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7698,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3465⟩,⟨⟨Z306,(R (R Z5112 u60 60) u124 124),Z306,Z306⟩,⟨(R u29 Z1568 29),Z6768,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2522,Z3771⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5312,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1854,Z6975,Z1854,Z1854⟩,Z2783,Z4124⟩,⟨⟨(R u84 Z1030 84),Z5558,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u106 Z2171 106),(R Z7500 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u45 (R u29 Z3115 29) 45),Z4498⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4817 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1349,Z5809,Z1349,Z1349⟩,⟨(R u109 Z2365 109),Z7761,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3545⟩,⟨⟨Z365,(R (R Z5162 u60 60) u124 124),Z365,Z365⟩,⟨(R u80 Z1652 80),Z6819,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u113 Z2558 113),Z3847⟩,⟨⟨(R u80 Z759 80),Z5438,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7094 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2827 103),Z4194⟩,⟨⟨Z1108,Z5607,Z1108,Z1108⟩,⟨Z2189,Z7536,Z2189,Z2189⟩,Z3292,Z4550⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4858 u72 72),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1410 u89 89),(R (R Z5867 u60 60) u124 124),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2435,(R Z7796 u64 64),Z2435,Z2435⟩,Z3620⟩,⟨⟨(R Z506 u76 76),Z5217,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u106 Z1758 106),Z6849,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u113 Z2615 113),Z3881⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5470 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1975,(R Z7169 u64 64),Z1975,Z1975⟩,(R u104 Z2883 104),Z4345⟩,⟨⟨Z1170,(R (R Z5651 u60 60) u124 124),Z1170,Z1170⟩,⟨Z2232,(R Z7617 u64 64),Z2232,Z2232⟩,Z3325,Z4678⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1196 u85 85) u95 95),Z5674,(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨Z2238,(R Z7629 u64 64),Z2238,Z2238⟩,Z3337⟩,⟨⟨Z194,(R (R (R Z4873 u60 60) u72 72) u124 124),Z194,Z194⟩,⟨(R u12 Z1425 12),(R (R Z5872 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z7829 u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3641⟩,⟨⟨(R u12 Z519 12),Z5229,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1788 u39 39),(R Z6855 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2651 u20 20),(R (R Z3963 u60 60) u124 124)⟩,⟨⟨(R Z905 u20 20),Z5480,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z7187 u64 64),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R u49 Z2895 49),Z4354⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4726 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1226 u20 20),Z5724,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u45 Z2299 45),(R Z7659 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3399⟩,⟨⟨Z283,Z5093,Z283,Z283⟩,⟨(R u94 (R u93 Z1534 93) 94),Z6745,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u113 Z2507 113),Z3735⟩,⟨⟨(R u12 Z573 12),Z5299,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1838,Z6912,Z1838,Z1838⟩,Z2749,(R Z4030 u72 72)⟩,⟨⟨(R u84 Z1019 84),(R (R Z5518 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u104 (R Z2082 u72 72) 104),Z7346,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,(R Z3023 u60 60),Z4436⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4799 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,Z5778,Z1316,Z1316⟩,⟨(R u45 Z2337 45),Z7724,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3495⟩,⟨⟨(R Z325 u39 39),Z5123,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R (R Z1628 u30 30) u64 64),Z6797,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,(R u49 Z2528 49),Z3799⟩,⟨⟨(R Z693 u16 16),Z5425,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1860,(R Z6991 u64 64),Z1860,Z1860⟩,Z2796,Z4148⟩,⟨⟨(R u84 Z1035 84),(R (R Z5578 u60 60) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u106 Z2177 106),Z7506,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R (R Z3182 u30 30) u64 64),Z4510⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4825 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1363,(R (R Z5815 u60 60) u124 124),Z1363,Z1363⟩,⟨(R u45 Z2395 45),Z7777,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3572⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5184 u60 60) u124 124),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6825,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2587 49),Z3857⟩,⟨⟨(R u80 Z819 80),Z5443,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1947 u40 40),(R Z7117 u64 64),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2835,Z4231⟩,⟨⟨(R Z1119 u30 30),(R (R Z5622 u60 60) u124 124),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2211,(R Z7560 u64 64),Z2211,Z2211⟩,Z3300,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4699 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1201,(R (R Z5695 u60 60) u124 124),Z1201,Z1201⟩,⟨Z2242,Z7636,Z2242,Z2242⟩,Z3352⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1474 29),Z6719,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u104 Z2478 104),Z7834,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3649⟩,⟨⟨Z551,(R (R Z5244 u60 60) u124 124),Z551,Z551⟩,⟨(R u103 Z1809 103),(R Z6868 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u84 Z2673 84),(R Z3983 u72 72)⟩,⟨⟨Z934,Z5498,Z934,Z934⟩,⟨(R u104 (R u103 Z2013 103) 104),Z7235,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z2964,Z4366⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4732,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1232 84),Z5742,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2305 45),Z7680,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3451⟩,⟨⟨(R Z294 u72 72),Z5100,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1555 29),Z6751,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2511 113),Z3760⟩,⟨⟨(R u12 Z580 12),(R (R Z5304 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1847,Z6950,Z1847,Z1847⟩,Z2753,(R (R (R Z4039 u60 60) u72 72) u124 124)⟩,⟨⟨(R u84 Z1023 84),(R (R Z5539 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7369 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3043,(R (R Z4459 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4804 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,(R (R Z5786 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u109 Z2357 109),(R Z7732 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3501⟩,⟨⟨Z343,Z5139,Z343,Z343⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z6803,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,(R u49 Z2532 49),Z3821⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z5429,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,⟨Z1864,(R Z7008 u64 64),Z1864,Z1864⟩,(R Z2811 u39 39),Z4175⟩,⟨⟨(R u84 Z1041 84),(R (R Z5584 u60 60) u124 124),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u106 Z2182 106),Z7510,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z3233 u64 64),Z4531⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4836 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1380,(R (R Z5857 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u109 Z2411 109),(R Z7781 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3595⟩,⟨⟨Z459,Z5189,Z459,Z459⟩,⟨Z1735,Z6830,Z1735,Z1735⟩,(R u113 Z2602 113),Z3873⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5458,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u104 Z1954 104),Z7138,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2847,(R (R Z4243 u60 60) u124 124)⟩,⟨⟨(R Z1144 u85 85),Z5643,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2221,(R Z7577 u64 64),Z2221,Z2221⟩,(R Z3313 u124 124),(R (R Z4611 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4711 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1209,(R (R Z5702 u60 60) u124 124),Z1209,Z1209⟩,⟨(R u12 Z2260 12),Z7646,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3372⟩,⟨⟨Z250,(R Z4900 u72 72),Z250,Z250⟩,⟨(R (R u29 Z1483 29) u30 30),Z6731,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R u49 Z2491 49),(R Z7845 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3672⟩,⟨⟨(R Z559 u76 76),(R (R Z5265 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1821,(R Z6877 u64 64),Z1821,Z1821⟩,(R (R Z2731 u85 85) u125 125),(R Z3998 u72 72)⟩,⟨⟨(R Z960 u20 20),(R (R Z5503 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z2029 103),(R Z7277 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u106 Z2989 106),(R (R Z4412 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4765 u60 60) u72 72) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1245 84),(R (R Z5747 u60 60) u124 124),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z2318 109),(R Z7687 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3458⟩,⟨⟨(R Z299 u72 72),Z5106,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1565 29),Z6759,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2518 113),Z3764⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5309,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u104 Z1851 104),(R Z6970 u64 64),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2771,(R Z4044 u72 72)⟩,⟨⟨(R u84 Z1027 84),Z5549,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u106 Z2165 106),Z7390,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R Z3048 u124 124),Z4470⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4812 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 Z1345 94),Z5806,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z7753 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3531⟩,⟨⟨Z354,Z5159,Z354,Z354⟩,⟨(R u80 Z1649 80),Z6811,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u113 Z2552 113),Z3829⟩,⟨⟨(R Z747 u16 16),Z5433,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7030 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2821 103),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z1101,Z5604,Z1101,Z1101⟩,⟨(R u106 Z2186 106),(R Z7530 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R (R Z3260 u95 95) u125 125),(R (R Z4543 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4855 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1407 u89 89) u95 95),(R (R Z5863 u60 60) u124 124),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7790 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3617⟩,⟨⟨(R u106 Z492 106),Z5211,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1754,Z6843,Z1754,Z1754⟩,(R u113 Z2612 113),Z3878⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5463,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u104 Z1965 104),Z7158,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u104 Z2876 104),Z4318⟩,⟨⟨Z1158,Z5648,Z1158,Z1158⟩,⟨Z2229,Z7598,Z2229,Z2229⟩,Z3319,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1216,Z5719,Z1216,Z1216⟩,⟨Z2273,Z7654,Z2273,Z2273⟩,Z3392⟩,⟨⟨Z263,Z5064,Z263,Z263⟩,⟨(R u94 (R u93 Z1530 93) 94),Z6739,(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,⟨(R u49 Z2497 49),(R Z7850 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3697⟩,⟨⟨(R Z563 u76 76),Z5279,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1828,Z6894,Z1828,Z1828⟩,Z2743,(R Z4008 u72 72)⟩,⟨⟨Z988,Z5508,Z988,Z988⟩,⟨(R u104 (R u103 Z2061 103) 104),Z7308,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,Z2999,Z4422⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4778 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1261 29),Z5752,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2329,(R Z7704 u64 64),Z2329,Z2329⟩,Z3488⟩,⟨⟨Z308,Z5113,Z308,Z308⟩,⟨(R u29 Z1569 29),Z6772,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2524 49),Z3773⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5418,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u104 Z1855 104),Z6977,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2784,Z4130⟩,⟨⟨(R u84 Z1031 84),Z5573,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u106 Z2173 106),Z7501,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4502 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4821 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1350 94),(R (R Z5811 u60 60) u124 124),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u45 Z2383 45),(R Z7762 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3546⟩,⟨⟨(R Z374 u16 16),Z5163,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6820,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2576 49),Z3850⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z5439,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1924,Z7100,Z1924,Z1924⟩,(R u103 Z2829 103),Z4200⟩,⟨⟨Z1111,Z5612,Z1111,Z1111⟩,⟨Z2197,(R Z7538 u64 64),Z2197,Z2197⟩,Z3293,Z4567⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4862 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1412 u89 89) u95 95),Z5868,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7822 u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3632⟩,⟨⟨Z512,Z5218,Z512,Z512⟩,⟨Z1761,Z6851,Z1761,Z1761⟩,(R u113 Z2616 113),Z3882⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5472,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z7171 u64 64),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R u104 Z2885 104),Z4346⟩,⟨⟨Z1180,Z5653,Z1180,Z1180⟩,⟨Z2233,Z7618,Z2233,Z2233⟩,Z3327,(R (R Z4682 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4695,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1198 u85 85) u95 95),(R (R Z5677 u60 60) u124 124),(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨Z2239,(R Z7631 u64 64),Z2239,Z2239⟩,Z3339⟩,⟨⟨(R u1 Z195 1),(R Z4874 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1441 84),(R Z6529 u64 64),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R Z7831 u64 64),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3642⟩,⟨⟨(R u12 Z522 12),(R (R Z5232 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1789,Z6864,Z1789,Z1789⟩,(R (R Z2652 u20 20) u60 60),(R Z3978 u72 72)⟩,⟨⟨(R Z906 u20 20),Z5494,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z7203,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u113 Z2921 113),(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4727 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1228 84),Z5739,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 Z2300 45),Z7669,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3403⟩,⟨⟨Z291,Z5096,Z291,Z291⟩,⟨(R u94 (R u93 Z1535 93) 94),(R Z6747 u64 64),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u113 Z2508 113),Z3756⟩,⟨⟨(R u12 Z574 12),(R (R Z5300 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1840 u40 40),(R Z6916 u64 64),(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z2750,(R Z4034 u72 72)⟩,⟨⟨(R u84 Z1020 84),Z5521,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2083,Z7347,Z2083,Z2083⟩,Z3037,Z4446⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4800 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1321,(R (R Z5780 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u45 Z2338 45),Z7725,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3496⟩,⟨⟨(R Z326 u39 39),(R (R Z5124 u60 60) u124 124),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z6799,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u49 Z2529 49),Z3810⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5426,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u104 Z1861 104),Z6996,(R u104 Z1861 104),(R u104 Z1861 104)⟩,Z2802,Z4152⟩,⟨⟨(R u84 Z1036 84),Z5579,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u106 Z2178 106),Z7507,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3195,Z4515⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4827 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1368,Z5816,Z1368,Z1368⟩,⟨(R u45 Z2398 45),Z7778,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3575⟩,⟨⟨(R u1 Z408 1),Z5185,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6827,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2588 49),Z3861⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z5445,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R Z1948 u40 40),Z7121,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2840,Z4235⟩,⟨⟨(R Z1120 u30 30),Z5623,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2212,(R Z7563 u64 64),Z2212,Z2212⟩,Z3305,Z4599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4700 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1203,(R (R Z5699 u60 60) u124 124),Z1203,Z1203⟩,⟨Z2247,(R Z7642 u64 64),Z2247,Z2247⟩,Z3353⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R Z4896 u72 72),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u29 Z1475 29),Z6724,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z7835,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,Z3651⟩,⟨⟨Z555,Z5246,Z555,Z555⟩,⟨Z1815,(R Z6873 u64 64),Z1815,Z1815⟩,(R Z2675 u124 124),(R Z3984 u72 72)⟩,⟨⟨(R Z957 u20 20),Z5499,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z2016 103),(R Z7237 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z2970 u42 42) u60 60),Z4378⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4754 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1234 84),Z5743,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u45 Z2312 45),(R Z7681 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3452⟩,⟨⟨(R Z295 u72 72),Z5101,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1556 29),Z6753,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2512 113),Z3761⟩,⟨⟨(R u12 Z581 12),Z5305,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1848,Z6954,Z1848,Z1848⟩,Z2754,(R (R (R Z4040 u60 60) u72 72) u124 124)⟩,⟨⟨(R u84 Z1024 84),Z5540,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z7382 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3044,(R (R Z4460 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4809 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1328 u30 30),(R (R Z5787 u60 60) u124 124),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2358 109),Z7738,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3505⟩,⟨⟨(R u103 Z344 103),(R (R Z5145 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z6805 u64 64),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,(R u113 Z2549 113),Z3823⟩,⟨⟨(R u80 Z712 80),Z5430,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1868,Z7017,Z1868,Z1868⟩,(R Z2812 u39 39),Z4176⟩,⟨⟨(R u29 Z1044 29),(R (R Z5585 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u106 Z2183 106),(R Z7511 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R Z3234 u64 64),Z4534⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4837 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1383,Z5859,Z1383,Z1383⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7786 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3613⟩,⟨⟨(R u12 Z460 12),(R (R Z5190 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1736 u42 42),Z6832,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2603 113),Z3874⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5459,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u104 Z1961 104),(R Z7144 u64 64),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R (R Z2864 u40 40) u64 64),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z1148,(R (R Z5644 u60 60) u124 124),Z1148,Z1148⟩,⟨Z2223,Z7581,Z2223,Z2223⟩,Z3314,(R (R Z4612 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4712 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1210,(R (R Z5705 u60 60) u124 124),Z1210,Z1210⟩,⟨(R (R Z2263 u42 42) u60 60),Z7648,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,Z3382⟩,⟨⟨Z259,(R (R (R Z4901 u60 60) u72 72) u124 124),Z259,Z259⟩,⟨(R u94 (R u93 Z1527 93) 94),Z6734,(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,⟨(R u49 Z2492 49),Z7846,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3675⟩,⟨⟨(R Z560 u76 76),Z5266,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1822,Z6878,Z1822,Z1822⟩,Z2734,(R Z4000 u72 72)⟩,⟨⟨Z962,Z5505,Z962,Z962⟩,⟨(R u104 (R u103 Z2057 103) 104),Z7278,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u106 Z2991 106),Z4414⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4767 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1251 u72 72),Z5749,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2319 109),Z7690,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3460⟩,⟨⟨Z300,Z5109,Z300,Z300⟩,⟨(R u29 Z1566 29),Z6760,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2519 113),Z3767⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5310 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1852,Z6971,Z1852,Z1852⟩,Z2781,(R Z4046 u72 72)⟩,⟨⟨(R u84 Z1028 84),(R (R Z5556 u60 60) u124 124),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u106 Z2166 106),(R Z7394 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3049 u124 124),Z4477⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4814 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1346 94),Z5807,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u109 Z2363 109),(R Z7758 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3534⟩,⟨⟨Z356,Z5160,Z356,Z356⟩,⟨Z1650,Z6815,Z1650,Z1650⟩,(R u113 Z2554 113),Z3830⟩,⟨⟨(R Z748 u16 16),Z5434,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1906 109),(R Z7033 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2822,Z4184⟩,⟨⟨Z1102,(R (R Z5605 u60 60) u124 124),Z1102,Z1102⟩,⟨(R u106 Z2187 106),Z7532,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R Z3261 u95 95) u125 125),(R (R Z4544 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1408 u89 89) u95 95),Z5864,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7793 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3618⟩,⟨⟨(R u106 Z503 106),Z5213,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u106 Z1755 106),Z6845,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u113 Z2613 113),Z3879⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5467,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u104 Z1966 104),Z7165,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u104 Z2878 104),Z4322⟩,⟨⟨Z1167,Z5649,Z1167,Z1167⟩,⟨Z2230,(R Z7604 u64 64),Z2230,Z2230⟩,Z3320,Z4619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4722 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1217,Z5720,Z1217,Z1217⟩,⟨(R u106 Z2279 106),Z7655,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3393⟩,⟨⟨Z267,(R (R Z5070 u60 60) u124 124),Z267,Z267⟩,⟨(R u94 (R u93 Z1531 93) 94),Z6741,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨(R u49 Z2502 49),(R Z7851 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3716⟩,⟨⟨(R u12 Z567 12),Z5281,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1832,(R Z6900 u64 64),Z1832,Z1832⟩,Z2744,(R Z4015 u72 72)⟩,⟨⟨(R u84 Z1016 84),Z5511,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z7332,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,Z3011,Z4426⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1278,(R (R Z5758 u60 60) u124 124),Z1278,Z1278⟩,⟨(R u45 Z2331 45),Z7712,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3489⟩,⟨⟨Z321,Z5114,Z321,Z321⟩,⟨Z1606,(R Z6778 u64 64),Z1606,Z1606⟩,(R u49 Z2525 49),Z3774⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5420,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u104 Z1856 104),Z6979,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2786,Z4134⟩,⟨⟨(R u84 Z1032 84),(R (R Z5574 u60 60) u124 124),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u106 Z2174 106),Z7502,(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3158,(R (R Z4503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4822 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1353,Z5812,Z1353,Z1353⟩,⟨(R u45 Z2385 45),(R Z7765 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3547⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5179,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6822,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2578 49),Z3853⟩,⟨⟨(R u80 Z806 80),(R (R Z5440 u60 60) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1943,(R Z7106 u64 64),Z1943,Z1943⟩,(R u103 Z2830 103),Z4210⟩,⟨⟨Z1114,(R (R Z5614 u60 60) u124 124),Z1114,Z1114⟩,⟨Z2198,(R Z7551 u64 64),Z2198,Z2198⟩,Z3294,(R (R Z4579 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4865 u60 60) u72 72) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1413,(R (R Z5869 u60 60) u124 124),Z1413,Z1413⟩,⟨(R (R Z2458 u16 16) u64 64),Z7824,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3633⟩,⟨⟨(R u12 Z513 12),(R (R Z5219 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1765,Z6852,Z1765,Z1765⟩,(R u113 Z2617 113),Z3883⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5475,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z7172 u64 64),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R u104 Z2886 104),Z4350⟩,⟨⟨Z1181,Z5659,Z1181,Z1181⟩,⟨Z2235,Z7623,Z2235,Z2235⟩,Z3328,(R (R Z4683 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20522 ok20522)
