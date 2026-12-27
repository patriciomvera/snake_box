import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s29338 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 990895282651873428) (lf 123151745450051) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933166964805) (lf 1080962877219536926) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 135249997512726) (lf 15906709733) (lf 15906709733))) (node (node (lf 1188959098322862084) (lf 878288798419763216) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 128104447385737) (lf 100067638902800) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939107644646129676) (lf 8265042159511796252716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900154029) (lf 135256305746036) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046286980775231620) (lf 100066027659292) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781442908838841073806) (lf 98967724687406) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309215443) (lf 963880277192114248) (lf 16309215443) (lf 16309215443)) (lf 16577880275)) (node (node (lf 86321931657363) (lf 94563637682220) (lf 86321931657363) (lf 86321931657363)) (node (lf 1400987) (lf 819750800162406428) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 118756383326216) (lf 1728715) (lf 1728715)) (lf 3514795))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 963853892805378064) (lf 1351843) (lf 1351843)) (node (lf 48933703852041) (lf 1008893184392724510) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 17181229094) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261177481) (lf 1008895936393117712) (lf 110512261177481) (lf 110512261177481)) (node (lf 15771984011) (lf 8855337954478412857360) (lf 15771984011) (lf 15771984011)) (node (lf 14027415751) (lf 963869287981432878) (lf 14027415751) (lf 14027415751)) (node (lf 16175194347) (lf 7969930296323065118788) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671497359) (lf 1080971123422527516) (lf 10671497359) (lf 10671497359)) (node (lf 1080961229026328720) (lf 112162401091660) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151174) (lf 738675560435449868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781943)) (node (node (lf 1252047976952643590) (lf 918841538044854318) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12819292335) (lf 963870386285101084) (lf 12819292335) (lf 12819292335)) (node (lf 1810589) (lf 7969930263337716285448) (lf 1810589) (lf 1810589)) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 6420178585559972954128) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906181) (lf 109963377967176) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161865) (lf 130855037943876) (lf 7584161865) (lf 7584161865))) (node (node (lf 7453250302387237781643) (lf 107214061895726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 85772108202012) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 8855401021365870575662) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 1153049062452035672) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250851340) (lf 918823944785068062) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1098981675319574676) (lf 131951596798036) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108004270018969750) (lf 14496522328) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 17248985309)) (node (node (lf 118209782145159) (lf 117659825102934) (lf 118209782145159) (lf 118209782145159)) (node (lf 46734412161093) (lf 8855401011470265925660) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589652184) (lf 130851279847436) (lf 140752589652184) (lf 140752589652184)) (lf 3178789))) (node (node (node (lf 2617434119) (lf 3277173) (lf 2617434119) (lf 2617434119)) (node (lf 127004935774343) (lf 6420241635954756255760) (lf 127004935774343) (lf 127004935774343)) (node (lf 1679563) (lf 7895990184446622285868) (lf 1679563) (lf 1679563)) (node (lf 109412288176133265261412394) (lf 127557845188696) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112710479093899) (lf 131951596798019) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142328842320922066958) (lf 12080971928) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16174948553) (lf 1080981570393604182) (lf 16174948553) (lf 16174948553)) (lf 132507057660081)) (node (node (lf 936845489248256136) (lf 12080971939) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 499755) (lf 783718704608559132) (lf 499755) (lf 499755)) (node (lf 1008925627905540248) (lf 891820486613844036) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17181819070)) (node (node (lf 118757524668552) (lf 963880284506996808) (lf 118757524668552) (lf 118757524668552)) (node (lf 1630279) (lf 7895981169550786134046) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 129751902421006) (lf 1892515) (lf 1892515)) (lf 3457327)))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 10551816850382935736334) (lf 1080981565829988419) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729796874311) (lf 963870386419318814) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 108862657576996) (lf 16443613413) (lf 16443613413))) (node (node (lf 1188989885118226438) (lf 98966986424336) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8560081976655523119240) (lf 963869285968166928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323589) (lf 8265060173910305767468) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177901) (lf 972874287676063782) (lf 16175177901) (lf 16175177901))) (node (node (lf 17043571204103) (lf 918820090991370268) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318524526761) (lf 95667712852014) (lf 97318524526761) (lf 97318524526761)) (node (lf 64327403610181) (lf 1080976068271833164) (lf 64327403610181) (lf 64327403610181)) (lf 7852679253)) (node (node (lf 99516339658901) (lf 1008900885470511148) (lf 99516339658901) (lf 99516339658901)) (node (lf 499741) (lf 8264925057125391384604) (lf 499741) (lf 499741)) (node (lf 1810525) (lf 17180983304) (lf 1810525) (lf 1810525)) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 756690508969115664) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 8855446048566051340318) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 14496956504) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454313395251101828) (lf 1080971122617221136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538124849165) (lf 8855355968876922372112) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027382927) (lf 918834391219273774) (lf 14027382927) (lf 14027382927)) (node (lf 1974511) (lf 8707836088069808390212) (lf 1974511) (lf 1974511))) (node (node (lf 11745222795) (lf 878296495940796446) (lf 11745222795) (lf 11745222795)) (node (lf 12282405043) (lf 131953610391664) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415315) (lf 10067337238) (lf 135804250415315) (lf 135804250415315)) (lf 974965)) (node (node (lf 87421443301511) (lf 1008901984982138926) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564847) (lf 900805693018800156) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 1153040260990173192) (lf 1843297) (lf 1843297)) (lf 3293463))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 7526983229984559317008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119311039013001) (lf 1008916278968844360) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388489) (lf 118760544075846) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 24740957921293) (lf 12215148696) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 92369581178910) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395921) (lf 131953610621040) (lf 53331750395921) (lf 53331750395921)) (lf 1657386792662171728)) (node (node (lf 97316511015053) (lf 107212987596830) (lf 97316511015053) (lf 97316511015053)) (node (lf 135801968418983) (lf 756691609286066204) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 15972810779) (lf 5973401685) (lf 5973401685)) (lf 140753864851676)) (node (node (lf 7896026202252887867526) (lf 123158390014048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 97926090784102505085681668) (lf 98967322083358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827427) (lf 972874285931233292) (lf 827427) (lf 827427)) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 774698306382430224) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663115) (lf 900818893063913516) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 135254426697816) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 878288799225069596) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524510351) (lf 11275534420) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948497) (lf 1008916279908368456) (lf 16174948497) (lf 16174948497)) (lf 141303419117745)) (node (node (lf 3422724115) (lf 11275624532) (lf 3422724115) (lf 3422724115)) (node (lf 1007679) (lf 963862689703706652) (lf 1007679) (lf 1007679)) (node (lf 761939) (lf 972885282054144068) (lf 761939) (lf 761939)) (lf 17248952545)) (node (node (lf 1302683) (lf 112155823800387) (lf 1302683) (lf 1302683)) (node (lf 98531217821732469624815622) (lf 819750800296624158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 972874286065451022) (lf 1990851) (lf 1990851)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 855771350710796430) (lf 92369178460176) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259986953) (lf 900806792530427934) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 135250937036836) (lf 16443547813) (lf 16443547813))) (node (node (lf 110510650499207) (lf 900827137522073616) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 918834389206007824) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1080958476085788716) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 1044953872617767000) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25840603750407) (lf 107212853379100) (lf 25840603750407) (lf 25840603750407)) (node (lf 132503030849705) (lf 12215287960) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762089264516544363790356) (lf 1008923970718318676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134706416615604)) (node (node (lf 810733705035423890) (lf 1080958476085649452) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1548469) (lf 918833290499686428) (lf 1548469) (lf 1548469)) (node (lf 6241820749) (lf 7674728314962298044424) (lf 6241820749) (lf 6241820749)) (lf 3244301))) (node (node (node (lf 2483134469) (lf 3539291) (lf 2483134469) (lf 2483134469)) (node (lf 1315106069256880132) (lf 819740903752302608) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119311039013063) (lf 963864889532268588) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577847527) (lf 16376004724) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 86871619690526) (lf 1138699) (lf 1138699)) (node (lf 11068532865973856059404) (lf 8855401004873196158992) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040681615) (lf 1080963977804906542) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 8560226107782356140102) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745353871) (lf 98966649987102) (lf 11745353871) (lf 11745353871)) (node (lf 16308953267) (lf 1008916277895102536) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 1441947) (lf 135804250415255) (lf 135804250415255)) (lf 7852597337)) (node (node (lf 118207768879239) (lf 1080971124630487086) (lf 118207768879239) (lf 118207768879239)) (node (lf 581699) (lf 918820091528314908) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 91268860657676) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440925))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 1324114368627269666) (lf 8855148803294062952464) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 7969930299079227113608) (lf 117659019165780) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461640) (lf 17181491270) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42333143932933) (lf 112163273506892) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709976289488486540) (lf 100066162573342) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843385361) (lf 1080973873812209736) (lf 62127843385361) (lf 62127843385361)) (lf 132507192107217)) (node (node (lf 97316510998665) (lf 1008895937332641822) (lf 97316510998665) (lf 97316510998665)) (node (lf 855784546461073558) (lf 819742004069253148) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288981) (lf 16510050422) (lf 6510288981) (lf 6510288981)) (lf 134156258083004)) (node (node (lf 119307280507029) (lf 12214501443) (lf 119307280507029) (lf 119307280507029)) (node (lf 112713432342661) (lf 1008898686111711262) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 8707836057283482812428) (lf 1892581) (lf 1892581)) (lf 3227943))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824421) (lf 810743600102359056) (lf 97318121824421) (lf 97318121824421)) (node (lf 42336231399437) (lf 1008905284121002028) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 135255500439656) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049477) (lf 783715955829489692) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015240155279) (lf 98967590469676) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085556881) (lf 1080976072969683020) (lf 123709085556881) (lf 123709085556881)) (lf 9445818464107209818288)) (node (node (lf 12013723795) (lf 131952670957680) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 810742501396021276) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 1044943975603830854) (lf 778315) (lf 778315)) (lf 3219847)) (node (node (lf 10478020865789331144716) (lf 1008918473160097859) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13490512007) (lf 8264925058224903012382) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 114359142055956) (lf 7315726437) (lf 7315726437)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 855771350710796430) (lf 100065759854608) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57730333745221) (lf 7896125284738862252062) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 114360350015526) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187370117) (lf 79170474893328) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234443) (lf 1080963975791640592) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 100067639148590) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856929839) (lf 7674737355146901635140) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731956875) (lf 1008892084880957468) (lf 9731956875) (lf 9731956875)) (node (lf 132503030833297) (lf 117659825012822) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 1269883) (lf 48934106488855) (lf 48934106488855)) (lf 1684411689229664342)) (node (node (lf 1237015) (lf 107214598946862) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1080962877085319196) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 7674737322161552801800) (lf 1843421) (lf 1843421)) (lf 3375377))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063557) (lf 7895909104260166680592) (lf 99517145063557) (lf 99517145063557)) (node (lf 119310502125705) (lf 963865989043896366) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 114362363281476) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 94568939978796) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 783712107270357020) (lf 95119232770189) (lf 95119232770189)) (node (lf 130855844003982) (lf 8265060175009817395246) (lf 130855844003982) (lf 130855844003982)) (node (lf 16040911023) (lf 8707836094666878156880) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 100066161877022) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 1008918476918358092) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 13288562758) (lf 135804116066455) (lf 135804116066455)) (lf 1693418338862825560)) (node (node (lf 118209782145171) (lf 109963242963011) (lf 118209782145171) (lf 118209782145171)) (node (lf 1630403) (lf 963856087936303132) (lf 1630403) (lf 1630403)) (node (lf 141302345474265) (lf 114358605185036) (lf 141302345474265) (lf 141302345474265)) (lf 3408159))) (node (node (node (lf 4764803079) (lf 3244399) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 900812294115098640) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443753096) (lf 1080987067146436704) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110232232) (lf 130855843250256) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 86321394720907) (lf 117660831645782) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 1008893188150919198) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206733) (lf 1080976072835465292) (lf 15101206733) (lf 15101206733)) (lf 141303419347177)) (node (node (lf 792713258540826760) (lf 1080950779504255006) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1107989974220062870) (lf 7895918118056491204636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509721) (lf 2097275) (lf 123709622509721) (lf 123709622509721)) (lf 16577847487)) (node (node (lf 972861642219094152) (lf 123158390030432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 918844288368394372) (lf 819749700784979998) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876131) (lf 108861181181966) (lf 1876131) (lf 1876131)) (lf 3391789))) (node (node (node (lf 13356032135) (lf 734172510832263184) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289447) (lf 783705505637187600) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162573) (lf 963870387358842924) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177963) (lf 17181802604) (lf 16175177963) (lf 16175177963))) (node (node (lf 6346382602072256233604) (lf 98966986522652) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 94568201224236) (lf 131403384971407) (lf 131403384971407)) (node (lf 132506252353681) (lf 1080981570527821910) (lf 132506252353681) (lf 132506252353681)) (lf 7852679219)) (node (node (lf 1220629) (lf 100067102187564) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 7895981168451274506268) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 11812274184) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326211)) (node (node (lf 103914386137229) (lf 1080976073842098252) (lf 103914386137229) (lf 103914386137229)) (node (lf 14430036103) (lf 918833290633904158) (lf 14430036103) (lf 14430036103)) (node (lf 7315693605) (lf 11812388886) (lf 7315693605) (lf 7315693605)) (lf 3227973))))) (node (node (node (node (node (lf 548871) (lf 3227975) (lf 548871) (lf 548871)) (node (lf 990895282651873420) (lf 123158389325908) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729259987013) (lf 900819991636017182) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 17181098006) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205138888510980100) (lf 92369916657680) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104984289417) (lf 900818891184865296) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871749) (lf 8855337969871575646252) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 17181868148) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046286980976582788) (lf 900805692213452828) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959783715651726) (lf 100067236315182) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 1080973869248577608) (lf 14430134419) (lf 14430134419)) (lf 16577880243)) (node (node (lf 99516071190675) (lf 963864889196724268) (lf 99516071190675) (lf 99516071190675)) (node (lf 855787295240175770) (lf 7527055294175667142684) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728667) (lf 127552476479496) (lf 1728667) (lf 1728667)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1008889889079164944) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 1080950779504394270) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 13154779204) (lf 7986798663) (lf 7986798663))) (node (node (lf 110512261243017) (lf 1008885487811190800) (lf 110512261243017) (lf 110512261243017)) (node (lf 8633859947400709554314) (lf 918813494458548240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730827) (lf 1008905284255219758) (lf 16040730827) (lf 16040730827)) (node (lf 16175194347) (lf 8560226106682844512324) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 92369916772382) (lf 11745239183) (lf 11745239183)) (node (lf 1080961229026295952) (lf 12215058516) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103366625961301253300994070) (lf 882790748511567884) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16577650871)) (node (node (lf 87421443301523) (lf 95663149309998) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819292319) (lf 1008906382558887964) (lf 12819292319) (lf 12819292319)) (node (lf 6510338135) (lf 8560226073697495678984) (lf 6510338135) (lf 6510338135)) (lf 3162391))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 810734804009205776) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502109321) (lf 123157517500512) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040712) (lf 135253084520516) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155085) (lf 12080840739) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 963856092365504540) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418185) (lf 8855446057362144362542) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 9076897081329353392216) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250851336) (lf 918821190502998046) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1098977826827436180) (lf 1008923974476496982) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108003719927611542) (lf 15570526312) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17248919773)) (node (node (lf 6715326495144419672198) (lf 117659824472131) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 55531042086981) (lf 8855446047466539712540) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589652176) (lf 134149814779916) (lf 140752589652176) (lf 140752589652176)) (lf 3195173))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (node (lf 100617059360903) (lf 810742500590714896) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772262603) (lf 8264925065921484406828) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 129756868477016) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 131954482806896) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142328850567594852366) (lf 12215189656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027399313) (lf 1080987067951743072) (lf 14027399313) (lf 14027399313)) (lf 141303419314385)) (node (node (lf 936845489248239752) (lf 12215189667) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 499739) (lf 98967322066972) (lf 499739) (lf 499739)) (node (lf 123159866687640) (lf 936856485035114564) (lf 123159866687640) (lf 123159866687640)) (lf 16510730430)) (node (node (lf 237595) (lf 1008916280780783688) (lf 237595) (lf 237595)) (node (lf 12027736550504451858498) (lf 8264916051025648255006) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990891) (lf 130851414065166) (lf 1990891) (lf 1990891)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 10551960965571011592206) (lf 1080987063388209219) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535120453641) (lf 1008906382693105694) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 118758262374436) (lf 15906676933) (lf 15906676933))) (node (node (lf 1188989885118226436) (lf 100065222090768) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1044928033423917192) (lf 1008905282241953808) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724033677) (lf 8855355984270085161004) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057627309) (lf 936856486444400708) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25839664226311) (lf 918841536836894748) (lf 25839664226311) (lf 25839664226311)) (node (lf 97318524526737) (lf 963865987970154542) (lf 97318524526737) (lf 97318524526737)) (node (lf 48933972254741) (lf 8265105227498765598796) (lf 48933972254741) (lf 48933972254741)) (lf 1675403390463279188)) (node (node (lf 99516071190661) (lf 1008900880973979692) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094009373) (lf 8855220867485170778140) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 936845488643768328) (lf 6510321749) (lf 6510321749)) (lf 3293449))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 1315075282931302404) (lf 6346382602065745772560) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 119310502125765) (lf 783720904437121068) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 15570698344) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454317793297612932) (lf 89620667891740) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 963849490866536464) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730767) (lf 100067235758126) (lf 16040730767) (lf 16040730767)) (node (lf 16175194287) (lf 1153040265016705092) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938911367) (lf 783715955963707422) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 918844285347528776) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 11007123492) (lf 119311441748119) (lf 119311441748119)) (lf 7986815065)) (node (node (lf 100615985504407) (lf 1008913530592428078) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564831) (lf 7896107269240841109532) (lf 1564831) (lf 1564831)) (node (lf 12986944728738600517712) (lf 1153049057083326472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326231))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 711647911599128592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035209) (lf 1080973873006903368) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388457) (lf 127556637229126) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42333143965709) (lf 12215058499) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 774706007527227422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418129) (lf 918844287226576968) (lf 62127843418129) (lf 62127843418129)) (lf 1657386792662138960)) (node (node (lf 114908697059469) (lf 963859941058854942) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968418967) (lf 6346391615862070296604) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 15973179502) (lf 53332287348809) (lf 53332287348809)) (lf 140753864851644)) (node (node (lf 7896026205551489900678) (lf 131953476264048) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 97926681079912863791333380) (lf 100066833711134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 140749300662284) (lf 843843) (lf 843843)) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 7895981161854204739600) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 918833291573428268) (lf 1679437) (lf 1679437)) (node (lf 1071986469458493610) (lf 17181638744) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95118293082253) (lf 92369916755996) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015240155303) (lf 117659019706454) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178579145) (lf 1080973873946427464) (lf 132505178579145) (lf 132505178579145)) (lf 9445818464107210014928)) (node (node (lf 10134659219) (lf 117659019796566) (lf 10134659219) (lf 10134659219)) (node (lf 417835) (lf 1008898685977493532) (lf 417835) (lf 417835)) (node (lf 1007709) (lf 972885279906660420) (lf 1007709) (lf 1007709)) (lf 17248952545)) (node (node (lf 1269907) (lf 112163272949836) (lf 1269907) (lf 1269907)) (node (lf 12027736550504384708614) (lf 7527055295275178770462) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990819) (lf 90169885884436) (lf 1990819) (lf 1990819)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1204359) (lf 1204359)) (node (lf 87421510402190) (lf 774702708455473168) (lf 87421510402190) (lf 87421510402190)) (node (lf 48933703852101) (lf 7896107270340352737310) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 17181212708) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325703) (lf 918813493921603600) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154485291) (lf 100065222492176) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 8265105209906579554348) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 1062968271127281752) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961448974183116652550) (lf 963859940924637212) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030849681) (lf 109963243618376) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762974726248130400632852) (lf 1080981565829988436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023543)) (node (node (lf 810731505810817156) (lf 98967723819043) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12684992669) (lf 98966516170780) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 7969876220142187741192) (lf 6241820701) (lf 6241820701)) (lf 3293453))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 99517413531813) (lf 7379400270195359711248) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 1008900885806055468) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 16510222454) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 107212988153886) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 8855446040869469945872) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040648847) (lf 8855337970971087274030) (lf 16040648847) (lf 16040648847)) (node (lf 16040943791) (lf 8560262136579375169606) (lf 16040943791) (lf 16040943791))) (node (node (lf 6420178585566483398790) (lf 98966986539038) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 1080973871933161544) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 13154607172) (lf 135804116164807) (lf 135804116164807)) (lf 958569)) (node (node (lf 118209782161559) (lf 12215287971) (lf 118209782161559) (lf 118209782161559)) (node (lf 614467) (lf 7896125283639350624284) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 11812306956) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473693))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 783718703803252752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8560226109437932765320) (lf 123156577386580) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461608) (lf 118761215164496) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 42334217805837) (lf 10201235523) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 918821195603345438) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 112162266316876) (lf 62128917192721) (lf 62128917192721)) (lf 141303419363561)) (node (node (lf 114908697043081) (lf 1008893184392585246) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107989974220161190) (lf 7379409283991684235292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973385289) (lf 16509788278) (lf 5973385289) (lf 5973385289)) (lf 17249001711)) (node (node (lf 119307280507017) (lf 117659958689859) (lf 119307280507017) (lf 119307280507017)) (node (lf 125907571875973) (lf 1080956280149770270) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 82472901722126) (lf 1925349) (lf 1925349)) (lf 3260711))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 819750799357100048) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 1080962878159061036) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144620) (lf 17181769832) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 112710479093893) (lf 783712101566103580) (lf 112710479093893) (lf 112710479093893)) (node (lf 131404458762415) (lf 100067102097452) (lf 131404458762415) (lf 131404458762415)) (node (lf 132505178579089) (lf 123157516910676) (lf 132505178579089) (lf 132505178579089)) (lf 9445818464106941382832)) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 819749700650762268) (lf 1548459) (lf 1548459)) (node (lf 1007711) (lf 1044953871208480856) (lf 1007711) (lf 1007711)) (lf 3227907)) (node (node (lf 10478164980977407000588) (lf 1008918479804039244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127008023060679) (lf 8855220868584682405918) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 135249863294996) (lf 7047258181) (lf 7047258181)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 900803498022076432) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 8265060166213724373022) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 129753513033766) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261111941) (lf 963849490866135056) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772000427) (lf 7527172381168909221904) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 900818893198131246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856897071) (lf 7969885260326791331908) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 96216999387271) (lf 1008913529384468508) (lf 96216999387271) (lf 96216999387271)) (node (lf 132503030800529) (lf 123157383151712) (lf 132503030800529) (lf 132503030800529)) (node (lf 65426915254295) (lf 10402988040) (lf 65426915254295) (lf 65426915254295)) (lf 16577880279)) (node (node (lf 47830836371475) (lf 900815587818102830) (lf 47830836371475) (lf 47830836371475)) (node (lf 516143) (lf 900819991501799452) (lf 516143) (lf 516143)) (node (lf 15101304989) (lf 7969885227341442498568) (lf 15101304989) (lf 15101304989)) (lf 3408145))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 125906229469349) (lf 8264843985735028801552) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 1008901985317683246) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 118760409858116) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 107213927677996) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 98966516727836) (lf 130303739125925) (lf 130303739125925)) (node (lf 130855843971214) (lf 963865983540953134) (lf 130855843971214) (lf 130855843971214)) (node (lf 1958063) (lf 8781623070961850581072) (lf 1958063) (lf 1958063))) (node (node (lf 44531361898505) (lf 107214598815774) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 1080976070956417100) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068102) (lf 13959913552) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1007731)) (node (node (lf 100615985488007) (lf 112163273736268) (lf 100615985488007) (lf 100615985488007)) (node (lf 1663171) (lf 1008892084881096732) (lf 1663171) (lf 1663171)) (node (lf 141302345474257) (lf 118756651761676) (lf 141302345474257) (lf 141302345474257)) (lf 3440927))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 127005338443943) (lf 92368641097744) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 810743601981407276) (lf 1663051) (lf 1663051)) (node (lf 1080992018976014504) (lf 134154378182736) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 95117487743115) (lf 123156242301024) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 1080950782188978206) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 123157382692948) (lf 16174948557) (lf 16174948557)) (lf 132507057856721)) (node (node (lf 936828446616682632) (lf 1080971123556745246) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 8264852999531353325596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441666201) (lf 17181311131) (lf 119311441666201) (lf 119311441666201)) (lf 17181884654)) (node (node (lf 118757524684948) (lf 131953610063907) (lf 118757524684948) (lf 118757524684948)) (node (lf 8412634141899923931268) (lf 7379472335485979164702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 114358739402766) (lf 1925351) (lf 1925351)) (lf 3457325))) (node (node (node (lf 7305658333200028598407) (lf 702640711203520528) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 7895990169053459496976) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 1008906383632629804) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 134156391448686) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7526974222789667537028) (lf 98966516031516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 963864888458526764) (lf 131403384938639) (lf 131403384938639)) (node (lf 8855446076609772716176) (lf 1080987068085960800) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16577896691)) (node (node (lf 46731190509587) (lf 107214598930476) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564827) (lf 8264916049926136627228) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 107761266884616) (lf 1810643) (lf 1810643)) (lf 3350935)) (node (node (lf 121506572181645) (lf 117653516222499) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466154191170060422) (lf 98966650388510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 108861718052886) (lf 7852564549) (lf 7852564549)) (lf 3293509))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 1008923970718318659) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 40136939708425) (lf 918834390145531934) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 11812503588) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205138888510980100) (lf 878297594512916496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792726454291169416) (lf 918833289694380048) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 112713566560397) (lf 918828887621337132) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 17181884534) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 900827138327379996) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 900815593186852910) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1089988771729391762) (lf 963882476215369804) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1108019665060905138)) (node (node (lf 99516339626131) (lf 963864884029186092) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548349) (lf 783712102706954268) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 130851011411976) (lf 1663131) (lf 1663131)) (lf 3178761))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 1080947483117223952) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 8265105202209998159902) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 13288996934) (lf 7986798631) (lf 7986798631))) (node (node (lf 6198790635083801870468) (lf 1008913528579162128) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 7896125277042280857616) (lf 1417261) (lf 1417261)) (node (lf 14027415695) (lf 1080962878293278766) (lf 14027415695) (lf 14027415695)) (node (lf 16175194343) (lf 1153035866970128452) (lf 16175194343) (lf 16175194343))) (node (node (lf 96217938911371) (lf 107213659291678) (lf 96217938911371) (lf 96217938911371)) (node (lf 1080961228892078224) (lf 117659959230550) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038939215151126) (lf 936833944040112140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1112522164304265398)) (node (node (lf 100615582834835) (lf 963865983540813870) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564855) (lf 1080963976596946972) (lf 1564855) (lf 1564855)) (node (lf 6510338079) (lf 1153035862943596552) (lf 6510338079) (lf 6510338079)) (lf 3211543))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 819742003263946768) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595131529) (lf 131953610522736) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 17181474884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 24740957888523) (lf 12080930968) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304007577741) (lf 1008892088639291420) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388905489) (lf 109963378065480) (lf 44535388905489) (lf 44535388905489)) (lf 62129722695761)) (node (node (lf 1225023080250834952) (lf 918841536971112478) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9002857884217955877012) (lf 1080981568514555990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 15838961772) (lf 1777753) (lf 1777753)) (lf 17248919741)) (node (node (lf 7895918115861830975622) (lf 123157383241824) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 46734412128261) (lf 774711505488019486) (lf 46734412128261) (lf 46734412128261)) (node (lf 140752589619408) (lf 135249326424076) (lf 140752589619408) (lf 140752589619408)) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3309943) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 819749699845455888) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980235) (lf 8855220876281263800364) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 130856380121176) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720901) (lf 734173611149213724) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594819598) (lf 109962438312008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16175079633) (lf 918844287360794696) (lf 16175079633) (lf 16175079633)) (lf 141303419314353)) (node (node (lf 1204243) (lf 109962438402120) (lf 1204243) (lf 1204243)) (node (lf 1007677) (lf 100066833694748) (lf 1007677) (lf 1007677)) (node (lf 123159866572952) (lf 936856482887630916) (lf 123159866572952) (lf 123159866572952)) (lf 2105585)) (node (node (lf 253979) (lf 1080973874818842696) (lf 253979) (lf 253979)) (node (lf 12027664485213765386246) (lf 8855211861385427648542) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925315) (lf 135249460641806) (lf 1925315) (lf 1925315)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399830) (lf 702645114417414160) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57730333745223) (lf 1080963976731164702) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 127554355527716) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432583) (lf 100066498052112) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044931881915957384) (lf 1080962876280012816) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323533) (lf 963864884029325356) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 972885283463430212) (lf 15906676941) (lf 15906676941))) (node (node (lf 25840603766799) (lf 89620667334684) (lf 25840603766799) (lf 25840603766799)) (node (lf 132503030849709) (lf 1008901984243941422) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327135043605) (lf 8855401037858544992332) (lf 64327135043605) (lf 64327135043605)) (lf 16443662517)) (node (node (lf 99516339626117) (lf 1008913530458210348) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 100067639001116) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 972874285662797832) (lf 6510321741) (lf 6510321741)) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 1315106069726666786) (lf 6420169578360718196752) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 128106595147973) (lf 98967590600748) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 15839133804) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454317793767399558) (lf 85772108062748) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068316684945203691532) (lf 1080943082922999824) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040681671) (lf 963870387493060654) (lf 16040681671) (lf 16040681671)) (node (lf 16175194287) (lf 1153049061109858372) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671480967) (lf 783713201077731358) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 109961364013128) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 11006861348) (lf 135804250415303) (lf 135804250415303)) (lf 974953)) (node (node (lf 118208171548823) (lf 1080959579020197934) (lf 118208171548823) (lf 118208171548823)) (node (lf 21475344444) (lf 8265042150715703230492) (lf 21475344444) (lf 21475344444)) (node (lf 12986944728738600517712) (lf 78074720927756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375389))) (node (node (node (lf 13221798021) (lf 3359083) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 7895918111459421437968) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 112161461010508) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 130855172161606) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42334217707533) (lf 109964250251336) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 783713206781984798) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192777) (lf 109963243061320) (lf 62128917192777) (lf 62128917192777)) (lf 1657386792527921232)) (node (node (lf 97316511015049) (lf 963857187447791646) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802505322663) (lf 6420178592157042720796) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288983) (lf 15972917358) (lf 6510288983) (lf 6510288983)) (lf 140753864720572)) (node (node (lf 7896026205551422750854) (lf 109964250497096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926681115941660810297348) (lf 918826693564137502) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843811) (lf 7969876222341210996748) (lf 843811) (lf 843811)) (lf 3162407))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 8264916043329066860560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162635) (lf 98967589912620) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 130857453863016) (lf 1941613) (lf 1941613))) (node (node (lf 112710479126669) (lf 774708756574732316) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524477583) (lf 123156577845344) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724066449) (lf 963882482657837132) (lf 114912724066449) (lf 114912724066449)) (lf 9445818464107210014896)) (node (node (lf 12013707411) (lf 123156577935456) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558540946620442) (lf 1080956280015552540) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 1044942876092203076) (lf 761883) (lf 761883)) (lf 3187075)) (node (node (lf 1269899) (lf 963882476215304259) (lf 1269899) (lf 1269899)) (node (lf 14430052551) (lf 783713202218582046) (lf 14430052551) (lf 14430052551)) (node (lf 8929278100447367282850) (lf 11812372500) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 104464276209814) (lf 783709907710230544) (lf 104464276209814) (lf 104464276209814)) (node (lf 57729796874309) (lf 8855337962174994251806) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 11812519974) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187370119) (lf 918841536031588368) (lf 110511187370119) (lf 110511187370119)) (node (lf 7181033515) (lf 963870385479794704) (lf 7181033515) (lf 7181033515)) (node (lf 8707854109071898132676) (lf 8855401020266358947884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 1108004267401068632) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87420906365067) (lf 963856087936163868) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390276241) (lf 112162266873932) (lf 97318390276241) (lf 97318390276241)) (node (lf 1761367) (lf 1080987063388209236) (lf 1761367) (lf 1761367)) (lf 7986896983)) (node (node (lf 810733704834072708) (lf 98967724777518) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548461) (lf 963869286773473308) (lf 1548461) (lf 1548461)) (node (lf 6241755165) (lf 8560172030501967134728) (lf 6241755165) (lf 6241755165)) (lf 3162383))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 7526974222785304559632) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614601) (lf 100067236446254) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 2097328) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 11275624600) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292621) (lf 711654513232298012) (lf 97318390292621) (lf 97318390292621)) (node (lf 130855844004038) (lf 918829987132964910) (lf 130855844004038) (lf 130855844004038)) (node (lf 1958119) (lf 1153040265150922822) (lf 1958119) (lf 1958119))) (node (node (lf 1187857) (lf 98966650249246) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 112160387268684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 13154345028) (lf 118211661586583) (lf 118211661586583)) (lf 958553)) (node (node (lf 100615985488019) (lf 12215287875) (lf 100615985488019) (lf 100615985488019)) (node (lf 680003) (lf 8265060165114212745244) (lf 680003) (lf 680003)) (node (lf 1585320401323098192) (lf 107761535320076) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490077))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (node (lf 1324114368157466630) (lf 98967321968656) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8560262138234951729288) (lf 131952670539860) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 127557308317776) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81000833945388945089052676) (lf 13087473748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 86871619829790) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716465226405969936) (lf 963882482523619404) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 132507192074449)) (node (node (lf 114910844559501) (lf 1008913529518686238) (lf 114910844559501) (lf 114910844559501)) (node (lf 1107989974220161174) (lf 7526983236581629083676) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288969) (lf 2097179) (lf 6510288969) (lf 6510288969)) (lf 17249001663)) (node (node (lf 119307280490633) (lf 123157517459552) (lf 119307280490633) (lf 119307280490633)) (node (lf 125907840311429) (lf 6420241643651337650206) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990885) (lf 91268994875406) (lf 1990885) (lf 1990885)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 12080930883) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 7379481334988652527632) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 900819992575541292) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 130857722298476) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835717) (lf 878297595318222876) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403519221903) (lf 900814493675225132) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085524113) (lf 131953610063956) (lf 123709085524113) (lf 123709085524113)) (lf 9445818463007429755056)) (node (node (lf 14161436819) (lf 98967590559788) (lf 14161436819) (lf 14161436819)) (node (lf 1548443) (lf 7527046286976412385308) (lf 1548443) (lf 1548443)) (node (lf 778267) (lf 76974940848136) (lf 778267) (lf 778267)) (lf 3260675)) (node (node (lf 10478164998020038606868) (lf 1080976071694614604) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 118210990497927) (lf 100067639017502) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 17181081620) (lf 7047258149) (lf 7047258149)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3244369) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 918817896531591184) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 8855355976573503766558) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 130853024677926) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001391241) (lf 963849490866397200) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745452171) (lf 900799095949033488) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 918833291707645998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648379043718709350) (lf 8560181070686570725444) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 9731956871) (lf 1080953531236483100) (lf 9731956871) (lf 9731956871)) (node (lf 797232803100295312) (lf 131953476173936) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 65426781003847) (lf 10403020812) (lf 65426781003847) (lf 65426781003847)) (lf 16577880247)) (node (node (lf 1252017190627065862) (lf 900827139535339566) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 516127) (lf 918834390011314204) (lf 516127) (lf 516127)) (node (lf 1810637) (lf 8560181037701221892104) (lf 1810637) (lf 1810637)) (lf 3457297))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 8855139796094808195088) (lf 99517413499013) (lf 99517413499013)) (node (lf 119311039013061) (lf 1080959579355742254) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266164902) (lf 127556503011396) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 95667712540707) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511141) (lf 100066028355612) (lf 103915728511141) (lf 103915728511141)) (node (lf 130855441318030) (lf 1008901980485746734) (lf 130855441318030) (lf 130855441318030)) (node (lf 1974385) (lf 1153040265822011472) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 900806791725080606) (lf 44531361882121) (lf 44531361882121)) (node (lf 846776247694688404) (lf 117657945423956) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 972895731106496662) (lf 14496235547) (lf 972895731106496662) (lf 972895731106496662)) (lf 1007723)) (node (node (lf 118208171532423) (lf 12080283715) (lf 118208171532423) (lf 118208171532423)) (node (lf 1728707) (lf 1080949679992766492) (lf 1728707) (lf 1728707)) (node (lf 141302345441489) (lf 127552744914956) (lf 141302345441489) (lf 141302345441489)) (lf 3473695))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 100616656707719) (lf 963862688898400272) (lf 100616656707719) (lf 100616656707719)) (node (lf 7181279307) (lf 819750801236148268) (lf 7181279307) (lf 7181279307)) (node (lf 1925227) (lf 135253889826896) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787531) (lf 123155503644739) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142112669538808283150) (lf 94569275523116) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027432081) (lf 131953475846228) (lf 14027432081) (lf 14027432081)) (lf 132507057856689)) (node (node (lf 7674638247921714299016) (lf 94569275613228) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 516157) (lf 8855148809891132719132) (lf 516157) (lf 516157)) (node (lf 123709622395033) (lf 891820483057057819) (lf 123709622395033) (lf 123709622395033)) (lf 140753999085758)) (node (node (lf 972861642219094152) (lf 131953610481776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026930679425286276) (lf 7527046288075924013086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990887) (lf 118756785979406) (lf 1990887) (lf 1990887)) (lf 3522861))) (node (node (node (lf 1122313) (lf 878287698908119056) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 8264925050528321617936) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344237589254090412032012) (lf 1080963977670688812) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726093) (lf 135255903092846) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046280383705464964) (lf 107214464581660) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 1008900884732313644) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 918844280784126024) (lf 1728595) (lf 1728595)) (lf 16443662547)) (node (node (lf 46731190509573) (lf 900814488306475052) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466539) (lf 8855211860285916020764) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 108860778528776) (lf 1810635) (lf 1810635)) (lf 3449251)) (node (node (lf 846763051944411276) (lf 117653516222531) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1646665) (lf 963869286907691038) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 114359276273686) (lf 7852564517) (lf 7852564517)) (lf 3342661))))) (node (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 1008923977362178134) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 100066162016286) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 107763145932836) (lf 15638241445) (lf 15638241445))) (node (node (lf 1188989884648439812) (lf 98965710462992) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1044931881915957412) (lf 98965710864400) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 121510062301381) (lf 7896125292435443646508) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177933) (lf 972874287541846052) (lf 16175177933) (lf 16175177933))) (node (node (lf 17043571204107) (lf 918823944650850332) (lf 17043571204107) (lf 17043571204107)) (node (lf 8781505959233624260750) (lf 918829991696367662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 1008918473160163404) (lf 48933972369429) (lf 48933972369429)) (lf 2007157)) (node (node (lf 86321931657349) (lf 1008900880973791267) (lf 86321931657349) (lf 86321931657349)) (node (lf 499757) (lf 7895990175650529263644) (lf 499757) (lf 499757)) (node (lf 120960373571738) (lf 135249057988616) (lf 120960373571738) (lf 120960373571738)) (lf 3211529))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 5829873768000938803216) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 8855401012569777553438) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6912794663) (lf 13960085584) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379382255801213173892) (lf 1080943082922860560) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 8265060158517142978576) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730823) (lf 900819992709759022) (lf 16040730823) (lf 16040730823)) (node (lf 16175194343) (lf 8560262135479863541828) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671480971) (lf 774708756708950046) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 123157517369440) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 10403037198) (lf 119311441748167) (lf 119311441748167)) (lf 7986913385)) (node (node (lf 118207768879251) (lf 963877534318641198) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226783) (lf 7527172387765978988572) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 8560262102494514708488) (lf 6376054815) (lf 6376054815)) (lf 3277079))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 7379409277394614468624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668971721) (lf 109962437754952) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404841) (lf 114362497499206) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42333143932939) (lf 12080840771) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304812884133) (lf 1080949682677350428) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192781) (lf 123157517598816) (lf 62128917192781) (lf 62128917192781)) (lf 1657386792662171752)) (node (node (lf 79724190736521) (lf 86867056287774) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675319459988) (lf 1080987066072694880) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287348821) (lf 15838699628) (lf 53332287348821) (lf 53332287348821)) (lf 16443613373)) (node (node (lf 7896026205551489900690) (lf 123157382692931) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 97926681115943860034904130) (lf 783718704742776862) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 17181016076) (lf 843877) (lf 843877)) (lf 3260709))) (node (node (node (lf 9597689991) (lf 3342711) (lf 9597689991) (lf 9597689991)) (node (lf 127005875298439) (lf 7379472327789397770256) (lf 127005875298439) (lf 127005875298439)) (node (lf 1925323) (lf 100067639132204) (lf 1925323) (lf 1925323)) (node (lf 15906726059) (lf 134154915053656) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743109) (lf 711654507528044572) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524510375) (lf 112161461567564) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101206673) (lf 109963377279048) (lf 15101206673) (lf 15101206673)) (lf 132506789224625)) (node (node (lf 1543675923) (lf 112161461657676) (lf 1543675923) (lf 1543675923)) (node (lf 516139) (lf 92369446404124) (lf 516139) (lf 516139)) (node (lf 778333) (lf 972885277557686299) (lf 778333) (lf 778333)) (lf 2105569)) (node (node (lf 1286299) (lf 112155823800355) (lf 1286299) (lf 1286299)) (node (lf 12027736542807803314182) (lf 810743601041883166) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925283) (lf 17181032462) (lf 1925283) (lf 1925283)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777399822) (lf 711652313672171536) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933166964745) (lf 7527172388865490616350) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 130852890460196) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454791) (lf 900799095143686160) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044931881915941000) (lf 900819990696493072) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130306960629957) (lf 1008900880974118956) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676909) (lf 972891880533196880) (lf 15906676909) (lf 15906676909))) (node (node (lf 25840603750411) (lf 85767544659996) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524493969) (lf 1080959578282000430) (lf 97318524493969) (lf 97318524493969)) (node (lf 102762974726248130400632900) (lf 8855446073854818779212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443547829)) (node (node (lf 702645114753925252) (lf 1080958479508570156) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685058205) (lf 900818891990171676) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 7305793433487435923464) (lf 6510321693) (lf 6510321693)) (lf 3195149))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 810733704497561616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514274869385) (lf 94569274966060) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 15973351534) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454317793767399556) (lf 107212853936156) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11068532865973856059428) (lf 8265105194513416765456) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13624729743) (lf 1008906383766847534) (lf 13624729743) (lf 13624729743)) (node (lf 1958123) (lf 7969930297422576746566) (lf 1958123) (lf 1958123))) (node (node (lf 11745222791) (lf 878297595452440606) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 963880281621315656) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 11141341222) (lf 119311441649815) (lf 119311441649815)) (lf 974937)) (node (node (lf 100615582834823) (lf 1080959575597277230) (lf 100615582834823) (lf 100615582834823)) (node (lf 565315) (lf 8855337961075482624028) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 90169349013516) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391773))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324083581831888902) (lf 8264852992934283558928) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8560262142083443769540) (lf 1008918477992099916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 135253218738246) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 24740957888517) (lf 112160387203139) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707655931444491223180) (lf 98966650945566) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750363153) (lf 1008916279774150728) (lf 53331750363153) (lf 53331750363153)) (lf 132507192107241)) (node (node (lf 114910844559503) (lf 963877533244899358) (lf 114910844559503) (lf 114910844559503)) (node (lf 135801968320663) (lf 810734804814512156) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 16375832692) (lf 53332287332425) (lf 53332287332425)) (lf 140753327849660)) (node (node (lf 84122774184073) (lf 112162401181772) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840344261) (lf 963862689837924382) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 7969930265536739541004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 8855211853688846254096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 963869287847215148) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 134155988795496) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112711552868493) (lf 878296495806578716) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 783720903363379244) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353741) (lf 1008918478931624012) (lf 132506252353741) (lf 132506252353741)) (lf 8892402629997261095088)) (node (node (lf 14161191059) (lf 123158389915744) (lf 14161191059) (lf 14161191059)) (node (lf 1564861) (lf 6420241642551826022428) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 972886381565771846) (lf 778323) (lf 778323)) (lf 3195139)) (node (node (lf 1286173) (lf 1008918477656555596) (lf 1286173) (lf 1286173)) (node (lf 15503794375) (lf 7895990176750040891422) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 107762072190996) (lf 1876069) (lf 1876069)) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3539277) (lf 1597575) (lf 1597575)) (node (lf 104464276209806) (lf 98966248226832) (lf 104464276209806) (lf 104464276209806)) (node (lf 44535120437257) (lf 918821191039942686) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 108862791794726) (lf 1892455) (lf 1892455))) (node (node (lf 92919001325701) (lf 89619862028304) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745468587) (lf 1008906381753581584) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 8855446056262632734764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 1108013063494090856) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 1008895937198424092) (lf 96216999387275) (lf 96216999387275)) (node (lf 132503030833321) (lf 12080840788) (lf 132503030833321) (lf 132503030833321)) (node (lf 65426915254343) (lf 8855446079352376918102) (lf 65426915254343) (lf 65426915254343)) (lf 7986798679)) (node (node (lf 810733705035423876) (lf 100067236405294) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1548445) (lf 1008905283047260188) (lf 1548445) (lf 1548445)) (node (lf 15101305037) (lf 1153029265873731592) (lf 15101305037) (lf 15101305037)) (lf 3244303))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 125905692598437) (lf 702640712344371216) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668906183) (lf 918829992770109486) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 108864805060676) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 11275534403) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577771) (lf 774704908015599644) (lf 130304007577771) (lf 130304007577771)) (node (lf 114362766901390) (lf 7896125293534955274286) (lf 114362766901390) (lf 114362766901390)) (node (lf 16040911023) (lf 8560262142076933308496) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 100066498166814) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 963882480644571212) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 13288824902) (lf 135804116164759) (lf 135804116164759)) (lf 860249)) (node (node (lf 118208171532435) (lf 109963242962979) (lf 118208171532435) (lf 118208171532435)) (node (lf 1614019) (lf 8855355975473992138780) (lf 1614019) (lf 1614019)) (node (lf 123709890961617) (lf 108861046964236) (lf 123709890961617) (lf 123709890961617)) (lf 3359007))) (node (node (node (lf 2617319431) (lf 3162479) (lf 2617319431) (lf 2617319431)) (node (lf 100617059377319) (lf 100066833596432) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443769480) (lf 1008923975550238806) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1049465172316979368) (lf 129756331606096) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81000834017446539126980612) (lf 117657945423939) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 963857191877132318) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1008918478797406284) (lf 14027432137) (lf 14027432137)) (lf 132507192074417)) (node (node (lf 114910844559497) (lf 1080953531370700830) (lf 114910844559497) (lf 114910844559497)) (node (lf 1107986125593821334) (lf 711654508668895260) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509769) (lf 2097307) (lf 123709622509769) (lf 123709622509769)) (lf 17248936127)) (node (node (lf 84122707067016) (lf 123157516910659) (lf 84122707067016) (lf 84122707067016)) (node (lf 1026932878649893058) (lf 810742501530239006) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876163) (lf 11812323342) (lf 1876163) (lf 1876163)) (lf 3326247))) (node (node (node (lf 13355901063) (lf 107212585435152) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824393) (lf 7527055287578597376016) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 100067101540396) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 135255768875116) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552966797) (lf 98966515769372) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218744414351) (lf 918828892184739884) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178546321) (lf 1008923976489762902) (lf 132505178546321) (lf 132505178546321)) (lf 7986913395)) (node (node (lf 7748434236364146507923) (lf 107214464712748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 774704903452196892) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 78074452492296) (lf 680011) (lf 680011)) (lf 3293443)) (node (node (lf 10478164998020038606860) (lf 1080976068271767619) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503909063) (lf 900818892124389406) (lf 15503909063) (lf 15503909063)) (node (lf 7315693637) (lf 90170020102166) (lf 7315693637) (lf 7315693637)) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 83572548075536) (lf 319523) (lf 319523)) (node (lf 57730333810761) (lf 963857187447930910) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 135251071254566) (lf 7449927751) (lf 7449927751))) (node (node (lf 110511187435657) (lf 963877532305375248) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772016811) (lf 8265042144118633463824) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898083468) (lf 98967724130350) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1648378493627318318) (lf 1153030369411907652) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 96217938927759) (lf 1080949679992627228) (lf 96217938927759) (lf 96217938927759)) (node (lf 1080961229026328744) (lf 109963377836104) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 65426780905495) (lf 9396248588) (lf 65426780905495) (lf 65426780905495)) (lf 16577781975)) (node (node (lf 10256777031044682629126) (lf 918829992434565166) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228243487) (lf 100066027798556) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 1153030365385375752) (lf 14832738461) (lf 14832738461)) (lf 3522833))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 6346391609265000529936) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035269) (lf 123157383282784) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584161895) (lf 129755526299716) (lf 7584161895) (lf 7584161895))) (node (node (lf 13624270987) (lf 95668451606574) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 918820096091717660) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1080959575597416494) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 1153049061915164752) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224988445433233416) (lf 900827138461597726) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1098981675319574692) (lf 123155503644756) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108004270019068054) (lf 14496784472) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17248985325)) (node (node (lf 118209782210711) (lf 117659824472099) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 8265105201110486532124) (lf 1613893) (lf 1613893)) (node (lf 123709823844560) (lf 129751768203276) (lf 123709823844560) (lf 123709823844560)) (lf 3522847))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 127005875314855) (lf 1008898685172187152) (lf 127005875314855) (lf 127005875314855)) (node (lf 5167996939) (lf 7527055302971760164908) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 17181573200) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 123158389784672) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594852390) (lf 95668787150894) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101206729) (lf 1008923976355545174) (lf 15101206729) (lf 15101206729)) (lf 141303419347153)) (node (node (lf 936845489248256140) (lf 95668787241006) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 499763) (lf 774711505353801756) (lf 499763) (lf 499763)) (node (lf 123159866687688) (lf 891820488761327684) (lf 123159866687688) (lf 123159866687688)) (lf 17181884606)) (node (node (lf 118757524684936) (lf 918844288233209928) (lf 118757524684936) (lf 118757524684936)) (node (lf 1026932878448541828) (lf 774706002963824670) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 127552879132686) (lf 1892547) (lf 1892547)) (lf 3359023))) (node (node (node (lf 40133315338247) (lf 734173610343907344) (lf 40133315338247) (lf 40133315338247)) (node (lf 128104984289445) (lf 8855220860888101011472) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947084) (lf 900814489111822380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726061) (lf 17181818990) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980976582794) (lf 100066498150428) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715651750) (lf 1080958478770372652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 8855355999663247949896) (lf 5839167571) (lf 5839167571)) (lf 16443662515)) (node (node (lf 1243039678052057092) (lf 918828892922937388) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1466523) (lf 810743600907665436) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 114358336749576) (lf 1810587) (lf 1810587)) (lf 3482023)) (node (node (lf 990878240020267148) (lf 117660831105108) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453701) (lf 1008905283181477918) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 118757322850326) (lf 6778560549) (lf 6778560549)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p29338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12461db804709213f4e02c8fd3010d3fb623084b8842b08547c64faf8c5a0ee421b8fae9e8f0bb47a34fc98bbe178401148079f92201a248c49307b5121624884850b0d3f7e3028fde9fd714cc2c34fe98c3e0f9a7f3c2790dba194a1a6c349069a0e0a7f2c42d0ca9219e3f3886684db088c1364fe38c0a195a7f0cfd30105022e10f80570c4a0952044c6630d290006044800101153f7e21686509faf0edc7eb4fdd8c4e1ffa7b7c29f07051fde7b787f683f307e40ca4fdb805a3f027ebc04b1fad3f6610f862704a93f5e22083dc9fab201c7e482529fa71e347e8c7e710123dea7e7c2ef1e8d3f361d58e9685870b0c15a83829f973c544004fc990661f527e3c2c5092603f27e2c52b0b0d3f0e7ae88449f830ebc2fd850907993d8e1dc842f1ec53efe37d860f0bd93ee628583cc900b0ebc03184030a3e3ee440281a09f7b15941f685629f77183c7b24ee9876e3ba20cfc3b107d2067c402c34710093ee6311851f07d13ede043878b90661e2a7dac1d300d202aa1acc63700da0fea1abc35706ee0d627d9c6030cad3d3e10e8f4e9f631f443cbc8630f2d3ebe29783fa9f5b002c00381c290b7001c0e247d39ee6021a3d3c21f02ce09540d087d3068f216c3d34343868e0dc41a14fab87da14ea789c0791e25139627285c29f531aa43ad4f1b87523c6a0e5c3a50ebd071e0e58013038d3e9e1ce85a51e653e9623084b69f4700640708eec9f43170422485c29f3f1dac2e147db90be1f6a05fc4bb096a02fc09947dd8fe61f727cec29305c53e6e05b80f89f33049c011426f87460e9c1374f9787420d427cac16b03893e4e75d8eb70d7e3ae27c8c55115813e3e0668bb490971f9c425422f843a00c4155822e9f1b02dc0994f8b816e03f27c4c6fb0e213e1e1118f858c7209ba7c1c57d09693e061db860f07bd3dfe16682d5053203ea10bc3a7042d080e0f382029bb302dc07d4dd59baa37627b6c2250532008a3ffc0591ed91db63c2876d0ffe0f9a7bec0150bd93dee31383e787620f9a1ebc3b707ad3b0e39987371d853de61db8f7890c3216c4304f7980820f7a7bbc32907053dd611186350bd93dce3e687849ee3019c7a647c38f863dbe43787869edb0ec41f38f6b810a3da63ff886d0f09208e43588229ecf1aec09984b69ecb0edc2218f6380820f727b0c5ed0e02161a434c6290ca51df63be886887970ebc1e543e387620f8a7afc7c11ebb21b43ff4f5b843a08ba7accd511a7e1cac6a14f57875e17cc20a83ca9eab1e443e24f5388c2125a7a8c6fd0b0d3d3e2fa803504613d3614b80bd02653d2e0b5818e843306b410c410387561d8207fc0ff0012040a7a4c4c902813bae1d18eea9e673ccc2d74f438e461d7a79fc5b11e670eb478fc83d107e1fba74bc1e904293a5629288290f75065e2ce874e83231d343a786fb0c1217b2057c1910016065a056c0af000e02b270bc04b07b11dc63c3876f800a1dc43b74dd99d221cbc74b4dd58e6e1cb474a4dd387521d8a03fc60507ad014602a805700b2014c028807f1bb237ec7128e1705da3d1c7258dd50c72374a6eacf471c96088c137834f1ba71cb4727407f827a0154029807f1bfa12a46e9407f827a015c029805100fe389c6ed8e1905da3d1c78c8e55069e1cb472e407f827a01fc02b805900a6014478f8dd50c763ccc79f84a91e8e3d0c6ef4f3f8c763ccc1768f3f1e871cdc6ee4f3387723cca79fc2230c760bb46ef843304f23d0c79f826c9e8f088c317827904d53d1619883829e870ee4219862d07f53d0619483529e7f06cc5724dd58952375279dc3b71e753cf61db8221009a008a79dc3df09ae0f7242bc86d10ad3ce625085350b0d3cde309804d07b53cd643787c29e6714bc21883fa8f9705b41c1477b8ef61f2a060c1ed01813cc617582e707053c8e2cb846109b2125a3c1c7bf0b621e0c42047b79e461eda797c8350b613cb613786350c721d8a795c63904d93ca6111826e9e4f05ac0e14f25852e0c241814f2390e620d2790c29706053c7e7138dd70952389278ec4d71c4d085e0f48131042d3c6e35d87609e33088c31d826e9e2f1a4c786479190c61e423d0c85b0f41214e43188529e2b21bc3fb4f138c7609b2788c835104f21cc4134f0f8f5e20da3ecc8710fb120a63be88289e13079c78447fb8ff620cc3e44f0d8b3a1272769c59f1da53c262d08f089e171fdc43788469e130e5c1014e6f852e0bfa733c62b0ca1196e39987351cc1196632c85d10cb5217673387371cdd1dfe3bf885c9e0f0df41834f05844a089c1c14f03852e0b42780c3950d261d4277fc77f0f3a050277ec7eb0f5f21c43d74efb84660e341654ef987760ef42c34ef78a9213fc2894ef589fe1492779c3291de30a5c1c683829ddf0e3c0c482009ddb080c0ff838f03253bae0f481ab04293ba630783dc9dcf1f043e6c86d0f993b9606181409dc704346eb47f18f061fc23f0c85f0fc11f7e43987de9dc305ac0114edf83d2085a76ec23905153b6e0f2839d075a083c76cc7e91daf21cc3db4ed5871a0b32769c1e701ee0e4c10147b587361e061c481e3075a03243f781f70f021ed2768c1e3019207dc767c1410f5e21c43cd420183ce0802766c1e30b1e0e240fa4ecb83ca16941ce820c9d93028c0f045b588c612522d9c5b50ace16ca763c66b0702161a762c4670969) (ReplayFast.packedGroup 6 0x20f2865c04d211943260258ee8907b011c41e50c7885a0f72846c275211912be2578586a18b180c32850c38bfe0f2a860c5fd0461410e2ff9042a17b187c85e50bf8dce10fc32a50bd804e04f43ff50bb8dce196285cc4630cd542de1948354a16b0ff432c507fa0fe05fa859c62104a542c630284410cad31061ab8c40a15f18b421b8656822702cc16d8112a15b01d484650ab8c7609aa854c027026e3dae0298f6b1fd1429e03580aa9e170f2c7858642a14b00dc1184fb5889a00fc1408fb4a147018412a482b904620aa850c6110491427e19483a106a94276303843b0c5a195a84dc1a702ed4266140803f00d6423284bc607048d42563028f62a12700e42ff850b21231ff43bd82308a17142c1e65061a0c2190a82ac62920a9423e2ff8f5b0ff60f32846c62f0c0e422e136826b04923bcc12350898dce1952843c04107b142163bc880907d5420e035827701494206036843b015141fe3d087c6a0fb010422280a8a0f706241c7859f040141b624584faa0d300e4118449f8c3a094a24cc4990afa127a820c03720d11bbe34586ee85f70bec31a8f28822b05ac08a8f949da30bec76841b5804606d4099500ba082402a0cec16703393ffe333906c903300cc23b8818903716bc3ba88369033135440d88191e2a3d747ff507986520cf283bc63904d541d614f85eca0e70c0c1be829d004605dc838c581097141be2c284b6a0db02e4151506b8aa22aaa7abc4751ead41a628583c8a0cf0e941c150658b321d22810c061204140de01d9036a0c715345104fc387ce1b0c7e15061908a417e7ae8f7aa01700cc805505d8bf60f323b9c7730225416e020860507b541661958176a0af1ab432c50558da619423cbc27b00d602a23b9c7970ee53f2e019861b20163f2c1f4505384ee01ac77650518c16219a811c04100da408a827c6e50cb14136036886aa09718a425d504987460842823c8310975411623280c0a08711dc1e54fff9ffe0f2a820cf0b207d2cbe2a68b2ea07f17cc32150398c660fea811c3fb0ba20f72805c4771ead3fc63eb8f7a9fcf160425b4fd581b2008a7dfc5970b853ee60898fb104a51f5e40487d704a53cb681a85be9ddb0bbc768c63504d521ce1d58ede90e307140e483a31dbd21be31d83fa90d718b41fd4863821e1dba42fcef92045067e031819e90bb079c776484d87163b42421c61f1fa9201e0328806907f088c796465b8cb6217241ec3b7207d20ce0389038906318a4805482f80c23fc2416c6011fcd08b61db8fbe83eb078c0fa420983ca0822107c1e5041d087610e822c845708741154231843a08c20fbc1e303ed07c60f181f083e7078c0f943c7875e0f1a1e4c3af079108360f2820c84170794105424f843e093a1f4c3b107d1094e10f825284a3087c12843eb87620faa3f9c4191f711efe3f987be8f3f1fcc3cf47e7907e20f23bcc7e70ef11e363f3878c8eef20cc3bb47a990661ea23c9c8330f25205642f8814901b217c406479d90be1e72405c86b10151dd6438877486db21c41b6481190e22042330c8730cc11f9643987e4903b218c40e478f90de1e3a330c84d0cc1173e42185ce8af320c42bc482b905e15e23f2c82b0af11dd6416857886db1f941b640058eea00123b9c77300091dde3bb80048ef31de40024fe980be3fa27ecc0651fb10d661dc835884df088c137422f8bf208ba7bdc0651ef508660f482189c2f0edc70b407f876e01fa0bbc1eb02ed0a8e11282a284d7088c13541fd83ce07f20ffc1e703fd08160f3820484970884125424984420922123c221048d09a6111826887b30edc1ec43df876e0f7a1fdc3b907f50cd611383348a0b0ef4282424584420912109c1e9042508460f4821087b70edc1ed4f2b80ea3caa806c63720193d1e0388f469e870e947a14f1980f23c6279bc3b71e6d3c062ce8f00a07f122c1ed503d86fa0de41a9503b8346008a81cc277029a02a281bc1510149045608a802285ab01ac111827705da09aa167c2cf06e60b5281ac57d097140ce35686eea06305e40ed4fb9806e3ee2817c439077214b41ac502d8afa12da248c60b09213bce1d08ef28faf1f9c3eb486788c2126a3d5c8670f553cae111834f1e553f0e7e18642a05716042a1502988c212d27d1c59f1f45409e2879025906e208643888209f730ebc2f98fb8a0473d442c381730a090f361d783cc84ab087c12a5021843e187412a501f87220e0a7eac21f1fd20b6c7ea476d8c361db280ec13701093e1603a8223069e3e1280dc61b07cd40660148086a02f04a4011484b8f1a212c321501590961e32809c6bb1ba540463fb8086a01f165c4364faf80ee3eba806c3b900ee14e41fd47a780c21e9a805c2830dae1952428c86f10a121b623085868f2b21b43ca485990c62162804c1d5007a02aa7ebc6051fad401e05881128fc721cc3f1836c9fbf18b47ef500581ee063a801c8031fd140067fe8082900f146440346cf8c02198c36786949fff171c1f34ffd8f1a1f9c40483e587620f92403c3b1100d3fee1c8833c900f189c4038fd89ff3018431287a69fef075401e80a69fa301947e88fd89e27088c7894ff5839e02aa7e8cfd10fad0f761db83dc900f201c1f4480382261e5c4014fe38c5e09ec2228fe29fe700dc2858167079a06843fa87a390da1e8a7f8c5c90b8e09527f7c5810a75)) (q (ReplayFast.packedGroup 6 0x16342d8475d87521aac3ae521780d609dc054514d807e09f48a642c9808a0b24125448f8906123c2c350df8c123dd21e6c02d0be6186c04387870f0a3c547ae83cd0a920fa20b6c16d21bd127e02b849ea0d33cd4834521580960f7a909c62f04f61e5c2798654a423347409b8d26a3bb182c8ee520f89ae3e92848c5ff00724242906c28701513fc60328ff0908701944215091a1224172905c0390bfe3d6a904c27523e53df600b8f7ca3a710fc8e94fb7a14a3edc3e44ff18c4e3fc27e0c5ff1f8142962ff90a4a40f3514902c60b008e124c1ef520386f60dfc2c187050e7e1d7a900c5f3079547fe3918542a3e701148f951fd8d2e1d8a8fdc433097147e6024914ca3ef182c1eb4d6d8dba18bc6b651f5839e02928f9c60d0592091a416c62f10594536160914ca3e31fdc80c480582ce201283fc5fd20fd47be30386e704fe19528f6c7c31e9d3b9e7738f5aa3d70e041ba81e703da03ec07f804505990f9e20283e6a3d3010c07c51e782a600ec054500b8b0a07b40f4813305ea12d2691c41520150f6e03680411a4610bc2ec83da9f730b6c3108fb8a3cb17c432151e3871242f62c78fa6a15701e4855484b884617d44254d718fb61fb26b7c40b217935b63008654900f103c4034d698a3243e26afcd5f1ae2100c20c8d6e9abf357c6b6840d1ad135c68f18d70a397472c69951e3880235ca79ec3b90969348e0f581ed076e01040114d2183d607b46908f3d1a450f2678a876f02f60f22691c027005a348a8f0c4bd03da07a427181329eab3d5406b4d218056009c69051b3809246ca8ecc60b23b1477e3c380808113182c04451dd887a4762044c48901110fa602c83e8a3b70cec0ca4f758cc63dd28e9c60b23a5476624483d6a3af08f416551d58c1610f48e9c48907b547461fe83dca39f01640434fc983d607b47e451cd80aa02028e5cd370806350a8e4c3cb0fee02128e3c5a523294716317826aa38714b41aa4d63877212f2692cd2508f211d46914d259a4a11ec6b151c18c361ffa8dfc0d303ed46f612b828ca377089411182fca3733c240219162a36f06dc0de8022a36b15942a051b3867645f28d8c29d060546be34186790bd946b6386870f0bd946ae1d181bf1d2d46a62ee85d10e21469e1d181ab042146960d68e96a347163c75651a18b1e3ab478785aea33f163c7568f0f0b6146762d981410f3f1e7c420519b8c1e43241ee919981e608128cbc5810a7d465610791938f6e16ba8c8c1050979463e81584bca31b136c7f64ead871603240fb4da388c21272368cea31b46101475840898da202226d5c417082a36aa752cea51b2e108c756518b823a0fe425d518984ba0d5a8c3c30f02c1461686684b6a3070e5c3a651418b4245028b1c5a122c546060c48342a2ff0e1c8a1517d8c22092a8bdc5a11ddd45e612e8284a2ef0fe425e43058d760c0618283790601453e1c7914ea2eb095c1ab51738ed245ae355916aa2ab1c8c8aa517184ae40f417f516f8362077a8b6c7f10af145ae1d48760a2d3166c777516781da3c228b2c5990ece170a8b1c397040145861cb8f09091a065a272c59909c9457e07681fea2bb140c0bb515b807a02a22dfc4d90b7d45662bd853e84d301c413451578b3244528aac1b306a9454e23480c0a2a308a406182aca29f06240fe514d8c1a091a873c60921ce1a528a5c16f22931c042824b2d8aa22cb2277c4ef0b2e3e7a8a3c6110c1a1d428a2c5510a25450e14982b0a2830e5c3a7513f88c212523b5c1790a2113963b584e48a4b0664292513388d244ca342c2631f2d19ee342867b0bd944962cc83950ece0e943a7875f0ec219fc892513d874a44ee3548760a2470e5489140db81ce036a89cc2970616048c35d83a9060544de119833ca26b18bc32840db81b6008a899c119018144c618a912f84660a12896c45b0fc944ae30583dca25309741a851278ece1702891c5992245449631881908d5b1ab417f51238ed6443a890c5511751447e78485a1058a1d3a88ec2332232446e39f82cca23308cc19f511781d63c2288ac4e70b85444e2ac85bea22301c4011510f8d121d3a882c3a7220944362a685b2a2173d44388510986fa0b32883c0c3059d440e881847ca20b047c76f5103902a1eca880c0eb040543fe0cc871306a943f612b82fc9e930334086820f1e9243ee3ce87bca1f3015c2078627010e3da41f44f95839e3e5287bd04d087606cc055504d887641327f2c6051fc93f0685287c300011fee01c90c10ff63f020fdc043032a079c0fd85869dc301bc77050f58c4e094a80fc7110652407a879d0d707050bee03882faa1e317d401590e0a1df3cd41184051810e014400046d58daa1952876c02d20223f02875c6070ca543a622083dca0bb143482e4ed180e23b420fcc04303f206547828fd4a1cf178c38850e58052106c28550e3808a091a431c7e9075906763c287a30f9a1e1c10f90a302ce172c1278863033941b621e906ca1c31f0c11850698bfe41a286fc6ff066907e602181f8849309241358ef304d9437602486110676092286dc04707b1436621583d88c27184c02683dea1af19a415150d5805a021a869c5e30ba61c4280ec02700a64072868c52f085621ba425c0270c3204f4361884b0109433e309804d07b943362938586a0ff41fc1184fc38c323f0a41ec605087e) (ReplayFast.packedGroup 6 0x89c1c48c430b3a4cac39f867d0d1a049495183ad0d7611843f58ef9254e1ebc25e81f1202e08e41a1412586560cb41bf837d044e3be42f686b704b649f4092862b012e3b72995c59d06560cb41bf837d044e0e443a892692026118477c8587235a1c7c282412587523be42f681250d6e0c1a0f8c17903ea07c42c980c9191d493e4f98f1b052e0e3409a932b1886493c77d911d245a089c19686930cfe1cfc34785ed25c6007407d532b8612310a4f9c9f326554cb62ce9316a6572e8c94f838926530eb43f593278f5e4c9663d924519e54c8e6319293a48a32f24f9cba313e60e3494f838924464a4a990c0cb1d9d4a4e96892da93e72e8c94f8389075a1fac3d789f3188608cc96d929f07120eb43f587af071a1a4c94982d3018607dc2b38593197a3084979c10d1db54a4e1be833d02f207d42c98cf293e74a7c1c483ad0fd61ebc1c681e907563c146218233264627cc0fb8593252527ce1c483ad0fd61ebc90e89f30466030c979873f26414bce1d592e322320cac9795321871a4c841695323871a0eac0f48f050b3a1a4c77c932107060b4c19580f525e54c861d5837d067a060c0c592f2a6271d9489e9312a63f095c918531d8b261ed2989d31326371d9478d531983160cf298bc389252648749228c88a62b1a1c0cb5313a53e2e8c1c8876507120eb467987eb0b261ebc75692db18f61a2c0cb484f8712487234ec69d109d4c46354921aa61f019c03781d8a61b049476f530b853a0e0a984c3ed09754c1e0d883f50a814c162bd858109394c0e1ce92d0a603089c95952ff8d56040a97ec1ad24854ade35d92b6a5f70e8c91881ab049a0b7497cc10504214bde14d8382a07706a481d52f580ce02a2979cf991dbd4b9e9738b88a55f03dc95752f196b604345c4526b875649aa77fceff0f794bbe1098f99825a3e62976c3770ec54bae76c820ca5d32f449628c56a5cf2d6c9628bbea5cb0e7c1075017825e405a095c1eb06563bc2092c12b02494b8e11e818b068546660c69198a58b04341cf927484d748c40d592c504d54b868bf92df8fb61eca96ec10504254b6e5d1921d19dd4b667c680071f154b5e03a826aa5ab1f7c3d652d3830a063401152d19dfa0eb2967c1ab24854b3676c83aca59734c477852c99db2083a963c39b073a2fc2962c071042520fe41f80711dbd40160219004a5870df41b9838120e94b061be8373067d04960928022a57f17642eb837d06e60a741a0833f0092060c0114d638776358a95ec32d0e09091e19f83410092091a95dc77f0fd926364c4898d0bd94ae624e843d09354ade1d4927d052e04c49218f251e560c1a95ac4670cd54ace1958022a5630e347788f05065a17b2957c59f04094ab63838344a4f31c8493c52ab8b0212d294ec2ff253a0c0a954c38f03ce0ca4952446588c6119415152a79ba6161c31b87010a661c92952c3a90e421c7483acf0520ea0e0a951c39d1815425e0229096a54301147cd529f873632ba94ec07104d94a6e101820100863e2a94ccdb31c4e04e46eb5297827a36ca790c3a91e414a561968382a5272eec90e8d06a52317542e88724a51f49741a2528d90a61f1279ec3831e0a0a6c2f6485787763cf234ec8570d394a2e00c81c8a513167c72f848d04054a1e0338212a50b167c101848d1c4d49b678d926ca5070c8471a5281817a0a8a93fc69724fb0eac3b1527b8d6e17b293cc71d0bd949de14d90b8a4eb169c1075273873a083a938c4d710cd49be1c980f705a149b61918e34a4d7041476f52698d6242e2933c3091c6949961d18382a4c71a5c16f526187e212ea92fc329223149761be82d2a4b70b3c169829706451a9e3ef87e88d471a8c35385eca4b308cc1475257852e0b320cec06103393d261cf8f4890330ffc40c43cd88060f32909c44b24253ee602e8fb8a3cb18748f2525580ae021a8e7c40f239d45162c59144a007017c8014fc388123f0a856c27521593f2e2048fca9f4700247d1519b8c1e466a828c46120a13bd62d18ef487cf01641f35155874a45528bcc09322f1447e1ca911e80a3009c0285119871a446285fc0350455423e30290bea08700c48214fc78072423a285c0370a152cbe0238fc68e7b155459746618e7a1982927c309249d494e1c591bea457165c91550c38072430a6b6c2791ad943d603290f49fcb18b47f24fdb88363f6a82ec03720b93e560348f94a2030e4c88051278b32449a868c07721a13b0e3968ec285931834164416d867205b290ac60f2429460e2d09182a0b7111482d486f80f221ba928c1e7072e1d44346867d0b0e14042f6524f87521adc12d8e6ea49b163426385b0a37f16548df524b840646e407e524984ae3e5a923c46109b212e28cdc3d70b3e466a922c5931d5948762ca921ca4870e9c0988210a48318dc29983faa0a3414424b523f81d6453a91ec8350b5d48ee2d1858f0b5d41260df90489d2b3a54106523986f20dbc18a82cca46f11842ce8f010d263c3424d82cf0c1e013479d523582423b7a77ac5471de943f61d090fca4670eac3af523183560e8c1a8522f8d52040a916c37d06e208cc166511185fe0c0c05b9110a2130e34884833ea457118426c849aa453132c0a0521ba43612e2913c04b225548962cf8202a4471a4c0cb52218f06083a90fc4db10cd487606581f6a4373e3403984b4a433))) (q (q (ReplayFast.packedGroup 6 0x43456c433ba2c616841c792d91f1a019c03980711af20a147128e1506763f443a8840b25094d968bd8b3ea6c70e1c1d653619dae1f7c10482dd033209341a85263849a498a871d35f21c60cf2246c461091a486a7ffc125167e0e3c8c191410042079c8b18f0906723ffc1c183a5164d4d7e19e861106814d760c28f98a6b701dc0e441bb874606ea932c32924c9091e19f860d048d43ee87d813ea6b316743438750a6af4b7c158531d80de070a802c0471f352cfe8029357024a2c3498e8b3ea6af00840928afca6ab049458653539f1a001c7cd41bf865206fa9a8c47521854d3e32086cca5d31c8c85b4de9873e1f7c6f482e2a4bf0ca48aa47718ee2021a8c0c24d05090086010925f267608cc8c0911906522c9a92fd2e924bd4cf688f8e34a5d300842d081e726760e341d28f051df24ba292fd25f164d4ba6194838d1a960e9497b529f8c524ba2933c7652281497e8bd8021804240160928ac48043401499d8309071a0a5c11982cb00420494119911906860cac92f5005871200847808125200a4cea92fc043031d401699e87af0fd60eb492f929e80434cec010873f24ce049456280210d264d3a010c38d267608cc9a39351024a2c9c119838d06520e9419e90050042352c00f800d031d401614d92f705a607ac8024d4b874a0ca438791ad24f2352a9a8c125158a4d3e0928389267a1ebc3f583ad07362c329a6c4fb1cbd4d2e4338f3b09394d2627f8e958b4e3a529a3c29706120b32999c6af26654d167c680071bb14d0e78984bca68306a4109533f87da14f299ec389243a2ce235cc5a11e120b143a8426d8d7209b417e4685835e1a1299dc12515d90cde1be833705994ce691981030c6227ca99bc125164d00860078021031d4cd63b0875f0d5e49e2999c6b523594cc61c6870f0d1e1d2a8fdd1fb0979030606f80c0a65f19ec996d2b50bd94cae35d8306a653100c6cc532789661502992c32906a14a1e0349286a6473a5c0378ede83fb0e340c680f103f94c5e70a8dd705b638ba989cf9904214c362be84bca607118425e52f180d2070a323c6470bd94ba63158762a5cf3d347c682d0a5b70fb425a52d580ce02a40048132a57f112c32c52b18c821b2a955c5050b0d49767318e650d7e3982927c29b25691f4674b87d11dbd44a61c6823d031a0cf26f4c6970ec136360378f4c9ae708fc8844d7180d609b26aacdc91b1a04dc6f44d4b84be0d4a0ddc1bb225120a61d488289a2b19b4366469d874e3bc20dfc1bf06a919ce34e86729a230e943918bd0997b167c4334cb99fce14f262bcc57039120fe1d5883e98af0cac0b5833c98a71c8c3b14bd18d521d8a5ddc389070e2dea42cc38d24ba0cf2414c6b70d624ac23e8c1a31f311a7e230849d24e2433a092d17b024916d614f92b488e74aac29e426b88ce1abc33542618d6a09843b1862b051509466b8917e83e30fb4228412584d63c6c092832904d60e448aa84730b6a07c45bd8bbf16b60e1c1ce85a7075a1fa476b820d033249245b541f1824a0ca4135915508e60ca41c885b507420b5c414825724920d4c0d7875303e234c46978d4b0c4209443e888590d3e197c6a2873f06820cfc6a781d104fe1ccc39a8d7283e31c841c48329072216d41d08f0507060a7c0f887af0fd60eb41ce8955254a46b495f41f187120e440f8932d249e0d02414c3891866314c5e89303248916d61d081e9035648c41c182f7042511ce1948ef308e616d41c48b6a8b6b16140f48c5317a2315c2d38edb0a92041469f855f0d7612e421884bc88e70a5c1c88309223909ae092931308e604d4190826b1c6911ce989847302491496968921c88e70e44135922306520e948aa85251236245c5dd8bbf176a13fc2c88d5707060a6c2da92e716b6355471a8d590f72169c16182b70eea371c2398e788b6b0ca40d59231020648cc10986391da246b488c4525865245541c8826b1a220e241d28391065207a40d59231020648cc78283830426093431c86970cd20a4476889f3046644642c4833d235a05e44d581f507364b5416f426b8652455413585250b6a2dec5df8b5b25e21eee1c386a78b4e3b6a2dac13504d60c842928d31258e0ca48aa83a507220e241d687e90fd63b5c3d781f1265a4c5c96d8341067a118442f835104e6075a292c3a506520e440f481ab24620e0c109824d052202f408282a30cce14945c48b7b07360e1c16e86a70759149609a83890a4a1eec1d6839b197a318c2c9884d097e132c65c859d10ce16d402380f88f771fa43f587df0f5e4c8c1cd82dc8a4b330c64b931d1a2909ae1949155074a0e4413592c71a222d6c9788b8917764b9c5df85a71db6152427f87bd0f760d843f0882905ba09341a983510e261492688d2c707120eb43f487eb1dae1ebc96d8233067a05e40fa8593197a30849628d10a5b74ba461d426b874a0e4419481e9035648c4782838306aa18e414d826b22321d04927cef9235927ce77c819084b703246d94125a62627cc9278f1b19f62e8c1c8825b024a4b6c698838907523c141c18291264e1fac1d692a313b231ec99280c90f661f6c1568229067a060c0c5930ca5b70e2496d81e925464ca296dc38907520e0c17493270fd60eb476f92a29dbb08e419e425b87124b6c1c487b30f5e1f6c3f583ad06ce33bc63d867101960ac2092c32b06fe) (ReplayFast.packedGroup 6 0x4f3e2a88c1682ef0814011857b02ed46562d2839d23294f362c084bca797154459e53c98b463cca9e3c5a30a414a2e008928a8bd306b43e885e90bbe1c929e2c315013a05642558162a69f130c9a753c3a4a63bf677e9362a50b0eac9425187813a461a9e0c12110e53e3e06986711f1d4ed6383874c86930d24798511f83ce447a1b6c36d1c69447e2d089f286db0db409a911f1e360c827dbc02d1f6d3df69d48f7d0bd94c769de931ca1e7006419790f2a50f0eac0f383971e0a4a1a1a5c34b27694efe6d98d79026e375a9dec019002604ca7c4cf890ebd3df67be801d02654eee25984ab089d4ee61438285014619429dbc36f0e994a160f48f0525094ed60b893b0a76708e404b8284a7631c0c19a4301825e0c029cfc59f030e4e7a46dc1a511b54abe1c992aea75f06048b153ad81863c229d5c10526f94e863f49362a73f03cc0ff539b858a0c829a0cf992682008a7b0c6371ec11a2e345926ea72b447c190537da6fa12e2911d1632372064a1b6c36d004230fa292c39524450db6292836d0042331c9c7c6bb272d48de1ca83828a4b008461f836d072a14926a5c4ab10cd14962928d4aa20f183c388469b895621ca292c69b06da00841c48525258e2ffc651810d220e0eb43f487eb1dae1ebc107856703ee030c91b51078042328c5ff810d1bae04d49ca938e8c8f192c3234525871200848838ca319ae0e6c29251078d360db40108cc70042328c1cd89c903d20eac782838924461a4c1d687e90fd61f7c3d78b1b03564e6c66d93a10b2608dc88381f68d371a6c6a5c021172d1a6e34d8d4a90c7038c169469b8d360db418b802117fe328c671839b021a0e249cf939510c6335a9cfc389074a0084349859d075a3b6c3f587ed0ace169c3d7877f03ee337c061872308c2126c9388763097e4e7c66753a98036005409953a7874a4e7435787628d3700849d38b968c7f1a6c31f86caa74f0db40108cc700420e24651839b13920eac0f48f05075a1fa43f587df0f5e487466b92230d263c042ce8b1b03564e6c66d93a10b26183c0fb80c31b454e9633f868f24f14e6e109810527354ce61d581e91e0a4ce43a753a387364b429d0c75324ee49e29cdd27d27360d5a9cfc69725614ce633f9338a73b17b493c86b50ec54e6e126869705c14e661988352a72f0c2412b83a11cdd4e565cb80cb19ad4e4e27d84b6a7230e241d6538fa68a36ca9c6c3890a494e2e34f82d2a67708841118286a66f12ac10852dd807603ea8a1c32f06a90db60108c7100422e5c0108c3f06da352e0108cc686db450c1b683a104ae0e2c0108bff073a0eb43f487eb0d763b5c3d78ead0ace083c10681050332352c18352938e46404a8dfc1ab25b9460633686c6a287085c1b6c02106da31c2850d3151bd30dbc89d4863a43a132c767436d90c62e24850836d10c62fc41ce8b8907160eb2431c021172e0db48a1829307161d948c0839f10c604340108de9074a331a8c0c02117fd450e09a80210642450c5cb4c53874a314a8a1c135004203246d993531bae04345ff436d86da008463850d789fe14421b6c36d0fb71d94917436d80422e5c09a8321004230fc671802119462c6c663839b0716078c0d58213020a1f6c756856b075a1fa43f587df06d942863f587af25251f6e14980c907161eb43d987df0f3a1f6c0a0813f055a0ac4360807d045246041704f8fa2864b7c8df4edd873a4d8a6a5c37d24910db6149839b05ba0db412683272461236e197924885f30be486b42e7865e0e0a172c2e720790b86172836705c10cee1cf9360838b068c19a419785a20b3402290a0824b006c00680fa804300841c881250b420cec99b83a10652079c1c1829d1ede3c148bd933b2492095c1a98197038a0cfc11d88da838b0e84194825706a607149244197a2c606148dc917b0b420e448c191b311be0644011862b00d20a2a092c33b266e0e841948391024a4cec924825706a6065c0e28341067e08e47a541c586520e44386870f0e7e1d0439187210ea6236c0f4858303d616140e28ec71ef9236e77c92a4832f4cdc99d812507223b742ce81970e9a19f446f88db1a953b7619d9337026a00841c8832907423b747c750e386820cfc0248f4a9dbb4e2407c8edd03da438a9c4c04500860cf29c3cfc51c514e163b292fea70704ec6bc538187224c2e3b29314a1c74c2c871537f870e0aba9bec4bd07da13ea9bdc38705614de60648dca848f0e441238750a3d30d04024833ea1c747a487153778022001c07e5375803a003c07c534b8b3a11849a54edd9dba03e40f68382a63308e498c53738076485a9b8c38f0312438c8a75343a6860c1a9b7c1312486118435d901326db12e498184d720194dae3038603068532e61f68cb88bc7178c2ed8724a6d318e43925367853a454a9b2c22504460bfa93dc6b324f509b6136807505f94c7e194931ea6bb010c02283429dbb0df414e80f900863b72136c26d06051c9e3938e2a9f1f3e3c6e353558b3a1a1c90f4f8f9f1e2dec0658c88a1af02f486b425184a24d8a943c5a103ce450499c866302054a162ce81970cfa4ce27c7c0c91f1d466694380a6967f167c1c7919886772cfc0f3838f0b420cec1d58ef91e0a458c8dc935d10e53ffe28185869fa30e3c0c68edc86773ffc59f8021026a3c243b2832126aa4d94576833b1bae)) (q (ReplayFast.packedGroup 6 0x10941db8d951b32054c6c982831b2d054e6ca84250dbe09ec1418d991d12054c3e082818f9a3f620a9c3b71b2a109436f82831d1a0a0474386db1d263674905822f054a37240a9914126e9367636f83fd1b37177c2eb947e8dbf366c73046db9b36367436d86df1d8136766cd946f1cc1366e6cc8403076e38ea6ccc3b91c9136561dc8d951c91365e74783ff1d1936561fe85df0bae195c1db8e61080638ea6c9cd931d42100c75b4d9388120ffc7534d8f8c463aaa212c3b70772363c21283fd0bbe175c32883b70772363c6cc84250dc6365a212ceb3081e109420d8e9c9b1f36646c78d9b0dc636546c94d9b876e0ee46cb4d9587720edc6ce8401081a36526cccd991b35364e1dc83b72849363e2eb85df07fa363c1db83b9284e19446d34d8f8bae177c1fe83b91b1e10046d04d8f876e0ee41fe85df0bae363c6c9840d0ca2365274dc3b9077a14ea6cecd8f083236726d0c4190ca236726cdc3b9076e3a6c6c98d9b07fe368274dc3b9076e3abc20584171d353abe1dc83b71d4210147575481899a134c482947b10f916ee1dd83bd0b76161a844c3fd0bbe175c1dc90891c8e51fc7285089a9021014a418e5f1b12175c2ef90891c69520e1fe85df0bae194437186e51c4d52061fe85df0bae0edc7228e3928ff1b8c328546f87fa177c2eb86509b3351bc1dc83b71b314ca620e9328a8f325149e889a09b3336646c784071b21366620984011b3151be20d946ea8e351c469d94791cbd51f618a8233059d27fe1dc83bd129227fc9f088d4a8f7138ca3b51038196440aa3cc5b91df151de1dc83bb024212da452c8a50042272271fc4791c7d51d62a8854d13fd51ce35484b4a8e316f46ab85b71df151be1dc83b70842103c74c546d889642ea2edc5d10bb61a52a35c1370101515e029813b084602126fdc0550056021a28dc5f728ad14663208bd28a2f145c6fd851b1c9d145e28c85171c0151a622286051061316625f84ba989331643208c48a8cf110486751f580d247d221ac43502ae4fb240cc05f02722062a32c05f2035515e0199456a8c721147ae83e78c360f9aa30c0592031517e0ab80ac8dab18a436a51c39e26470c437545d80aa3fd2a2dc02d1ead3ff67fe80868227015c09b81129ec30ee47b051db809a476aa2cc027027a0212a2bc47b07953fd620e90d49d6b01ac01f827301513aae031851f07d519d6360865f055619d274fc39b075a0d841714da9873a169479f4d9f80d200f47fa4d979b2e36a46cf47c38f8643026d4ce9f08363ad26cbcd971b5210147554d978802103c6cb509784fe425aa2ac02b0109425e15f9096a113112c84451f3850247ca844c283211133fe9688ecc955333fc55084c1155133fe26784c919fd514e26684d315354dce364877f10754d9e34387650e913c7e78f85b2a6cb1ad425a50b98cfa42e2934c5a30a9a16ba35cc3950d710f3602c83cca39f00ac8e74fa383ce3e8a8ddc15126e51ace14f9268825304a49b345b58d6616d2839d1bb20e549462d0925087930ebc1e45111a6ca444288ec38d223904560378114836b01bc0da4ff3875e3fcaa28cfbd08a615926b9c6031ae551162979444a89f0e2c0fb544d8aa22d5a83bc18320ed512e08693d0a89306640bc81d6a5cb043497254478dc61b4c25d544580ee0feaa21c011000e03e2a20c555175550fe9f585b0a65b089c1be832d26593cae795853a989b16342c58c4ca7cb4f941ec532f8bda0a6c99754259b2650946d3543d8ba20feaa1dc3910ea150e67f784bca86f11ec6dc5429844250a2a1ac5a10ea14d769ae8dd884d301c413454338992133c5d3543187de18f2932c1e924c950be8648858a85b4b4c1004337871a08f49718337067950ae0619423871207da759d4231d4e10147595429844a0b32a13d4231b2650962018d9aa847104420e8e9aa84316342c58cb4a83f4654523509b833215020bbc38f25a64c040bb50778a06426a134c26920ee42daa0ec58d0b162a8aa0dc4cf099233f62a88cfc9e6f3cdc1eb8e170c1e0d0a94dc5a12535506676c9362a82f163c2c6858b17614f9602693e4a82b15342a88c1e866f0e3419b49eb8b1a162c4f55413872246b43a854118b1e162c51b52ab8b3a1252195c32b065a4aaaa07c38f26020d0419f822125a550362cf84949f0b3e1429d540b8332464a2f4c3ab0bd23a5aa04c22104460a2aa03c37706895016a028a3ea7eb08849fa5405944e494c524540381962d2a9fcc5a50f06082a2f4c3ab24fa469477593f90bd103a60748022a8030ca49ffc3a506a1426e195909aa7fb0e247d353fb8012001c09953f98bd617843924f3d871a3cf29fbc8210a1d44862aa9120a7eb088c14253f38f5e494a692cd251a894fc61d2871d27314fbe1cd93c29aef35dc9f78db9026e35fa9f7c139027635d29f6c06d007e02a29f5c7b7041935de6ed8dad027a35da9c1cdd72706389a8c9c5a5232608329f4c0cd01922d529e5c54d2795419e1949066a7cf062c0c18f98a7cb0e34023804b251d4a5e71392971af11c9e3938e308bbb0fec2ee8504a7c7060c0c59016a7c306b42ad853ca5670e3c0f38f0525660e0a9efc52f0abd4f762a8855515394f6e2a88ad4a44b03b491253d98b4a083a9ebc55115d14f562d2839d24414f4e3db820e9497154452553d1873e471a3d3c6210f4d) (ReplayFast.packedGroup 6 0x225245dc8ef071207dc45d8eeb12f523f645285b3106a20dc76b87af120a24a4765897b11fa066485b49058b6620dc3d7851924a6241228cc9210a32377234dc545084a3be40f38d450d361d9c45285b310821fc4482890b12b619c4494490b873a45ac9b188ee920b242c8b589448d37079c21283bb076e007424a85bd114a34f443e45e5882611bc2a286970bca175c33686950d36109448287671d2622946ee892122d6256a482c4130d361b6a442c4d922c921f6482916b127d1a6e2f285d70b3a1a5228cc9210ce2242a00ec00f07760edc00e8495093a13b407c44139b3214642098e268a33104c7ac88a510fa11bc2a286970bbe175c1dc83bb062a0c2c32984b7020a05349e98eb1123616ca209cf59114a21f4209846f0a8a1a5c2ef85d707720ef434d8157062a12ac329887327a613744ef85b326ea20d441d87531dae1dfc2af86cb0a8614640cc8eca8d371a6c43e84e31eb222942ef85d70ca221f423785450772005c1de85b3106a3b5c6ce86bb26ea157c2b287530a863a340cc81d31e523b2c146892490fb11bca3886bb082611bc2a28697114a21f42d988410fe2268444289e587123aaa4d0c8a50a8a16cc42087f1106e1ebc2c783bb076e0e2490e81f7075a3774061839b0cda3c344d0487d91ea229443e85450b6620d442087df0fe23a7c082810d10e623a2454c5991df1104e7ac89ff124222a4007801d08263d9c212859d01f627e40658db888271aec49088a9001e007425589e509ae03ec4fc80cb10e6104c6d649e58bbe175c1dc83b709f62794328859d23963be24ffcf59114a248423785450d7626c47c784ab09c622942c7846f0a8a21cc4ad85a51d3a22944d885a5073e08340cc89e508de0ee41de91a50ea627fa7c7c9210b1e0ee41dd84b728ee04148af895a9eb351c42374e9b9c7250dc72b4ddda6e616ca6d5c09f02c1357e6d58ea483e705e406181f29a7b177c2eb83b9076e19448e549ff8a86157a4f0c38b1f1d26762a885b291830ee41db88c0923721043f888350fbe3a7c4ce48d99dfe083a36fc6df115213244fc48918b3e246a237c5df0bae11bc448865111b2167477c489188de135c44848d99aae1d4c7ac489188de224446c8e529123177c2eb83b9076e12fc4488451089e194c05089a7a4ae16742124891897e449c45283b907760edc44884b70b3a266624b8ef90a3b0524698446fa24e22940a9846f1abe12fc89388a50bbe175c1dc83b708a2113c32980a124ae1b7c8ff446f88de147425588d9a24e22940a983b9076e153472f87531d3623644f088c1a7e6114228ec46f224e22940a988730a3a24fc2a6855113fd227e0658dc68a3b1aec89388a513d611bc28e83bb077212dc0a985a5073e23042d888351dae083c086854d113d230635d851d073e449c45285a507720ef429e8199287d147689388a50a9a269c4608e8d133111be89388a513d61aec34b83b9076e394c69e8e491c76350425588731bba16cc73588350ea63b5c74d8e6908de24bc4d3851f1d9511be89388a50b6620ec3bf88351dae50944ad8945129e168c28e881b08de1b22a12d127114a054c2d2839f021a083428f889f93c2138c44f4413882622a29f9c5df0bae0ee41db844f0146194a9e9c3b9076e138c2295375a34a397c27189dea62b0e749c846df898e1b7a74ac4031ca915a62b48e94a4af12fc7b3516b8b1e45aa8ffc9f9099251ec45451a5876e365472249df9d12279449f890513be131c8b5c3891b51457e2d2839f27a616b2488c58f0b1624427b3c3b9002e0eec00e8f670969224644888a9099e2792448c4d3099a224289ed48112412aa655484c728a53ac61dc83b71d621b442018d9188223642758c3b9076e3a649948eb0a21f205441d495587fa2552844c76522753b069f988369d67034c6e34eaf8eca44f2755c39b07593a361dc83bd036647fa4ddc7650772005c1dd801d22d61aa425e8e8d245e04ca4bbc5631cd523562a888d491fb26ec4bb925311f93a362748e8c9d4f163c4264ea38d0e450274ec7b70b593a4e0f3859f1df13a361dc83bb28e53a262c7858d121523662a688d89b4f0e8c0d590b69407489488b8da692df16841cb9141262a25ba4ecc3950d121d2a4e4c395221d26ae3b2852492df1a2492549558aca054a48dc0ed092d237e336849c914b22946cc891a914b237c1c488a5075a27641cd839d12de27244d5931f12a922961c488a50fd61ebc0fa859314053a1e3449256914b229446f4da78d2a45026cdc3ab2349281e2cf915e93c70e441a048a5914a366c0bc8da703ae066474389e30ab6281c4ec81ab12aa0e742d3820d1dae1fa48b1939112353a1e1fe89d90366157a6d3c09d12dd36862028d829b3b0eec1db869301de3c326cdc15313c605e4452809f03c136660f385a11df1365e91691189b2b0ee47289089080639ca6c9c233068522ee46880d31175357e4ef84c713c91b7e26988948db7355c77c45bf8b2e16fa2ddc599084b0eec1de81e90b0d104e4ad810d1361101e28b8dfe82a7054c36f8407082616ec84484248b771b6c1dc83b71b26357c2dd4d9387fa366c36d45bb8b76054c2aa855314051b7e1db8413077238da209c1530802106420983b92112392a36dc15307720edc72884011c8910961dc83b7084a3a7420f8e98884b10342038ea282a7)))) (q (q (q (ReplayFast.packedGroup 6 0x3b4c14b8a9919e213242c683a907064f540b681050d723c8280bd127237233d41cb91650ece12fc5949141251215748ea8cf119d60f04722500b8aa23a820a1c79f0285400e26c85c29fab168c7504f8b8b4620dc7504c458e3e1c6c2f6420785260e7c171869705ba081c152813505ae0c84622820f0b4a33ec6eb8db327f63e2c23084d9243531161c3824d0f721ef43ec879d055a04fc114807d050a31127ccc5a525c922ee7698cf08b5b151c27f85ad204a144a124c29711760c2c17e8f0304920b2a7c7c46126d93dd625581029e431aec7904f6d83323d9e76b8eca9eb316643af8ee10ec13b9e35a86af0bd91b3620b86cc858f00ac02b8ee704a90aee15d82c707053cf6805906e9e2f026404a80229df300b420b80572391003e05b8043001d3bd620d80009dc318c43a7866303213ac6029802728d53aa672e8de50276361a750c58b0b5d3a761e880f3092d3a4e2cb84f10b853a362d293eb0b593a2623386af097137462f986190d7e11ec7854dcfa0ce1c926e6c047240a0f7c3078750801f003c7704d9d801e50b26ccc00f281d36560078f3c9ac7003c9974d3d801e504a62cc00f265927fe007930082ef003c0bb49f9801e4f9a4f5c00f27c5277e00792b2939b003c96949bb801e4e924d8c00f2681269e007903a9343003c9ce4999801e4e9a4bdc00f25dd256e007927a92ab003c99946a3801e1a8a4a7c00f26251f4600787d09293003c99a4945801e405a49fc00f1f3120a600788289277003c83a492f801e4b0a494c00f24f1249600792a49243003c954491b801e4442488c00f1ee9242e00790de8cf7003c33d4905801e494247ec00f236d23d600791ae91df003c8d641f9801e07e206dc00f01b523a6007912491c7003c8394115801e04520dac00f036923560078f6c8323003c0c845ed801e17b2011c00f0045229620b93509123187402b82550bea00ac87787ce9103194432b86e7050921f687885de8fff04ec3ff485b8092423221ac27d0869215e8f890e48fef01ac13b90088c8f003c9fa864684f701ac13d90088d9b410c3fb94588bcb09dc85345df80ae51522ebcf5f1eb516ee31d94448a33084c29c84ba89db0e741c4858f08df4b440fb44258936489c7a9441389a63cfa1ddc297074222421dcc37d06e60cf2074c0b32005037600780dd01d10ede00780e51fa90d7690291070ea10926007860d1ee9054e005885a803b00740a98dcf08ea37320a9c47908f63a8200eceb91ba211dc754401796f619c45e1400f876e0eec2dd8413114a26ec1dc895b02a620dc41d87af0efe215c1ae8d9911d2163c0fb80c3084a2204007846f0b3a127424b866d097e13b4366864110f9003e1dc85bb084a220420988a51b3223a42c7815310ae0d7441b87af03ee030c49d839b125e0e6400e85df0bae005c0078297272e0e5418582ff059634c41244425882622942dd83b91b3223a42c7815310ae0d7441b87af03ee030c1dd83b701963ab44a28f171251054e21285bb0772253c0a98413114a26ec2d9923b097e495c28c85e511d1215e2dd83b910ae366447448d1865223060c4913690af0ee42dd8413114a10944a785a302a60ef62c783891e650ee60a98413114a16ec1ce85a50772495c2d988351dae0ef410743b98772104c45281530b1e0ef48ca43b99b320ee40a98413114a3b7447783bd232a367474443bd820a215a1dcc413114a16941ce8153003a0ee43f487ef1dae1f9c10783bd0b6510960a98413114a00741dc83bb118210948c89194884b109474685bb1275230620988a513d63a4c48848b3873a464a0a9c413114a16ec0a985511291054e20988a502a651d21dec10518b1054e20988a50b4a15144dd842507720ef4746853d03323b2c76b88351b32054c46084bf122216c20a9c54502a62732457c51f1c9116ee2dd84249153047c8d348139046204a212c8a9084a3664457487789a63c7a28ec7131de910961c488d50a3a21dc4dd88e309a645ac2d988b3106e10943d7859d243a2342466c4d30b6522ee14b830b0605147628e88a98826229228ec5a912aa2334271851c912b0e943b048919a620e0a42bc01d1ac51b6e70f8e7d05b6379234dc0eb059517a66e08e0f055639d22ddc01d001e17a228ec01d10ad14664a284c712b511be4a288e924a624a2209c01d07720eec89384130b7a12d2209c01d224e0ee41dd86db0b6e12d200ec6a90826229400e84bf08de15141dc83bb0a32163c2dd851d096e4f04082869b098e46544ad46df88ee11d46df469ba32a251228ec01d082616ec25f859d076e0eec24b83b91df214747d245bb914a269c36f45198826229400e85190dbe495c749913c8a33104c452801d097e14642f2913d0b7623a22f2c3bb076e22422ddc413114a007425f846f0a8a0ee41dd83b70d763e94749810511ea0e7c8e385891331146620988a5003a12fc237854507720eec35d84b7278227ac0828519098e51e228cc95b27a226c2209c01d097e459200ec69b0bca00742cc88a906ea1d3a00ec5190d361794209846f0a8a1a5c4528d99003a23bc8b58928803b0edc482859d003a39146ca887c8a33104c23785450d2e16ec4528d99084a167421285890a311a6e2f2841308de151434b87570ea61a6c2c485b9114a36642ce88fd0a3316cc41b87af117614648d192532782) (ReplayFast.packedGroup 6 0xe742d2916b075a04e496448f18b4a3e6426987828d5b1ab418e812511e20e6c18e86ad0aae049409a88f112f223942c7822504424e344a887811282030c4c4c927072a44da4bcc1352752089411385a5021a4bcc6938dd71bce0e141c19107064123c647889ad224a24aa356c135024a003400d8db1072a0c8407c808b12f236ca18ec557027f00844e24125826a0034110801b024a04fc07c86ad113e36cc188831c91570ea41c146ad824a088409f8135001a006c07c935489d7088c11286ac863b022c4b1413f872a04fa092c135024a1d944554125824a49ac801808b024a155c9aa889f063a13ac4cf89ee89d736cc2758917099236e4374922e89d7165442684c913a90c7644f898911da25fc2648ecf109d049609a831d024a400c2759355113d13ae09a831d024a400c04593a91b5a24dc0868996824b003400d80f9024a0c5c4e0431d826a003400d831d01f226ac092431d826a4ea400680151ff6400c18e889f25324efc27580a8a007089411083950d120b4a7fdc135275236b4491810d12bd3cf678481350bce176479e933d25121a5267fc38919fd3cf68a088aa9e731604256853a939f0e1c979497991fe03244bc499f92fe241c4cf89138b1e1ed245ac22704423fea2abc8b50aae370c1d288c8916b155c6db85d90bd645a4388489f9e7222d22dfc4cb2642213a2abc7670b3217042df90030aae244c0e990a711fe227c4e749138442088c2f084e50bb216642e184df0ca20a2c4b889650c8239ca2dfc5e109ca17642cc85c309be194409a800d002a029c4894557826a003400d80f901f61a4c4e085d9001a005400f85eb08c216fc26c92ab07ba155c21585051e7a1212772c1051dc944de34982d2a20f437c3ab9106a24b134c8b55107802a006c1d483a5026624dc4ea888d220e444625f8fed13e9441e8b5911111e23c240619106a22345ac77f80c31e1223fa4fac4c909a627d2883c88d21f7265c77fcf99021a3bfa4a8c389075a1fa43f58ed70f5e07dc2b3858f12a226a497288a0a1e325c449188eb12da40344b350e59cea39643628e6ca1bf0c541d28962a03f0e242ca81f4a01b131c8b546ad87521ab27cfced727b1152e2a5923a9f2f4c9c93e46e185a61b841654f398192032c4bf4f0b89f23e7a12dc00d003603e447f888d04b625e2771c39b1b7a35d44cb4e878b4a402a6d8c1e91b6124362c5890c9c6316749b34dbd873a24da6bac223044a0e9c6ba4975870e25d26dbc767230536c61d58f049b5f0eac6e141ff8b4207fa6ccc5e10bb2194a6bac11f05f9277e20a8f0a93831a4c1ca9428932b165c80149839e7250e2499c09d27e922d647680cd120d22ae006801b01f2149409243bb9cd2147c6ff420b86120eea09fc30d1d0d022e09a800d002a006c45588b513be1c1c045813f1b3203e46d982830e6636f209fc223044e0e94045807d115625d409f9231118904fe111822706a206641a98225126604fc87890fb0416169c39189c0827f24cc113899513060a4c1cf813f26c21e6236bc5a725d5022e111822727fe088411189df11561b5c6d78db11aea17f401582310f821f243e6878b1fb2022c6db8dc5201a22061fe92548daf04d445a822104460a2c142800d003603e407e86d70c9e079c1cb90e51e091b5e110822305160a1409a85e10bb2089c328888106221b5c718835307464ea47f64e31a01a40a24efc3a513be22ac09a85d9001a08942f5801b1b8603e468e901e9b87079c1128227072e0e0a4efce31026a003400d88ab1b8603e407e8d4f072e3c149ac90e4930724cc086899492770e9478248b5915622d468e81350bc217642f582271b660c741d0893b0722258245ac135001a006c07c8225002a260c7cb88b51dc60e844ef8960916b06ac45a4ee392be04d47714f97826a088c11383511f2e0e8c4af8ee3a7523b8c4914983801a006c07c831d03ce260c1c7896093070e8478248b9870e3b6a455c8ab0446089c45c9231124e030c86f89830b4e0e941a88199073a08344ba8ed7229e1fa498a88eca2034b3410650f1820a4caa86fc22722a922e645588b89a8b38b41558e0491f334ac1558d44915723e44554913a81222d2455c0c31e1222aa47cc223275a23e4a0080c90446089c91888e5033206cc48985a721bd43961d08320a1bf0e74a0c820c91f34eb406488f8a14f088c11393fe915722ac06488b88cf319e43b0836f06f21d3c2be866aa0eb1c7c3ad50738d561d8a812c2571e812446181891105f9297e0108a5ea02f0fb49074f8186520d0263ec69324dd15de23e85770a2122ee14f90b88fc31374433416d82da3c22103c3a7023e08420b6c16d181a27741d588731d2e003c8b1416d8186405c67d85a502da3e0454c810d25ca1ef43ce87e10282081c26488bb18f93e0680b8cfb01d631f40768cf102da16842c68387072e03941ce80c31b523e9c12884bf09821514336847519d61d448398f8108a20544711416d8b420e5c658816d204a2a640768cf118fa0e7483a908d90821fc49b15075a02e33ec2c685a50b5e16c425f84c119d61aec09184bb20e7405c67d83ed19f2151c67a503b89924862812cc7d070e405c67d85a5073a079c8128cf1075a1fa476b820f020a1aec23092a72605409663e8387202e33ec790c4c90b1a36a20b6c2011962405c67d81e72202)) (q (ReplayFast.packedGroup 6 0x252e7a38e328913481473b42c7858e393c254841f1cb90b1e719887d1b0e189c20f8e5d107a37142448e770bf20aac1634489887e122403f47a79c6621f46c3802b0c0a001c03780731c02393c6b490e91cd1107e719841f1ce221f46c3894b07fa102c2108e4f1cd221ac2598fd70a5e145473e8df30f4e38024a5c41f1ce238cc43e8d870056015c04387850f0e3cd411885f91cee1b747ef905f1c9d21f6033814d050641f220fce3310fa371405b8149165e39dc36288911b0e252c20f89729297019c7198149008e18742fa8643108e211479a87cd20be393c21780a71e9e428c4a5487d92ea361c211813d10f925d639b89739cd2258e7dd89578e663a024a5cdf3039e380249bc9371cf925262598de48923124473b4937894e39723e7c4a71cf90956313806520d21f3c12a492f8c321b0c20a903f108e3c542f989df218600b47088d87121b09f471948ff8e6e39a2476c06f00e6145a450c30d1e05106e1cb943485fb106c87642e782ce068216dc4790bf208bc946867482270b6c0898fb121e9098e1d0829705fa098c1ca88a101b607ac17348a1872a0e8414b8d3104933d1412442d9989a0b642c5858f16ce459c52d48978b3e3a7234ec1e90d3921d620a932890c316947a446798eca19e2425c03d23e91f561d4907284f7113413d47c7850651b2385c40928c91be61bc892e8d8f05b45d2469b8d0249da1e4c03707911a2e0f590f284a30e6c128433783160cda312d1f727c917a61c78d9c86ff1a8c6b1432b86fe0caa27cc3a5134113d63008d72893f0e5499c4493874a25221b5cdd3117631121afc46109ba12e216cc2d90b1631442c58567189a163c5b3831d18aa134c09a839d05e630bc9b183870fde3b6c3f381050b66155480b8c4685e70e5c780869301ee4abc86e925a85b331342c5858f16ce0e5c9858c5509a6443442087f11da63b7461742a9852e1a2a153c7671eb1086e1538d3104350a9e1ca82f2843708941138889246d05a61c9869a829f17842ec84f909e902d61118e210442384c16d8e351bce0c6418d814d0292053c6c48dc71cbe015c425895d1ce60aac36e8e7880bb1d7c3ad869700630dbc44488a100621d5c3ac83a500ba39cc3968e8480bb3a1431282211c2604fc9e083851b320c5414188971b12015c01589dd11fe275412a89370faa45ac3c584cd24a900c609f88891cfe437c05a8d8502a237040ab8e59054e05346f180b30442383c01888a100ba24344768d4d1a9204941cc836f0436089c16c82f10e7e39ec1af82a9075a1f8c3f582310df21ebc3e287c70f921e4443080d50e16164c0fa817902d20d1443a877686bf00c41af42f1844217a44c7895d05064392153c5e70bb20daa05ace7f0442383c486813f1112437c450812506de179c2f085d9001a006c05a849301863c2409f88891142088470790df016a0b6415388ec816b0884707802b111239fc486813f21be04942f385d91bc6053c0a48e591b820bc405a836b88d611e434a8e7485e304fc4448de302923c2447690df054f35346a4839905e2227c3f140b5854e02d41afcf551eb50bc61108e0f005622244508e7f121a23b43ef813f21be0e641b7836b06be0eb43f6877f1296378c17182f1029226b44b98dc1055608c436387c10f9a127a4a5c2211c1e39fc486813f024a179c2f085d9001a006c4a584939b82055472c84930d2a040473a85a122c61d4490a8e4108ea3be2249c1551cb200ac486846b0b3a124c77c87511cea39044ab8e6d21ca108ca2b901523c9255e8628fdf07fa3f74726494b9cfe0884707894b121b17e42fe890d1ce90b6615382d912ba0c3c4b9494b8442383c015805d04621f243c5946a921b1cfc73d449388d605442498d851df23902476c13f21be0e641b787e9075a04fc2f385d9044e088444f838712ea3c248b19225067e055490a869512fe396472084751ce922861118e210eae38720e1c015003e0fb496d85810a863eac2ad81c2913f0e1c1c488ec912f166409f85e70bb21d9c3a78e930d2913d627a8650911b17fc77c4889827e0e9405089628aaf15742e240a18bc2176499d93f5014219421c2c13f0bce1764501413f824a0e1409f8557111236c22abc125044a089c2ab8d57070622261c888888aaf049443c838910fe0e741d687ef0fce1d9c45085a52016225a09fc125027d0e160928dc3027f0e9444641258aae049409f42f38d1250a2092c2f3024a0e5c2d0813500360e1492586ad8eca4cf21c2c2f3024a0c761cb930a85e704946e18557026a0e14179933d220e0c741d48223275224ac3ab9316863b04946e183a5024a370c1d4812505e63b4c4fa8f09018643ea179c1251b860e5c09a86ad1c6a3cf418e82f105e64442356c1251b860ea40458385024a370c09a822327520c843ab9317132d0e166d78124863b4e5471a41258d5a085c18e81251296247447284d3070a227c4c4890c913f030c35682250442227c1ca82cb061223aa1c2c94b026a155c092800d044a089c00d8957070a0e1c476898901f634746d98dc7220e0e0a4c4c38711da0e1435682210d264d1c47549579296049448e88e5063a134c486c90d1b51252e356831d024a163c1c4898909da07dc4ab87af09a61fac41b83ad0b6236f42d192931295262618e82250442030c06580c912f226244a049798712) (ReplayFast.packedGroup 6 0x380403b8e5d0002390c20b802d042a37ec0898e8080f701dc72e862f044635440b5807525ae216c16b8e1100f600047218417005a014c09d86cd010e37143c280430f2a401c01140778c5e000472181e11b0e04f422384331cd2393c02c82fd1d02180c03b8652842b1f0c6fd41e180a2145413d844b209a39a46cf851680ef1b8c74240518002390c0288d8700ee252c6f281e11cba3aa420b821514b205841898d6d05de312c73b86c11cf908560008e43082e014c01690ab2002393a0f0c07703c107e68f78e3283c342ec719413d92e638ca03bc0511aa20ff403b8e4f086e10cc03c8e6910b638444a580011c861fec7408d871cba3aa477a81138f0e3c54452825280ef252c02883fd00ee01446c3805907fa000472184471cd20f9440088091e2a1e347ed91cf1d02437470840779b0e01640008e43005a3aa48004051844601ac01e91c505ae01446cf816b10960ff421d8023026a045c72780b11bca017c40183e480a301ac8e2862f1ae20e846a890991c22380484f835500a20ff4225843b1cba393c031807680f7252c6f240778002390c1f288011e2a4d4473b882d1c65014601e822300d618bc6b8832f00460df48e283a11aa21e5c0fc9132800300046c3807b1ce201447f18e1e80a301dc03d8e711fae39a40008d87088a0144727824d00ca189c0898d9f0a2e38cc43e94690db61f5c1f5411380f639c400080899b0e0a0c719407b800225d46c340518002361c84a842f03c239c2000c0011ce201ec70880511312393a028c077000239c403d8e111aa2012c0448e01215a387c7eb8e690442103c0898de5001e371402882810f09044e03d8e11000239c46a880770096022470090ad1c3e189c7eb8e69081e210c73e86291c6609fc84b908f1b8a39740138112811301dc0008e711fae39a403d8e1100fa35440cc81df0112393c4038e1f10b609d403887a71c65022603b80011ce23f5c734842d2192020639a8e8080f701dc0008e710c0a012c03d90c71c9d01ee03b80011ce23f5c734840f00b20f84015807b0a2e3ff203dc0891c3e01dc0008e711fae39a4207802b00fa01d40408e81219210fc4a58de51d5201ec719408980ee000473886050096022472e843f07b902260158077000239c47eb8e691ad2189c70081131bca01bc20f40818bfa00ac87091ce800301dc0f08001242a3a04040843d011102060008e5d04de184c7084001827a387c1638e4f03c20ff403e82151cba02040388de51d521c2c7b4800084df04f470f82c71c9e186c01581131bca01c40404215890e122c0f0843d027a387c03e807700960204009807503be21740c7413d83c201dc4488e331c22085409e8dc5057e46cc4ab421580ee1e143e690210e663804740816b242a46cc76991da827b009c44040819c660b1c727861b044607841fe80771aa2020473e863505de3bb41388e110e6e00ac734843d1cba044c6f28421026a04f46e2800f042a09bc7c6442180564702040c2c71c9e23fc02c81e1087a39747e18d6f0be20202163c1e1085623fa0f0c0772192255a044c7311cd101de03b8e7112ae02241638e4f03c201dc7388df31f76361c867841128c247b47084089858e393c0f080771ce237cc1fe84431b0e016404442c783c210ac16390cf1c210b1e0f080771ce20b1c4b18d86858f01dc73882c71122387a163cdf300ee39c47a787c10f46078421590d110de380428a805505cd094e73b822f8e7e3a120f0c07711fe39c2044c76d28c102062448dc480ef38cc16386051be601dc22080890102361c84a9046810337cc1638077011239746f2808103c2412c85841e18c0a42ba040c13b0052014c13f82791c22387c0408787033a3cd470082311f5e171c727811388161ffa044c4411bca20f46e2802f0f8e361c089827f04f202247084113907a37143738605211e1b547f2862f1cfa393c0898e1e80ef0b1c6f286051be639a403b8d87212a0104222828320b620c47278e7d0762017c30f81e1107a484c0ab8dc51c3e02a401780b3043e01a4700851702ce42120f0d0950c0a111482340779cd20b1c6f28df300fa014c014807711da09fc13c81e11c22022472e8ea90842020c03d87871c9e3cd42168231143617e4248815a8113387c6f28053107a3714a3587870f0a3cd43e6822b046208bc15285c71cee094c04486da91db379430288ed0dce20f421f86d51fca371473e8e4f081e42a2476cde500fa3974754842100f6393c7f286e51d0901ee02980830f0a3d747bd8f6b1c3e3f3c73e40779be639a401482c71bca014c03e800700f6380403b80751c9e387c207862711da265c7548fe0932f181441e843f0daa37148548e7c91db103c014805304fe40643ff8e110f0e397479a883d23a642fc6e282ab1ced01ee6f98029058e3794029807d0332076403d82791c3e067475880811b8a20f4754407b80fa39a4476807b0c5a10b4572908f08423972476cde500a601f43178079211e393c28b8ea9081e40023d3c07d1cd2379484b8dc5026e262403d85410a2e18bc510908f02b50b1e6f982c700ce01cc0388d871c9e387c01487a71c2238cc4cb8e6911da43e24cbc27f088225ce8278e84858f0b1c708897328ce39a24b9cd51058e38444c48e4f2196387c6f989731b0e00a42078fd2931310b48674973888a433a163c2c71c3e))) (q (q (ReplayFast.packedGroup 6 0x1960008e43229a38440288e710be61864032864320d2211a02ac03300a20154738406580a239c401986c31cba3a142248e690e62035a02ac44911fd00ce0198d870002390c0288e710be60194727807b00aa022432188490f161cdca2e8e691d0a38042de93de8113014473886190f9d015674280011c8600cc6c3802d00aa3c540288e711cba3d5c73b80838e7e255a03dc0511ce2000472180331b0e00b402a8f15240211ac79a85f30d7a01ec72e84770d863d5c7198dc51cfa39dc16286630d2a18341188e1080f7014473880651c9e3544742807b1c3e21bc25384a11cfa1afc73b873f1d021d0c398808880f700cc6c38057049a0004721802d00ca393c25484a7010e3dcc04140659c660144738861b0002390c0198d87005a015478a920108d60f343998e6928c63a04742903f0d7a1cfc73b945b1cba16f428d84fb02aa371202ac0511ce223fc3c380011c8600cc6c3802d010e015c02a80591c3e38042dd8e4e806738cc0288e7111fe000472180511ce2019470f90531cfa46ec6e280331ba239dc03d8e4f01d2384413b806b201237cc848811281d33ad401f80511ce200047219053237620cc0ab8e7d1b8a379472e86c3103101ee71980651c3e21bc03582230002390c0288e7104ee46ec78990ab0252029473480e91be61fcc3fe877b022a00fc03d411580d6088c2f2802303660cbc8ae40e9807a367c011816f0a7d02968dd8277215604a41758f130c760b546f2886f0a2a01ac11180511ce21fdc2978df31c02059c02d91c3065e068401187a5007e3cd403dcf4f1c21019603d8e1100ca39dc8a68e3280cb01ec70880511ce218740008e430be6019432188471e2a146c6e280a51c9e24349f681511c6502960008e4300a239c430e85f320c2019603d8e11007e014473880011c861b147198e5d04fa10d40ab945f1c9e02a40328f150a36371415f9377288641ec122406580ca200480d407b80a239c430e80011c8601ec72780a5108e40fc0748e770d8a1afc49b40e981d2044e1178e8081d301443998e70814b0004721803900a239c42f990ee8113433473440818002390c01c80511ce217cc040407b8002390c01c80511ce217cc03d8081a1de200203dc0511ce2019480d40518102384403d8d8700a2387c0008e43011210ec12a8e4e811301440528df30226022403d8d871b3e3102052c0511c3e02047088113011201ec6c380011c86429484987c11cd23d7422680e901a9020603d8d87010239a47da844d022602240288c40810302940408df2814b01ec6c38115014a397208ac07b1b0e022484e8e4f0226014470f80011c863dec4008f15208211d423b8e7723e63712040c08921ba0202089c113011301ec044411387fa04f2074c0011c8600e403d8d8700da18b47d790091f6638046f98e8102ce143483f40d78e7e3a0203dc0511c3e015c0008e43005a01ec3e980d680f701ec70880011c860ff420284171c9e397431681f881af014470f80570002390c016901101ae393c03d8e1100a2387c02b80011c8600b403e80e91bca020c2538e5d1d5202140898e01105e06741e58e331be611d413f91f91ced044e0288e1f00ae000472180e901ae393c041807b1c223ebc7348fdb1d02044c6f98857208217dc2358e771c660b043674113a1ba09fc71940e981ae393c03d8e1100a2387c0008e43095212cc72e8e7d0c42428c7198e0104fe425c7d78dc51cd211dc28d90411cee47e46f940d780a23f6470f407b8002390c01685ff21c201ea06acf7b1c9d020e70f8e7d0db642ca03dc0511c3e015c0008e4321aa014470f8e3300ae0004721802d07fa101420b8e4f1cba18b425486e7218a3a0486087c10f9a093c25386da80a3014413c8e3280a3000472180511be601ec6c380d5010638447198f470dce379402990b51f6d020e719808300f6361c7a390971bca04dc6e2408381aa01ec6c380011c8601446f980370c5e38cc7a386e71bca014c04187871e6a42948758e1081071b9c85a808281ab38cc0288df30002390c03d8d871cba105c06b8fc11c2200dc7a390971bca371402980b308ee020c3c38f150f1e0f2c06a85c90791035e4a58ea880f7000472180511be600dc6a8909900d638448e282d700f637144a58de50166029472e8477027238cc8298e7d0226035c1558e771ada0ff421d80e91c9d044e23b85ff0f261e4442a87f90cea410c73b83fd1ad902963e38e3280f700047218d51213238442ff806b238a18bc6b883a100a237cc01d811300f63d1c76882f7028e246c8408797014a393c1fe844d034a39a470080630229044e22591e680f7379401d806b238a18bc6b883a100a2397403d81131c9e10ec8dd905711c5044e700805b0002390c6a890991c2217fc03580511be60f841ff81151cd2113408980aa822b145c7f9411380a237cc31781db022611347d98e8080f700ec0008e431aa2426470885ff0c5e35c403580511be643dc72783ff022a074c734807b0a15045681b8e328227000472183ff20ba01ee3fa8f5d1c663fa403bd0531cf90146317822300a2145403b8d8704f601ac6b8803d209a39a48e283a10a2e073c4258f95022a3b7a03bc0771cba00047218d5100fa00b420b807b1c0201540898e1110b643740388e811d5217ec04187871e2a0f2c23a84771cee48246e2411380f6) (ReplayFast.packedGroup 6 0x3405a80151112370a006c00d022a2312006c0810116003409f80150446088404e8289029e058a006c0150436003400d810101f213c48b2408b8142022c04080150bc217641118221050e24cc9dc81131c0a38d436986e30db213ac7178e271c5a0b6c4a84113824a21e205ac765016903a61c4858f0a9a4f22050d3c1027d022e04080e9002a022c771825a81170054045839d0252044c43f84eb014104a61cd8eeb117e441409f40e9802a086a040c081025203a46d788ea81d304a400a8d7512be0e6c074821b12ba4d8c3f587af0272164c4b441398442005410d8e3512ba089c0fb81f51a8a05e43a2873f068a2582094c923073a049444180e9075a1fbc3f387e91dae02d43b3876512da25c42d282d91f4e36a4263820f24d215544b3810512d6405c4b240e9802a08941108387071225740b488ea816b005471a40b38b323c2a055c6e50dba4502042c38f244901761bd876080af1b7c6da403181a64b84929401f9d4a357c75f841d1b49005600a80b50156149400f8f1b063d007e00a80b501561674230813f09ba007c2f58d570062017425b85871fd61412018c015027e02ac26e80b51cbe16744ca8135029a05243f08dc71ea6088c7108d8900ae009c1108e13051600c43a68e83072243043e489c513961e2c26680848063355c2ec800d0e8e3c140188d6f218e3942055c015016a04fc0599157278202ac09f80e9062a43c2074cd571e0a00c405582211c26179c2f085d9001a17ac00d8695020239e43a78dc70b12166415582db131a227c6d489268167005405a80ab0442384c09f85e70bb2003400d836f072a48d434a81011cf2371c09c82ab061e25fc094847901d2139c72f40ab872e0e1200ac0b308c204fc26e8015029202ac3ab84b8815702cc09f80150292118426e80ab026a1764006813d1e0a1d1495583dd003e17ac80b8505090904f623585d904460034110906f1a5e34ac69d8d1b027a22341ee8d32827b0ff411182211a5e34ac69d8d1b0bbe1e1c3c48f15103a430c26a8d33240e10b43628d4281af15448e34015802a1d5c1bd813f016616743f084dd1ea611842ec800d003e17ac1ee92db0a0a123a00ac13f016616743f0873f0e8a13747a980ab1e0a346c00a8d21027e04d42ec8223001a08846a78d2f1a5617f411887c90f1647442ef40d589ba03b465e40b3816a04fc059876701ae0354082814902423c240748129128225fc2d28edd02264b2206ac13f01ae1d9c05a80b30156003400d80d502024f040ad84bf01d204a44a0916b120d04a62c6889f022604a42638da9124e4f0c4724129923a4f0c4c740d59b861d542f08757072e079c49d813f278202d406a841b0166035c18f80ab044608847848155051612ec86284370252077c46440d78246035a08ac00d003e0452059c13f044a089c05940d5827e179c2ec8225044e1a54059d0df062a48dc06a81e90ece43c2055c0b5027e179c2ec8157015602cc34a911721be0c5491a916521e102ce09f8151029a055c7d280b3027716747a940b38bb23d8a055c13f02a205340ab85d90156219c24c8f63205902ae09f8151029a055c112822101560dd483783db05a6349468e88f912fd02ae09f8225044e02ac86f9236815704fc0a8800d003e3c240598f050eae02ac04e813b022b063c45a40ab827e05340ab80b5022a02ac878413b827604fa059c13f016a0dbc1c880b3027204ee04e88c4827325c44b3867112b902ce09f8151029a055c05a8135044636fc70d8de101663ee41788223044e1d4c1a989b2826f3a6c36f8e3e815712ec81a85e1001a005479684390156444c1fd4129802a007c0e181cc822b04fc10b923521be0c7a089c39b073a24aa074c5e70bc217642f5898d13de26a49f78916816b1d9409f831b06261aa44af80b51cfd035e111822507524caa06ac1e707263c12052c6a9231902262d292f281070e348334081824a220a03dc3a7246d01de11b934680cb096418040559e263caa028c59d0ea100e6035803f0c22422a019c73b0e3100b602d80b30ee500060288e710002390c016841d1b0e105472e84031c9e00cc70884351c6500ce01683fd0002390c0288e71082a39742018e4f01121064734841d1b0e00cc0e981d51c0237cc7a787c10f9a428c70f80a51c6500ce01683fd0002390c0288e71082a39742018e4f011210746c3806d083239a471980a502ae387c7fb80a71be6002c7a787c10f9a428c700852f095221c2016c0011c86014473880391b0e019472e802d0f0e3c54a2d8e7701063a12016c051000200e4019806508a639747198e431b0e00b473885f328ae51746f28e0100ee015c70f82230c760bb496b805504e239f47088619125e1b0c23b86431b8a211c0078f351e9e37ca03bc0010072361c86a8e4280cb00e46c380330002390c0288e7100ca1e147ae83e71c9e10c447f40658072361c0288e710002390c03284a91bca014c7fa40658002390c01c8d8700a239c472780591fe901560298948807338cc0008e4300a239c42f980651cee015472e86c508ea01dc32189df1a46211c4228025006e00e46e28f150f9a37cc7088151057e0f1c8d9827d1d02212c2848e011cd240840ea90831c3d01de0288e710c3a186403b8e1e80cb453470880651cfa414c70f808100a239c4019822f1d021cc4734843901a9)) (q (ReplayFast.packedGroup 6 0x4f34284909b06d514263a98230892313c421d85450996121c2d081e70b0e11a4233849107da3eac129824508aa13e63018601083512462a28487099613c40f385a10b0e11a4784843b075e1244809853f0a763ce40d884a10eb60054116876501e22aa41908e8a8923132c27881e70b42161c7848467072e1c7c01187650ea6079c2d085870996121c2a2828909f2128427d84910a7913e626584f9231608b227cc43b075e2aa471c44f1a75e121a05bc59f08c2135c80b889725b601bc00a824f016e4142275c54711ad13562a88946899715342a889fc892702dc0ec930f00760052248c1b10459122e3f28f2e890f154446944818fce233223ec04b219244ac20d4169a40a106a072c0e5051205a423ac43f14090f9e39183e718a510fe14489d7138e497c46e4169887e05a42c58445888a234a229c3a525d111164e8925f137910ae352907487cf12b42a14169887e10ac0b488b711961c8c1d281bf204a42dc45883e7281505a68bd816888570ed41d989b5118e3bac49a81e50b4a10ac40d443f81ca05a42d089c31dde235a21bd3c1113906fe1d58723037d10d61da83b303ca169440d442b86ca3e9a1e6c105202d0bc628181b7030a41620e1c5b3101620e20b4c0e5122a05a448f87651e8624020b4c28912320bc42d988410fe2070c473828912320e742d283ad06ca05a423a42f18386239c07289150512246426384cd1212240c80b810502d246520e1c0e5051224640e184bf0fb6247c26984c7099a21ec484890302420bc47d241c381ca245414489190b6620d442087df0fe221cc082813111e63a7c34b8c531201039607282891232168c215890103860e941ce83b50762464c2d78199106a209c9e38713079910ae07288e701ca070c14489190756168c1da83b10b5e20d441393c70a461c4c0cc8901079b42dc47d41c381ca0a2448c81698b16243a072c4370512121c07281c3114610ac14489f1075e10d48b18187030210ec1e681e51ace254c0e88168879b06040c38289079a169c4a9813910e510d62d08289075e0ecc407881f087e10d423e8481099619b49338a0a887f0a241d783b502f2144450041c3886e121c0e191630b460ebc1da83b102f2061c0c0842b087627a4288881f104e148c0cc83af076a0ecc0b4894303ca122a0e1c48701ca10fc2d183af076613242c681c31e1110fe449858d075e0ed48b18179113214444108f8a886b0a2406180cd040a0e4c4c5442d861a40ca0e1c0c30889039621b848701ca10ec2158435087e458c78482bf011a05e406183af076a0ecc2888825102a070c4a1842d090212fc26384c10cda256449e811d22820fc4a2384528387458c78480d92372070a215c289055628042c889f0879b0ed41d984930fc9039624384910556169c072911703ca0ebc4c09163087605e469a83cc8557162c2c689e881cb121c24885a7247a169c0f283b507661f9407283af076234d469c8d411a3e184c2158d2d23ee0aac6a340e5875e0ec40728d351a7243646a04493875e34d2248c5a703ca0a241d783b5076628044f89163087616440bc8511103e122e69a87e4890f459c24343cd875e0ed41d9858b0799121e24382890913228c1448021138d121e21b843920f626f221cc5a3075e0ed42c5900b087220dc39493f6886f22b414488dd0b46145414488dd086e234a23ac3b50766079440d44458b56443c23e443f8866251a21dc3970b4237340ff804b242a0f7c305841a88730ed41d893c71e223f5221bc58b072e168414483af076a0ecc7508563106a20dc41085110a1e05e43838205083648146b58d670fc910d6144895308673f347849163001e21ca216c3af076a0ecc21644318ece3c6a216c59105db11f4409851085130bb41d791650ece0a247224421a782229a20fc39105b5103e81c827a87cf0e6c1ce892c87b70f641eb800728790f364158510814f010403680a687971d9c8ab43c9879221ca0e1c18103850f263b38f7522c90f1e1d4822e870b132c1c243b78af614f21c2c3af0766213c2ca9102801b0c2c006437f83e2181422b436b83ca0ed41d985790f7e083218dc7531f550c4e280824e86031c8c2a042f787620bda17ec09f02b50bde1f68e4885e30fb448a42ed89be459216dc3a5045d0b6615c80fc85ab0ca44f142c7874245c2162c07310d5015e09b8056857f060411642a7861243f2144c59923b21d3c3a4836f0722183c7c4428388b612f2140c397253509f635484e906321a24378427b89b23e9213aced309f5080e1c9820284df0ddc78342639a2a106a12dc4d920510966269919e801b00341314255801a0daa007c00d001d094e0068f16849f00347734245801a3112118c00d1dc108be00682a6845b00341db40dd801a0372113c00d0bd10896006837e8447003469e4177801a05da110c00d13f1086e00689ea842b00344e641f9801a447a0f0c00d1ec1073600689ba838700344d841b5801a269a0cec00d09f10646006899882d300344bd4157801a256a0a8c00d12a9053e00686a2829b00344a74147801a1f4209fc00d092504f600689448273003449f4129801a24a2092c00d13e50456006867a822700344824101801a23f207cc00d11e9036e00688ee816b003406d40a1801a23a2045c00d03690206006822c804700340c8401b801a17b200ac023001b) (q (ReplayFast.packedGroup 6 0x33fc3f187af0fb220840bc83272846030c1d88a890b3a0e441558051260a49c43838aab077e4f7428742ab872219b439f82aa886b1a5c26692b08513070c526828907922aba144c28908432a248bd8a2085770aec54a43ef8eca4a1a1e3c39b1e7d0aee0e18a4d26c60e6c53d8a5d14424c7c544428994720e24a0881c3149a0a2453592b7078d0a2651c82bb07121d945589411038629341448aa526de0f1e53d839b078d0ece34481e91e0216749aa846109b64aac7a8860f01ea053c11283dd07de40a215dc1c3149a07a41d983950756040c9198a8926620544127874b0e060aec19f43b593b21a24998870d029e089432286ea876728e40e18a4d14d60ecc55293ef051229ec97f8ab08767070c52683b187624a120e1c1c307660e545448a5d152a234451043b383860e541d985a5076a2aba1d9ca3907661d9c557941107120e741e3d06b1e650ece0e1839507660ed616d8a9487672abc0e18525154a28e41d9900d15610ece6ac8aaf1472070c2928aa50b2a0e241ce81e50d1239e467f83ad22d63ccc555846d0a0e45b217bc23f067d070e53582f7072e070c2d283b283870bdc1cb8a6b03860ece5578767078e450453d83858cda0e120e1c39d038629aa1c2d3ad04a10bde5358a3905ee169455787671e3629ec9f7899515490bde1ce8a3914d6226c9b187e91dae083c10682f714f60e1455783c707630e44544438580060e749b187eb0f5e504467f944f02ce033c01642f794d60bdc16b8321070a2abc1d7c7671c690e161ce81c3a6c6070c3f742f78eca37a43b28a3914d64c2c17b41c38fce070a1b5c8d522a50bde55280ff1d650bce14b82f3061231f2155c34504524dfa144cec12499070e8058aaa81cb1d944e4400386d60a2426582ab00060394144858f0fb6070c17b89f726de3c044d789910f6a108217bc1c300061f6c14480e505ee168c504838527824bf44538475135d0e1600187db0386238217bc00301ca0a242c785af106e1ebc427842083870a241b581c3070a27b42d182f6870b0dac155800305124dbc78082f70b460eca0e1c1c3000603941c293c11131070e0e182ab0512039421c83b1076a0e1421a836b86d60ebc4654435886e000a1dac003119e366c4f643b1800607a42ce936f08c23c042c383b307623fac29a82e785ce49f21d8cf0100064dbc07282890b1e0ec4079902912fa266c26e87b5111d0ece00180e50512163c4d2898527821ed444e43b18b3a000c0f484610b0e1404127868d28761d2446389b90ea606b42ad854085570394144858f076a0aac2d783b303c6206c1b288410fe20da41d642ab85560a242d1844513f90ebe8d580028557039414487070b1e0ebc1da850f104220dc1d882ab118e232c0a88c5287630a242d1800306d61f6c9e08a09119a22721b5cd9b00050bde07283890512163c0f183b50766206c1b48f3285570a2407282ab2476235a173c4b30425000e001828909aa000c17b82e712990bde072800305120ed41d885a3247620d44138523278e06643898939074a42dc49a42e7800622c4173876512b2070c49e855b05ed0b9e0018f431271070e14483af0762190426681c3084d00ce302824e800703941ce83890006122414485a501ca163c1d882e706d634a469c853900650b9e001854509120a242d280e50b1e078c1d783b507620ecc0cc82e7090e076c0ef817903ea1eb43d787e5106e346469a8d390b6214cc7b1842f097e182c70b859d090a219a173c00300671cbc000400389120a242d280e50b1e0ec421a85af232620dc3d781f51a8234e429685151aa6000c2e582e70f5600ca243c487051117861ca852507ae47dc307874a89130a242d280e50b1e0ebc1da84cb086a16bc1b288370f5e20840fa81790bc2270c4fe850f0912274a2f0c0e50512163c21a85a50b5e0da48c98199106a209c1da83b1278e1c4c2f089d1074a42dc4de45e188720a22244c70705a910fe0619354851303941448a010b2610fc50283af076a0e242448953073a15244eb83a5138e0e4419485e10f5a207c0fa850f02f21c1c7c045e18b4e0ed41d88ed7104e083487f852089130a249e084888bbf1d949db913a8bb30e9438e87628b93140495e41258ec201741b781250b0e19943a745c7872a1c7c12280db0d1e08fc94745bb8d4219e22bcc4670cfe3b1a23ac39b271903ce1f6846109ae12d2072c28901e60394500854908e914360f384d708c2405c2c388970a0604e2285c39301d60812278c09711b6024c00a44eb8202084223ecf97042503ce07980e50aa2243a155c4eb11a503ce07980e482d30e5c23e919b02d207fa089c1b109163c22079c3970b42079c2a2848709960aac23085870a02140c24880f309ae02dc96d85090a8103ce2a2848709960aac24881e70b4211842c38503072e366c26a839d0b4a3c2406180ed01e6122c9ee81b10a821c7c2848113096a4f348cd84bf027a142c77f858b134512460f385a108c2161c2818501072e0fb41fb83f90226466c24581ff1e1a062430487108917038407980148557151424384cb1b3613540f285a1073a16941cb81e705120aac21d84f10922160428583ed1fd60fe428693dd0916506c3ad876527564f52245c3af076a0ecc35484a715523594245450d845a3c22285c3af076a0ec41d98d5d1ac21dd43dc820f020a) (ReplayFast.packedGroup 6 0xb402843ef870e3cca016d31b005a13246438cb7070e0fbc1cd83ad1db217a2016c433005a321c60c86db196d00b62c686d517c22fbc3b280cd005a45021d1c6ad00a21f6c1d180898c8a13245d98c19196e0e2404443a38d120e5418688a123d6186a134c3290d3a469c0d583a304d248c2153c0f1002905c60b8817580a2008466f41718c3a05c40288175054e19d409891a719f10a9e0ba861d02e2014426982a708420f242f286c50d82468c7538c190f5e041435d8fed106e135c2f688cc8bcb10849b7858f09a61794a1187b30f3a05040828213035631e43608cec88432de4366838726de2d642d28edd1db61fbc08287e7119a1aec7f684d728810a9e02881750c3a10841e492b7054e30642ce869307920a9c60c858f07121aec2fb87eb0fde1ebc3f39423119a030c2aa927118250a9e14b938d0b7e14cc08282a7179d108626986d307524adc35d8b5927aa04147928b6882eb1874028817509a610845e08cc10712163c1e4839b0f6a309c1d685e7192905d6028861d02ea2f0466083890b1e45ac1cd87b508ea309c1d68c951a1a179e0f487eb07621ebca1541758c3a05c40ba832100a2179c36284870c8a389c9b184d70fd61fbc3d787e72346510446645e78bce1b742c786e718c23a9c2f587808dcf163c1c4839b0f6a0eb43f787e7119a1b7e2a88c8c8dbb2de45c3839b26c61fbc3f388cd0aaa3c745d545e78d461b342f38c870f6a32da366cb790d822eca0bac0510c3a05d40b845e7a71a17ac2df417582ea121c2f3838922d61b341d645e78bce1b4e2c58bb88c8b121c35185e722d64e3460c45e7970e173c5ac4175872a07a41d585e70b3a11841d885870186038c07a81b5029a084c0b78175020a48dc0a082b90f361ebc19e8b950b1e508a2f3c5e7176632dc1c4839b075a1fbc3f388cd0aa234122f3c3950bce23342a886448bd746fc2f54645977211d465d45e7875620dc3d7884f172a2e840d59265216e469c194829b0bce04a230ec05108661914269861d184e32541ce85a5070e0eb43f78d130fce402a322c64508661b4c64a8c27070e36a42c58d128da71b4c35d901300a219140b885a103ce1b741ce85a50dbe11842c384cb00263c2406186c3020a2362361c6c31fd91b7e02886dd0dbe321c1c38da90b16341236fc5a5073a1b04926883518de3b5c106819918f230c412b94008dbb404c21985a1072e079c5f086c1183211842c384cb030205d45fe8c0926be2482369c64500a210cc3698c95184e330436dc38701111b4e02886d30b4a1b542c58c8d070e4bcc65d46d5a7aa36a4086838718c11b4e219848700a22f849b186cd8fde1f9ca0a88cc8c8b1b341d481e7072e0a5c1c181710866014480986bb0c8a0d34784832f060e030c299810502821b4c7cf87988d9b05c40288ed308660e5c36985a50d9a17a476b883520163412366c1e70b1a4f540868ca1031232b43668c388da710cc5fe8433072e079c0c48c09179e1b36833823307711b0e98184d724810d1e0d08347000919161d481e7072e0a5c1c190130d760d34183813d01e23c220b8cb4300a21b0c0b886448d8b2f841e48b7882e31b0c028817110e604143628ac31d4e2bea361c05102e210cc36146c589a62d12361cb4515ae2bec1ce85a5070e104c2c58b3c8d830e1c269858d019a19c4361924d0ae211fc40b87f10fba1b02361c387106e21043ec87f10d830ac41b393628d7f05cc9ad42b1819a19c4158417196861afc0b8805115860f2456b46a38b1e16345d9417182e21a8c58c46bfa56e05c2351c1e71de62c9233dc68f0cfe006a0b8c171168518ee7af920a82e30a240b8863b16860144322c64509a619d65e083c9184d1916561916b15ad18ee0f38f09056a2c940418b1882e305c4191863b1631190e07a83b08c770eac0f48627872a0ca488c92f70e1e1c340ce41c981860ec20ddc1e904660ca483383b9037644a414c8185002905c61d581e900a210cc74b9323039205c416183b116162cdc23a8ac28c434a442f181e08c3b3b4c210461b852e0ea435583831cde2f441a6c34d0e064da22ffc1891b2517f6787884e8bf73e6476b88350b4a40ea2fbc3ad0a664e5c5e745f18c960c4427891bc8bdb155460945eb873632b22f4cc191f3232da2f3c22126bd135602880ff0bca372a265c461202645242c342bd89961352159c2b3057a0e0a2f2c5e5019a032c5bc45e5990e03245d945cf8b4a1e0c7cc45cb8ce209421e7c3cf227d14ce1ce8c088a47004c282402d8cda0942001c0030059141e0018770800b000c00244ed80061de226ac0030b9d132e00187768913000c3b74487873a0e6c5f74485a45644ac791405780ae3a6a236c3a50ed244ea222ce450b7a38ea154c30d0551030623480c088730e6c9b14437a52a373a210c4d3099234321e4c97909d90a269e585631c51051e97181468387458c0078f0880a3070c52683c903862934144856703d22abc2108a3907121f6c558805114d64adc53d839b075a1fac3f787af0fce508c06183b1154a131c83585b28763167478084610d26161c37e930510ce183c79d800b0a0901460e18a4d0fb62ac42108a3900a22a9415dd3c30ce2034c929836725be4dea028c1c3149a0a24557842114720e242ba85730ade159c0f4859d08c24dbc2c38a7b05760e6c14987e90fd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x704349872318a63ce435a83a500e201d407a84a71e1a14ec1ea8312814f16a42b28aa909f601a4729407580e23e9407a8d77253202b4053827709324e6434040718e6e038c00a40698aaa2c4a007c00f00d2497c0d987230b52344478485a11da6037c03a807107f215042ad84fb0405025614b88aa80d31ab4034407187260054153818680d3003c034855b01ee0624038933f0af61b6c04a81dc80670fb496d81f10066115a07bc06907da003c2ad8d9b0726079c2d48071267e15042bd8503276203dc26b843b0f461424784824501be13e430e4187830e081207bd33f0a020fb42a08cb908e61d6412783831ee20dfa034c00f0b5201c40348ed309f603dc38d871f0b421e6c33d86db04460fe476240f78b52003c6cd8ed309f6062480985a10f3607fc36d921b07f240aa034c5a904ea01a49ee8071001e366c1c980f7283a2aa410185a108761e8c2848f09048a037c27c86190a5a12ec082833300ce064a199d3af054d03de07b92ae8407404c03493dd001e366ca0e8aa90b4210ec3d18f0901be03c41998075002a0fe42a185811fce4d940828f7d00ce13e40c9c6d1283d01d60f3850303023ffc2a1915d095a4bb2038c779001f1ab42d4800f07263c2403a85651f7a168403887230e361c7c29485090cf615e41118b1080e316842a185810a02140c0c982a70f3645dc3b192db00e20de422394310cf64ad4111407580d2003c1c98075267e17b42bd850103261c7c284816b8cf6493c11140c18b3e143205bcddd144901d69ee879e801f003c29585310b523ef42b2867302d6488c2d08f0903861e6c15384bb0ec615e403a844706ee18f406d82230e1619ea007c67302d61e9c1f6800f0d52344427080b7097601bc793400f8f4e0fb4339816b00d21dbc00787230e361c7c29b80b71e4e39ac03783a30ea64c342bc8794816f0eac060818d1621003e3d383ed0ce605ac2d48fab1fde15ec28080b70326080c3cd800f26f91e9e034876f0f3e1d94735479f8b523b4c36ac4fb0da919ce2d086728f1f13ec5548ebc8dab2aa4729467387260802212c5a5244103de2cf80f708c210922f6c53f0bda064a034c0690ef23c2436a85450ce61b542a285a900d21e9c3d18f0901e2037c769843b0ef21ab42d083930a12091427c861d07f24ebc00a46d580d21e9c3d18f0901be3b4c21d87790daa1864339c53f0a82140c1fc82a68c333b4c3bc86ad0b420e4c2d482a50e361c7c28482450cf617bc27c861d07da13ec5548ebb1d723adc7c9865f0c3219ca30ec4730a7a13ec281861c8dab01a478480f101be1de42d081e70f3e1e3c1fc90cd095a00543b181810da91e3e03487790b523c243cf86ad1da6156c55484fb0186150c3c78fe6866714042a183f9002a0604199915c8f3f1ab476980690ab62aa42d484fb1e12030c2d083930a1214b43cf47798362069c3bc47a7a2f601a62d081e700d2458c911819302d6161c1f38b108f4719fc869841a80d31ab42d084331da6458c784818501860a9c3c583f90f3601a49ed87a309a613242a88d088f470e742d28eff11b2508408285b10f2e3db441a40698f36314c356806909a605b2034c79b22c6061478482a707f2030c034879f8f1e12ea034c5b3106a3b5c3cd8c530b5210cc8b181851e120a9c1fc80c31da61ab42d081e709f6467408284bd0f2e119c0cc806900ea3b2c5e58233051613e4223824513051e6e2d0839302a21ad420d867b0a1217223cbd18f097a1c6c38f84670f2b19ec11147939e121e46061878f820a46723c5d163030a46e478481e7052e0ea4778833908361ae4347882912350306060814c8f133d0c5884785846e0c8a376c0010a62380a18bc3170d523ea483a871b022a089432586ec8f0739ac34ec69d1cbd1dee11983171da91de61538f088eef154454947738aa22a8a2f6c54122b20fd42f682028db70e4c0c490770db51dc6735876f8aa2287a348c2d306fa0d52340c6910d02006a3b6c08108a91cde39b80148287050c2d9475d8aa232fa368c6d110ea364474c44af8272140c257853c8e9313e400d47478b661e7c0a2473b8a9e16ca39bc8d520891cd62028cc48e633fbc22a93928e5f19ec20d470b8a021c12375c4af0a851b9e2a8919485e74f3429e42a985520bca36ec5011f5519160d886448db70814153c0df054d0cbe197923683270e4c2bd85030406080407881928dab0ddc8ae46d38b16163460b46cd8ab64c1a362c551146d1a762ad84fa8ceb0c3414b83a90d561f54629871b0e3e4a7408a8077044919160d380148c37156c30d461d84a6115230dc01504a645ba2fbc55b148d17b606f8226818304e40de810111aa03022f5c393118117a62a88cba81af0e7c08680d68bcb0ee488d834289ab08cc77d82cf0e7e4b02243c1290eb90e8e009800703250b268be82c908350146802913e805b00b42728051110a00b2028c02d086200b402883a30ece13541ca82db19d9014601683a30ece17942438051005a13549c680a1174117960168599093e135619084d4874700b42cc83970ece1d3c784939b1c6905d633284b882e3004c1fd402d82ea05c401683a30bca1a1c2ce84db243e44fc0238f9b0149179e9e589768bcb00b418e817088df0e1c210c5511e650e8e0b889ab005902261c4846e805b05c4016931b00a21f6c044402d8746) (ReplayFast.packedGroup 6 0x1d4412286030ed9006600c8525006a002400c80370b522aa434e4037a7ba14942d4878e803300249ee800f00e200640b9804308c21a4c780859d006e061c8d490c51dd2368c071801507f22a0c8e580b10b0e01ac29483571501010e0048137001200649ee8aa90b662a1c41b88210b52003c27d8d3b00e205cca0880011502314c3948e5b0e8206542a1804309fa143a0cac4ad219905cea0881991166290a09bc723150101c61ca800927ba00d40078d3f01f611843498f010b3a00dc7a887110c22183c09b8187032a01c46d1854109261d4c25e4137834e06c432288d510c503ee2d486d4810f2aa49a640578b4a16c47b388348013015c007800908c200d4043855b0d263c042ce8ee9030e368c95581950186038c25f86450a8a075c03e8746816302c407d84031b4103ee725841d1af902c671b8e3d082235ea02bc009006f03d423083950d263c042ce8f0d0d3e0f54169871107023d4200ccd9b0069002601a80870ab6151400782a50a2a16a455484fb1b361e0c1ca80191c8e00241ec8e39006e37f403180430e3e1d4c38d8ec50976396433d82451bb2187c72b80570bde0fac32f880110a219da021cdfd1c8e0e5400090130a86363c2bd85810a023f9c40093650cf64d1478a8e570ea236e428d90c51d2900de2ad81b303a61cd46bf40099a76002c004929320264ec404a40098ab600249fd81b303a605cc6bf87351c71006601a80870b5215142ad8aa9001e366c3c184fb1a76505c29785270a5a404c00483d90032041425993450dd6314c3b18db90e860e6409b8425180900662ad83d91c7214b4000852f1bfa0fe469d85151bb6010c02d80fb003202c42348195219a37c43a08167006e396c37b81a10f4a1ea424488650b9a1c62021cd7725323fdc90b8df11ff23862004d3fb001235dc94c809706450026004804325ba075a0b9d0db008235da05ec57b0d0203d40b993051a9602f20b9d2fd015e086205ec69b07aa006a057c36f06f20b4416982350645021e0438525010e118401a800f015e1a4c780859d2352434c0c38071017a15040ca875301024c0c2498da280e311841f683f902e63ba403884a90929061e0f58ffe82e703d424e804100960762057c08708c200d40d381b1072a1a4c2ce80af017a191446a80e3271502f678090d323521a4c07a8f0d07aa020438886fd0a7502be23085350a72161c0f6837b0c8a1d8c07a84a710cd022e23084b520a2093a043c0af011600d40078087267e140c05e4099a67e14042c185810af6040c43983ab266e12bc04c8032810f0fb428a81a71ca249b41fe80a31b1201641f288090f1a021c80c8025032a37d205ec1df03b602640ca40af81160fb401a80af03660c02057c0af0992134c66c40af81160fb401a85a9072a029c99f85410af616042c185010a061c7c3aa93b10ea612f497b867b246e09143a880bd0c06020430e40a7872a0fb401a81a7014e0ea480986bb0e3e1c6c1a580f70cf607b42bf85b504a619143a8824507a602ba053c035035a06c41f680a70eaa0d2c3a980bf01ee16148f040f78e361c7c33d81ad0362069c1ca83ed246e4bdc7a6829911aa0914986825307a61d44057c60308a9029e2d4800f006a06b40d881a703320fb4a0b8fab0af6160c2808335015e029c4c1810527f64fe40ca8ec91795029e7d585010b0615ec1ca84ab0d6a1d5c127867b246e1d4446a8603014d02be2c18fe7017e36343ab9236811716a427d8aa9006a0e5404581b318a61c8c35a91590a7e140472980010cf61d44862872b1ca9022e2d484fb1552394c2aa8cc480eb14541f183e50c46018c37640538b1e00fe1c483c6806b2c449498c5323561c8c03a83ed072a285c01a901709ae11843498f010b3a49c405692ab03820d7437e8542806b003ca0b80f70a8a2c4403a839507da0ff4391800118a61ad41d291ab252602bc152803f0a8613f42bd8501049e19ec2f787510e0e180c308860f0d224d147f384bf0b6620dc410808b02e600d4029408b8a2637ac7e38dee80a70fb4000817307da150c7f3844907fa00041528f5b1e6a1cb46c18ddf00a6022a0b9ce091bee381c4028e0c81171e1c043403fa82e0e5462986b5074a46ac94981c1007e36349a293fb011607b47a2824f0cf64b9c3c282d2807f0e541f683a518a64a4c01f8447089a41bc6bb938306460ad43268f45049d00fe0dc81c1033215142d48f43072a0fb462986b5074a46ac01f88d5002a07b423491531e8a12dc7e2906d049e19ec25f87410c2a08dc5e4839d1d1900fe2958f43072a0fb41fe87230002314c152819306621c1439f8741040605cc01f818682e70094a2884a31f8a346c6998d43242217cc02281728407011c221843d1aed064e012839507da0ff435a82a5049e19ec2f783d3048218543a08173030f026c01d925a82e71454a2884a31f8a34dc68d8d2b0c46175c1f440f78b522c440078075072a0fb462986b50e4646ac9498fab0a8215ec280817303320704127867b0ea2180c308860f277611542279017014e01f425f88d505a6030c50b81450e8e1e647b393da814f0fb400483d304821cc496e809b06460b3a03acb110e4616a462985651e72029c349859d142e01d48da853f07f2129c25985032556126c023807080eb167434991ab18a64a4c0e08075015b3e346a540758372)) (q (ReplayFast.packedGroup 6 0x660198545001e009c00485a90032156c27d8aa9014e16cc71c925f1082015c3f88a93272228d41e08a328033002401380330b5201ac00c83fd1f7a394403a88011e6a284415282331c26087490585f51c8a1104739406b8b5200cc2a280270012003c7de806b00de0e741cd8a4080df50445079195232604140cc806f0ea64c343cb406f8a86463c2bd850102a21ad433d943a80d715944398fcd024e14c4080800124fa08f40a886b50d5e172433d801b032619341919108806701ac01980270012497c03787771cd501be6cd8f010e1e0264780870f0d2611840a8869b03b20fdc2a084bd03624fec7c6934a80d7009c3b88033001216a4780870f01321c34349819508c205440c8869b01e607641fb91b5263a12f202bc39b14e500de7d68f4a8067015c7358033015e009c9ee8d9b006d015e3b28033815e00cc73580270032003c362877300d6292c2a8900d155900ce05780270012366c07d80330eaa1d4c38d871f0cf60e341f68057256a088c122857b261a08fc99f806f1f1a0b4a02bc3ed0e361c7c33d837d07020a6c07b83b7044500ce0578027001203ec983925f1b36003ca0883ed1f5615047f78501033200cc19181370cf64d9425f8057179500ce6cd94111d92028c0bc8033097e015c5208a27073633fa07dd3dd01f504de1c6833725ce3dfc9e6823f049d02be013876f1cd61d94013876f1cd6002428a80fb07fa0fb409b8e490ea6399430f80ae826f0004013876f01f60ff4004851507da392431180af87c6200479a80af064638a2057c2a50466382c905821d045638ec2f7802507bd029e1eb860f0c4902663a98172804f029c04c802700120e341e4901325261c7c38d867b0b6a091403b8bca814f026401383c9071200241c680a71d562fb45f48bc7065208cc88c833d0e0e05e476687b10f5e208c41b91450ade402a053c0af001e026401383c900121fac3d7884f071a4c2c60b8551014d02be01383c901320e2400480af1d562fa492f8acc815f0264013858f079200243f587ef0f5e1f9c42794231d9a030c0bc81371e021c3c349815126961a6c05785c70ec504de60e8137182d02663ed8217013104de269899c813306e404c412d8c5a150204cc027071246ac04c883710821ebc3f8884f1d5632a204cd1ab004e0e2404c812d0b6623342648cf0825b0eb41cd80f58aa232aa04cc0271b361fac3d7884f0132134c59d40998b66013e2a88b34804f003c0278027026e20d40048ed7013202f635d82550e1e3c02027c7db004e00242d48461042e21cc0278127017a3f3408080f5025a0f4426b813a825b15947148323046616747808693285e127205ec127025a41dc1108015047a03d43498858809f009c00780bd2241009e0078027026e002402788351dae0e3433a8143014d013e02783ed001e009c09b883b0f3a20d476b800902d60e340df8099052e1aec809871f0e3619ec2da8245044608fc986879105a5026604c925f15723e6455a409981322d420dfc38d02860a5c35d90130e3e1c6c33d85b5048a088c11f930d1dca0b4a0a1c55116ae3e645c2404f801e009c89080a7001e4484a1985a9004e04dc41a8ed700120e3427d80fb1a76070492f804f052e1aec80983a9252a1c7c296867b1d8a3e0c111404fa8663cdc71c804f01333e645c0404f96a62d5c1e08b54804f1f6c09b800f042e05ac02783ed07fa00244398099037e0414093919d0286009c5c0810510821fc441a87df07360eb41b082dd05c649fc1528fcd0a620404724823d20be382c3e0822a809f1f6c0079121286616a400484fb038241dc4398105044204e411e919d0286030c03e8f37009d07062b28e5282d7134c2648bb6826f0024007813702d60704a0b41d98b3a088a0b5c16b026e00240e0c0f302a23c0205ec55107da135c80b80f308c2002400793650d522b0483b93e10272140405e416b801e05ac0e084c916aa3a1c5d841c18b6216cc2d2944c82d7003c0b584d309921f6c5db416b826e16cc04cc55100120fb40078545158206b49f0809908fa15ec280871f0ea605aa09bc00f026e162c5d484cf224216ca09bc00f224216cc2d784c9099e169409b8b53037300240cacf0102a21c3c93e81738d36091209bcba71762133c39d413382ae095208ac72306ad02c62018e50810f181c328407b852e01ea021c46109b612d2004c0430012021c26d84610d52344405284b507ee0fe47a680b126224d52058c69b0faa0ea41868245253a192c37740ad8d5203ca043c00f008600240538009010e010c2a28036810f003c0218009010e029e1ca86a90eca19e498d875b0ec227244ec8e6b0a5a09141bc8f83261a18449a286e0810f00243548d110eca19e43ad89d90bc2391412286031ce6106466240718eca1e22021c7db001100de35484e125b611a42c083ed1d8a12ec7d584730e361c7c122806f022a19242168132806b13242e740198b52021a004c035001200642ad8037008639aa035c1ad0ab6026201bc0350032156c01b806b01e6405c349859d0ea61aec98380ac80d700d400c855b07da002403584bf00e215043a9847280e306cc540406b801200d400c855b07da01ac09b854080d700d400c855b0366029a021c551150d00de1ca855b07da07a40d683ab27c221cc23e857b0a02140c093871f0e464ec433d825325ee) (ReplayFast.packedGroup 6 0x3dda08bc76b03fd019608b811b0029017e18191b10e361c7c032837d053e1be410a80db00bd09261d081e707260a5c0758248857b1aec15e430d9dba2dc2180d31b001d0b261c38b4a857b048c0bb414fa272003a037d10b1ea2161c037814f07ee4f3215ac3ed05f23b14940428d8aa22be213ec0cd280509ce72986e91cd5092e0cc824389c632e2120d25318b908ee35a92d6846b02d433d82d1059e0a6c46a8241003508c62aa8b2c8457131c2648a24844b15445844219983a133460741bb871a06ea0fcc4e1076904062d18100837f16041f34045808a0b220d3c5471fa9044e0d38112833f1d9413e403984e600e20c9c0090059063e2179022831b0e8481241018b1616b2058c51924f901a61cb81f8801f02c4007404f8b160fba007c00f0202013c029cb2b099a2cea027c101001e063456980b1160e0e6c25f8b3b09a628740278abf0b420e5c59a858b0aa201a4029404f8b4a163c1c4804f1e6506363ed8101001e2cec26993c11439050e1c38fa68203003c25f84c1098e163408080b1161e2b6c599839b16523d0c0348551168104063ed800f098e13249e08a2481ef1d942dd839100de036c2bd874b0d0603e412292bc80a7471c8c981050332014a037c39101b61d32034d193238e0664082819280c716342c58d0880a70fb40bb8fe70462150a01fc58f0b1a2e0a00ec3c507860af2008c3ed09c60402007c011160e003c00885a500a6007458a8ae7007e10e457b403f801203ac0378062803b16943f787e720162cd2008c01d001e0e742d2858d0b6220d476b820d10821fc49ea8edd15de002409a88bd033216342d888370f5e0414580801115723b34a1180d102ce000a008c0eb0021007600785a50b1a16c442087f108720e7441a8ed7041a066400e8af108a62bca00ec58d27aa0e742d285b1106a3b5c1068199020a16a40048395007e3d0c62987230d6a1abc07b8193236a15941fc84ad0a7e45640c38501016a064433d82230ea2183c034801c807f002401f80eb162200463cd8142801f00445698011001e2b3201ec841004f1fc421c400f816200440138009064238d40078c530d2e00f2013c011004e0632058c6a90b761d943ad90750e36091407c80b0807b2b2c56d8439257600f20c6cacb031a10e2013c011004e2b4462993db0b6620ec3bf869715b61b245648acf0cda0c541198151221106363f787e727b616ca002c7a1000905de2719308828707fc2d08797031a06141fc836b02ed03de27184a72369009e3b2802700e102fe78f83ac817b163405bc58b1669004605b87db278246ac4398011001e3dd205bc3ab246a0022058c06100e1014e0298abe807f00fc55e406f862a1352030c3910e1e1d2a02fc23b068900f633886c8804b19041e0842880331f648a0866d22fd00461908e26801f1d9415a800f00224c749fd93bd020a0fb41fe822500121454140818f282e006425f84ab27aa38946f68df91c5e059c30f819e80330ad40078011263a002496c83ed044a1454713801900ce02fc3a982fb0a82110c226802480334a5c51284c7143900463b2800f056a0fb41fe82250012004407f803d00be112400c81bf25e2140c0c38219094602c202fc3ed07fa14547128dd71b6635e402f83e510121e3480e403d80122c4415a83ed044a03dc25d902d01f614c435a81510002092c3934011962216a41c8800f056a0fb411280090b4208d4925801901ee004423485450892111c25f814326fa16cc34b86af0d6a20ec111877f0cda0a3462686c900de02da007c765001d009670a8e251c5637e46d98e2300c23f2a007c87303d22c4415a822500120eac41f8391045603fc7e680bd001e12ac252927d0e3e14dc29885870e861d048f48c5904860f4c30a864d27ae38a2007c0bd004a3f341f683fd001e4a7c180809b007a4dac3294301a52e0c02007c39103d20fb4007853124fa0be42588151252a3f14127874304860f4c30a43019c2a38947ee8d7884971abc36782228093092c024804503fd0ad63b28aa90b5213ec1128e2684eb4a7c10142359e12458c9bb8f26845700241404225801208863b2832084333c6429e8f191f09080e27c8650838318bc33d41b98372194a0dfc3ed0af60c6c98641b987e618ac2a041b188ae11443028868832b1404045419387da03da0b9c72d0001050e7c38f290c6a463a09dc3b91df504de6298723264d00661f6854100324cfa093c2330bc9040625b8fe707cd03de25d8fe701ed03ee25d84b70ea63fba043c28d010e0a1207bc7530a8502f674b81b7027102c698b8e151fe23892057c1eb0f95026611992c11df501de584854f160901d68958f5280df30f42e78bd280d71ad483a40638f36460c8a090750cfe036a019c0b11ce500663a993cc801f113c02084568013006400483a9052e003c1c6901325261aec38d871f017a19ec2da822301b609142be823f00ee4d0c9ae82d2804f27642dd842b01b5006600c8033004e1d947d486a9008714b40214027801200cc00c806b004e156c0538e45054a14547d486a90a5a1c6c38f85311cfe39441128e030c3e08fc03183eb0c76384a013c06b0032009c18b8a1080d71d9400cc06b0a4a0062035c01900123c0438780990e1a16740198545001e009ca08846102a206540c8869b0ec6036c1bd83f71f8a1e5c08291951489))) (q (q (ReplayFast.packedGroup 6 0x4f04614839d01a24f0c5e140d18b423bbc67140c7813a0c3c0ac4017802e085c00b8037018e0aec63d826d1865031e0638b7b0b423bbc63840c7a0261aec1d480c71dba2d6c2d08eef17fd031e33881230fd61fb43ec877f018e4d3c5d684e3230e2daa063c1e70b423c248b18eef072e030c0c0937b05220c0c1c1830706924ec200bd3c1002e031c5f189e117e1031e00b8037018e0aec63140c7873a0e240f7813513c2261c1c983ad01a2031c3f487eb0fda3b5c3d7880d0efe407c0698c8109864d3c320847b191e05ec2a9802500b3109c02c82fc81a70e4c061809f02aa041406982090ab606640ef4017806e0e1400b8b5a870b00dc78480c3002e2f8c2e58bf085fb12248ef418b8306062c00a4017802e2e8c2d08eef198d04de2d08eef2282439c8c14017808a0e4c00b8b7b01863b743f6877f269e2eb40aa8105070a06cc2ad813682ab138c17e40459e12458c15f808d0b423bbc022811d02aa05848bc84e3189219647154155823a02342d08eef008a0e9418f815504ba3a2413093f10e920a2a1ccc31507310f0e92f8c7082770c5409d43b98d5e054412782450b9104ee119813a85330a6489943b78e36171c33d924e876b4b6c76282451fdd090e2ad8242875f12243c391cc87473c6c09f9331194502be1ca8315015d0a5622e86990cde0a543304399837a0ca414d911c86bb4a7c1ae865282ff4a7c1ae8650800b00140bf4393872616541cc8c6307124e8ca114399a7de0aec6614393802e2dec1288b8881a70e140698be319260e24353438596b62efc3dd8b7a8687169c9648edc847b08f400a42c588b612da117c62f040508b61c8822e83e74ec43b1411b858a12e201bc11b09ca00da08dc11b006d052e3b2814a82373abc59340af89aa07cc09340a78a92435a01bc037014e288c0108b1a814f4f0401b8b39014e2b645a380af15fa08b471a40af873a4f0c0578ac4814f00dc56c839d168e2ce40578ac50b2a0e249e18afd075a1fac3d79423023619b423c847b014e138c1a140a7806e2d1c59c8ad9073a02bc56285952846030c9e18afd1662190458d947d0cb2029c71e411b806e2d1c59c839d015e2b142ca8389075a1fac3d794230fda1dfc9e18afd269e2cc4271811b08ee0d0e713822d862a2bb208dc03716722d1c1ce80af158a4f0c57e8389075a1fac3d7901f0b2a508c06187ed0efe4d3c5988b1b02f2046ca3e8aec82371cfc347834309c6058c7bc8e22815f0e5c8b18f09222e030c57e867126c609443f587ed161a1f643bf83a926f64d3c1488b31015e08b4065c11b0d76138c9304037806e032c3b38aff167616642188b0f07262b1c018866d0e9e0e4458e40cb8862032c57b8385157e1d9c1e58a1d064203fc9bc43858862032c5838af70ece0e148a040cb8862032c5778399156e11d41e58a128733032c1cb82db15e5032e218867107261d9c15d8ab904a2455c06543938b32079c1cb82db0ece36dc8a086090d2a198c332875b0b0e178c294912686ff1654a1141758e9a1d3c30486950cc605d21bdc1b125b50d761ca868f0c061d42197c29707420cba01bc767267a02841d78b11072a16643b3874f05821d348b2912723ba151433f822f06ee127c05082a501b61c3430b835d088a3884709920b0f821f3419e803706d7428c701435d921618e43ad40cb86ba03340658ab686bb28340698a128697079c1c98094842748cc109872486870b041a1434587563f349918c5681fb02e407e40f9874a1d8c931835a80c31c7409480f900c10cde30692c0859f1f7c7ce42a39e3632920a5d23306321a244ec82490df61c4430186110dea0b3c0a588728427040c35092ff24660eac0f486fb0e0627641c182a32502084a19ac3870667131c6d44317872e16843b286a90bbe13a43a78fa90df603e431586370de612ec0a48f08860b0e9431343018b761d9424386830e9d0af63b2829e84274a2c10942ab801e00b214fc5a90bcd09b6091830f04ae0c12124c76513b216ec91981030c62036a115c4e3014d06f619483a52232036c390825f1e8106de3208e9082bb0a74189408f81d60c541198efb07720a6410a808f04ba44c2098c45b1035045e14982aa816f030c238811681332e345bf939716c50246119809903e60d0a02fc11f04da081a02ac5611cd5014e08e809102b9003e02f80b700be014c0048af7070e287400785a906022cec2698da900a9014e02f80b70602014c02f800f02622afc8828ad30b4a0e749ea85b1020a21043f8936315ee092459041318602014c02f800f071236a4569811f20922c82058c4cd0b65026e1c3838916e9015602a8ad280a7017c00782bd00a50156921929320261aec09880b126fa06dc0de85390a6214dc27d846708d20054122809b00aa0c94182409b87a6026c3268454829f0e1c531405f801e085c02f800f25262b4202fc30100be08ac004800f0b4a16342d485b1062e46e4784828101fa02ec35d937c80bf0c0419985a50b1a003c2d888410fe2053c19b805f061e0e749b18adc80bf0cd42c693d5020a1aec2d083a91ba60c0c02f871f06fa0a7c06d824680bf0e5c1d4805f1ba50cde199858d0b4a16c442087f11dba2bc219ac58d0b4a16c442087f122d63b7455b4333801e130426382bd16650c6e1c38f20862f21043f88edd14260f2455b43138742) (ReplayFast.packedGroup 6 0x56a108c45b077e237a0eed331062a08cc1ca874f0e9648b491c857f0e1a4bdc3b0875f0c62006a0ebcd5726620ca41ca82a504660c547099079067e1c3490a8e4524161f043e681d706f2365412f903d0c560a1a0ebc315072a0b34165867b01ce185c12f8f4b06d638820e5c47b08f238ec1158e52832319fc34781cd240606720c3c5a104461c84133903c80d70de41be835080730c64344877b013a072c6cb401780d600e400b415781de1a4c0ab4039833e00e2035c59d007203bc34987e0807300e40c38391261601aa0b0c765008a0e4408180610d4a084a07bc6a901ed057e27b816080d7057c035418782be331a040c49901021d7a035c06b19dd057e757803882af16743f0413f82b6057c04e831e81a716740c6826b01a650ea01cc03903ae343c103803919f600e409f8c291dd62d1a09fc039168e00e464b8cc307364e8401c813f24be345c2d383290722075c68783a5192e330c149839b1dae08fc19d413f99c600e601c81d71912081c01c8c7b0072075c644823b15fa318c1cd8bbb1dd62f8c1e18c9318e2169c1c883ad0fd23b5c11f9274826717d487041218b3a0ca4069943b048e09ac0c640d387220ea4387813e8073005c103801701a6013406980170242366c01c8bfe8243013458d40d38072005c11d81330242034c2ce839117763bac5ad8bf1184a3084149859309fe152421c87eb0f5e1f6441081f503ee05e40618f8120f21c1c114850f26fe0efc336849d0b0a11948334121802e16740998039161a2b641d584390fda1dfc0ab81e908c2048410884dd0b0e1afc7f3415783d20e442ce906708ca161c1c892850b3a048426e90711d121a5c3a986b502a2158c1118ec3230104ce01c93c117fd04760b3817d000500e600b82070071046608c867d0d1a04cc122870d0b9104662ce943b0d66076438786b704a903760bd8346807300e400b8157198e01361c8859d08c213740b781870232047406e801510ce125c828804b0cfa01341dc82450eb61d8c39f940682df167423084dd1fda3e940c38e8907f2037424d9051049e091428092030b0d055e01c80170b3a314c0ab86af0d6a0ee4346822282af0e749b187e90fbe314c34b8723163606cc651829305be09341ab413f8e1a0a6c0ab8f411176099406d4039802e05bc01c8cc7073a4d8c1c8839d0b3a1fa409f810508c213747f6832b02a20d0209fced724ea33da01cc16f002e08ec5dd83a503220e4419482d526be1c3401c8157053622ec1a98265003500e616a839d007206649b187e91dae0bda01cc2d5072241e4114832926be0e941ce859d264a42dc390850904d604a423190b905220e049b180390fd604fc0ee87d90abe0ab406192b885ef082408284dd02a23fb209fc7eb0fb21fa476b832907220e742ce8b43161a49d423084dd027e041425b81171fda3a2431982228323005c10381908537167428488bb0251081e09182068323005c0c88199073a4d8c36b8cde83230e941ce8cdf19460644149837105364d8c082833b0fd106461ce8191020a0d0a14dc46109ba12dc744846106ea0dc41d2859d06a20d54437826b079e07820b7c16f04762eec0bc839d174633cc2c98efd03e905be11d816f002d09b61d2859d03064c9485b86390e3a142413585050446118c763426b8cfa1a34094416f82f20e742ce8bbb08c209ac1ba858702de4d8c2ce846106ea161c1b884dd074a1fa43f58ed70f5e09b4107820d020a066425b829b0ebe0d6c3a2807901ba219a14dc71d0a0909ae1ce8bbb04d64d8a09fc74d0e9e182409f426b82f21fa43f58ed70f5e09b4107826b020a081a136c5670b4e07d45df426b841e08fe10681050332064626e8461074a16747f684b70a121a2c1ab835500f20cc406e84dd20a2064211dc397244a005a11ac68d03b1081e35d835e83af11ac00b4049872e16848a380488397496414d870d0c8d04961bb837d065a2442035c017263601ac00b40f78eca13a47d49071206a12ec31b812480d73abc6578eaf062e01ac63d40618eca0182035d3ef1745018603580f6808b16ec3b281cb0e42018200bc017008a4f0460d4045802e01146778cd701a2313a022c017008a33bc1368c4e808b005c6778017191200dc76e87e90fd601145da8c4f0f5e3b5c1c3839d006e027466b925f1a16341c2d38593041a51240fa405f86160a5c02f41b1823a00520d4c12309c636aa044c5950111068e12e825f062a0e54119832922320cf43868183046905561ca8297059a3c0c1d4812b047e246c35b86b1105215fc111411f86520e54390812901b60bda05ac29b04d5017e10388a9074e047c0d181a900be02d4063408786524dc200bc0172272021a069d3c11815021e9e0803701a6021c95181551885058e271809f0ab60fb40b181b10e3e0eda0b1c4e3013e156c1f68fef06f505561c483ad0fd61ebc80f817906fe030c09d8cc681a30e940aa4087810e328c1d183991875021e1cd808707120e541d687eb0f5e407c0bc8c3f01a23e040e6872102a2493c06d4087874a0e2418a809d075a1fac3d7837f203e030c0bc93c502c6075c3b184e3069e1c8404340d3a22e034c5d141598ab60fb40f88457036218141da4155862a189c1cc8d5a81a7445c069813f26622e5a069d117172e0e645b540d1874a3d0485b823b0ec5005e01b8017192e)) (q (ReplayFast.packedGroup 6 0x2c0a081c1bb001e2c2c5668b0f160e168c92688410fe2040c5818adf011e0e640eb41bb844a021456691e3157106de1c3858b1f4d06c676e8b6e82073b7457740779dba3172021c05700ee010c00482bc8087089408187650d523ea414f80431cd5040e5668a1515de0c6c583407783620c8c02b80770326040c00485a912ee06dc5838acd142a13248b58ab922c61ae45848339020106de11982a508d61a4c2b18e631c1617e410e87c510a619dc32e865f03b206f47328633038e1d4c1dd8e48836301dc2d48009051101de03b85a90642145414441038a2a040a03bc02d064201dc7138b0f09a6285203bc00f0b52060c71484d700ed06b62c58b848307135c2b24161864205362d4828880af4f0402b41039612151c585403d807a4432060c39b077902f62a68551177102c62a780b080af02f402b8103017a015c53880c118b6064c2a6800903d2163c1c4923b106e1ebc90e942303923272060c0bd00ae0304081c43316fd030605e805714e2163c3ed8c99160232948d384d3020a213202bc0bd03d203041d5810300ae29cc3138a5280af29848bd8a2d0fb629fc15d8a77029a00b42d1854d077a3bac02b414d8b3a07a4230858722f650440d6925f044214040b080570491040e05e8a15018302f40608193001207a4081917b075605345b08627170105362a6858f247620dc3d7884f2846030c1d88ca90c4e30da081c0c1029a030400487db10e606c40828b07161e16fc55c40c1872203048bd810316de0e240c1802d0a9a48ec41b8c2b18ba1ebc1949265234e487498c92811f36317c2e986672695060e92f8c5c820745ec3ed832102063bac5c041038756163c8d187af106e49a40169077035a497c08140c18fb60c841d585a915de060c58784d30d822c1c060856327963a3c26b8275036e2c120dac23b0fdd060e55c8873020a3a9c2698b0e829b2b7c0dd8b028207053441f93b3186902f608180bd08660e6ca088a2f07121f6c54683ad0fd21fbc3ef87e724d200b40c9887314c604149f78f9d150e2a1434b855101e616cc2668a82820702f4219839b0206060c00483950326168c2a683bd036a2e442c684c924d23ccc41a883b06c21f7c3ce8b63171a06ac8d3810505c60b740a08697049a030c93e85d900d61c840e692b5003608dc16941b583d20ecc1d8864317320eac06180e309a606d497c919c830708ac5b884390fde1f9c5c98551119a060a115c58f07121ed41158eab0fde1f9c466855118d9040e1cd81030326168c2a683bd1575060e3ed8b9882072aec4898af0817b02f40818183001245ec1cd8131001200b42d181e9077a28a41d586271461060e8bd839b0306051c2d18d9b005909261c483ad0fd61fbc3d787e7284616cc06184bf011508860f48feb05cd060e8bd839b0a9a15440168a69146e4f0c551816187224a142a281ad27ba11f43a980f2828f50441de8f33070e28aa098c54d0059040e21980bd0736058408180090326418c2d183bd1419040e2d481e906420eac74b8289001e1674230876f270d02f605e822122f6064c2d18009073607a41248183282e0eac2a683bd1e6605ac1b28363028e189c5cf84ff0262040a0a3c26916c9040e1d581010656051c3a081510205060e1c881e90b3a3c04292846107621c341d58587065614141c182c303060ae42f24221817a0e6c2198220848f168c5718b23020213fc896832a8443064c2d18009072207a42d481b104420a241d583230466189c1a242218b52158c9e58289077a09cc2648abe836307a42ce8f0108c2217c7e640bd817a08848bd839b282e1f6c123816b036215442d9883510821f7c3f884391d560d845b9832925f506c6a0b8bb116ee1b040d8424787121ed423a8eab190a322c3f785510901088605e917b07220e6c0f48461270208842b5856d0b1e162c5de8b7709a60e1c14984390fd21fbc3f187e707560c9c88688cd070600b4890887309ae0be496d4221817a45ec9c0859d07224a141108247119a21043f884391d560e245b981ab24be469c1368da720f209ac950869e848f15142a685550aa200b40d6847d0ea603cc89087b518fd08861d58461073606c42a8822116fa0e241de8eab0b461fac3f7802d0f5e1f9c0d69077284616cc0a680c3097e133c24b83d1190508861d5839b03d20e1c14987b508723ccc3f487ef0ae615d42d187e70fc600b42d9832710e612fc2678383056a2eba0d8cc910f6a2ef209cc03d0b6502f60d8839b027202f400785a90ac600b42a685a3072207a49348f33106e0d941b1838710422bdc57c84ff103602dc0b08af306420ca48338dc9271203f209cc1b1073616a418e8321018200b42d193cb0ac60eac09c858b044210e457c4221863a1fbc3f388cd168104e6799838715fe134c74784d704ea06dc57a40c1863a0c8459f85a905e2030409c82310aca0eac275919901c235520d8c39b0362003c01685a30a9a0ef455f8ab70b1a0fba0d8c5a903620a7c1108288836346ac0d8843915e506c60f4859d08c2161c1cd87e90fbe07a40b08fcd10e60c847e28537020a38a493e81b1051908fe2a683bc80ab16a439e805484771f9c0d3422b8b1e11d41c487b518d63aac63987eb0f5e10fca1142138b1e0e24209410184660e3419e911902f21c1c08041b18d2e3e720d2c1a52285056e26e91330362) (ReplayFast.packedGroup 6 0x2d44369838919fe0eb40bc87eb0fde1ebc3f38091284616cc06184c702c6086206ec1570137026c5f28b5d27de013460e409b81ae0e44026809b0aa22f7c5ab93ef182d026e04d925f01b9026e369839b0fd21fac3f788210fce16cc2d784bf098e15bc2b9857517ba2d5404d8219182e0a4c67f855b013e07c43f18179077e184c19392ad0a1d037621c8bd881af013400740c581ae031491f8aeb011e2c9206bc0dd01ae45ec9e5839f0b4a2cf4077c58b1e660e1c57d40dd81ae45ec56b40c5a47e031206bd17b018b0214007402780ae010c06b802d00120c84062925f004e03d406e8aa90202156c7148551146e2a8c53489e115590376a0b839f0b4a03bc06e40f5873e169400483211a62167407a84bf0202051c9ee8461202e0fb42c39353032903d61cf85a5001203bca0880dc81df169497285cf1dae163c2c587e91dba2dda013c009004e00240778a4b14a238a426685f681df134c5f28c2316ba162c3da402781ea009c5ef891316ad031602b804301ae00b406280fb03120e3c00485a103fe030c96c80ef073e16940048eff283a497c06e40fb805a0e3c0c4859f040a030c00480fb0202040c5348aad04a213343368a9d01e6054420d4103873e1694004858b0aa23ccc1c38a6f099a16940048f33232a0e1c082901714cd04062d292e509a63b5c3f488351dba402c64840fb871e06242cf820501860e7c2d280091dfe497c06e858b1525037679f838714c9031602b804301ae00b40628189071e00242d081ff01864b6406e80ef897e2aa42ad83ed01f605d206ec0090202002406e8bdf0b96305a062c0570086035c016838f0312167c10280c301de12fc0818a51099a291c24880c4820712fc00484d317ca1184248921b073610e47d286970fd2041416740ef801203ba080cbe51846154409c40f5949604e451f40efa4be301c06ed25f004f15442d98841004e2f6206bc02d00120c8415580dd01de0e7c06b80f502022ef41e48aac82030404269941081eb0aac2d48e2701ea060c2c78f911c51035e077839f0b4a00b400480d70ede051a06bc58b01ad04062d4810081df0aac2d4802d00120c849ed8e290306389c50784d315b50376016800901ba169407781030b162ab44e78c9082070024512839f0b4a4b94a258ed727420a32077c02d00120c8478480c301ba03bc08184d3143d03be15585a91c4e3bfc077410381ba0e7c2d4802d00120aac190858b01ea0406269876f1c52471c1e6856481eb0aac2d485cf1c4e03be3b781831c5103762d4802d00120aac2ce8fa3044e3c24061832127b638a42b2818307ea389c56d80c58012134c51f825108c203cc9b2866d0d5e0762021c03901ba031488b8b7f00ae2f9c09a8993193e1694021900a81bb00e402b8be7073a03745bf85a5047e00e406e8b7f18b6015c5f38993193e0e742c785a50aa2402c8ca9193106e016c3d7807681bb00e462d838700ae2f9c1ce80c50b4a459c64f94210841031601c8a71018a316c02b8be707922dfc0c9854d073a00242d281e5132616a47698c9d0b1a13248ca919324d20424083819b106e20ec64c879d0d5a0e94652841306ca327c35688210b4213fc3ba80b7028a00a428383fd0c8205fc27d855f1d6d00a61e280290a21031602b803917ce169476e87ef0fce402c64f40af813a44c2021c58f073a169441a88371dae1ebc765820f1d9a0474a11403f8542036a01cc03f007201840574039807e015c06e8043007245ec0624039808616942d788370f5e0e44022930b22f606ec0778039186903be5c08241195103760228be8818b163c0d640778716513c06281f5005e037201fc077007e02be2a685e8807f015c0218077015e1694021917b007e2e2c1ce83bc807f010c07a917b072216941ce80ef007e16bc41b87af020606c48bd83bd020106d608f90b682032e0c5c08b61098e0ca40808b8483632e1c61c8ecd046605e483c8cac81df040c34980ef28fa0e748bd85a5077a2d82081c5a522f60e7408183bd036206d45c24103877a2e1a07ac5a5008603d453f83c91716040c2d788410fe205b476e8329187a17ac63241038b1632fa07ac02d008603d4016917b020606ec19481c7079229e453b8a53098e040207ac39d0b4a03d408181bb06520ef40e3ca2d170a134c0808b6083772e041e48a7282070e742d283bd028e21dc0d840f5a0f6010a05cc3290722079c0c481ff20ce0cf49c480b905b102be5f98bef0722168c2a680af22f62d340f1858f071248ec41b88410f5e1f6441087f11d9a508c0bc80c3178e2fa47c0813b0e0e2f5483c8bed26c60aec11484ff06ce0da45f582af0a1e206c2ce8210815f15342d1839117e6290408188cd106e21045f48bc70fb21fc41948bed02022f541c3936323420d9c5a6818903fe454483c40778086015c0dd804301ea01dc3ae917b0aa207242638cb480ef010c92f80f5038e1694a1085af10821fc441b87af015e01da0e0c4f5226902be8bd8c351702024604e80af062a0244898925903ba1c340e041d78782109c1f08641269e1b2c3368697016a4c348c7871f0445071e2d294210b5e21043f8800900ed03d60e3925f01e907262a8916b1709071e92f8cb1009a497c539925f0012134c2d988410fe201da0ddd25f17d1010e0218b00820729042698bf28087015c0218103008a)))) (q (q (q (ReplayFast.packedGroup 6 0x22428a8057019e505404280890b46030401c40cf810a02242a68085011200e41cf85a3077902462a6944a802b0e3c19488db01ae1a147e88014810b00fc8bd80cf042e02445ef802f01de2f849348835104e2f640428bc481df085c01f925f17b1033e0678091007e03ec92f80ee81f7153436f40cf8b4a02448f18b771d4220d44138b5f019e2de40428b72819f00fc92f8b7281234c6c10b80cf005e02445ab821701f62d649348835104e2d440428b4881f700fc92f8b508123085c06780fb282a024415d8119279d03ee10b80cf005e00fc07d925f0242040493485b3184e131c60c4101906a20dc41387af24a6306460b8085179903ee60682bb180a046404191a1040e2912067d31b0b4a033c1ce80fb177a4d8c3f787e7249a2ec40908b9e81f7162c07ac5510285033e01f83c901f603d408080cf0a9a344c92f8cf4819f0f241ce858f0b4a0b5c9b182bb19fe1fa43f58ed70f5e3b2c107944f02ce033c001820713cd040655681310576046455140fb8aa203d61c590bc810b0ca40c680852491026e2d985af09a6026a077c55118ed03ae13e93e917b9037619486850316035e0f6815c81ab40aca06404f8b16069c27f9026807f00fc02791390055013e015803f052e013c779857f0b0a1aec80981910cd61c84111404f80560ea4844804e81a700046fe851f1c8d013e01f8193009e00ac3c585a315a20e7455e8a1904262ca201fc03f263600aa042c1990a39020e2d18207005900fe1c88085001e00ac01f83a10652020c0f391b922c60c4c7b7829f030a0a7400a81870e7e0cdc34a408381a60214007803f005616a49e585631a7e0ca41c88f3106260b94a0089250e1e020a069c085001e053201fc085009e003c9e580d315a200fc06e40d3801e2b5c59e85a50a6603ba062c38b26ae513a042c02b040e0212047c5d10ba608d2042c02b011e031404293ca818b16a4047802b0752118435d9013018a0e442ce811901a622ec2b1832b252234fc1c181e105d24c0a062c325011f00ac06293cb011e08c2062c02b0d7616a41448e2901e61592047c6bb01e50216118901705ea03ca041c39121c5014e1858297071a475a027c217005500fe2c68b20805702240158515057900ae02b8043011200ac01f839b0b520e342d185150ac64f2c04282891a7e0ef419483a505860acc04186271b760adc92d8e630762072c55f403f8b420e3401f804f1682162c0d3854709fe512c41b8a25104205b476980eb0a160ca459d829902f2085428985110e0e0f0420d833f16660b042718052809f00fc76981e50b42079c2d185152796031459a80f50b1a00d441a8fa7143e0d94027808f15d1031628a93cb073e07941c6858b034e464c7d3883503320d940278329074a4bdc0da404f8a2a2c842638246807f079c564830515a100ae02b803f07220224021804f073e021406a8321063e04d41d283290a2a16a49e585631a7e419c015819902a63d2c9af907904fe09c41a9871302524d24334866724ba2d02015cdff264a09c413b82791c163604730802b02664732042c5150b464f2c0608abc809f015c044804f008500fe02b80890a2a0584021804f073e079c1c880d7063e4f2c0429067007e500481e81990e2615a48c9403f86520e44138825d04be0cfc19e803f0429021604280c481eb2d049268b3481bb168c2d788410fe23b7457940d78112035628a814c818b05b45908af3098e00f2027c5a30a2a4f2c5658ad50736013a048c55118450226048802d000a010c02b8089018a03540cf858d01ae03dc64681050dcd035e8bd85a5073616341c393ef017a3cca06ac02d22f62d649f7819f17c1031601680c515864fbc0cf8afa818b0c5c01640898122022402b8c19018a2ecc1c486a31a0a03462a88fa6818b45ec59b40758b3e03540768074812301840024089a7020012026c55117bd012e79983bd059100be2c7858b16ad009e1cf85a507790016021802700ae0314044804b073e169402680bd0b1e0e2467f83ad0fd21fac76b87af041e3b2ca11810f0222059c017855113f60012026c39f0b4a0ef45dc85a5073e0ef42c58fa7070e2de45b480d11741012e04480570086009c062809101ae03d4026800f0a8a15442aa8d091a064fbc1f684e3013e324422b84510c0a0f7c023804b01b903d62a88bbc81af0e7c2d280d7001e505c8ca91930b5e04140878111033220dc42082430f5e1fc407a94231d9a00bc0b381a10f4a122492f89da81eb10e45be8b6d062a08cc04e912f03820a3a06bc16f020a465404dc58f0b162ef2048c043073e1694026800f013602441c4916b075a131c26687e91dae083c76581050332090c67e40918a8a003c89083ed09c6027c22b84510c0a1544a0b839f01222ec204dd417073e16941de91951f4e464c2d78105070e066441d880d0efe003c121925f173e003c92f8b9b173a2dcc32084cd03ad02462638425020a0ee40bb408980ae010c01380c501122d64613858f07120e6c67f83ad02f21fac3d79423018650541c8839b075a1fbc3f387eb10421f6479985b30ade12fc2638c190b3a11843f084970656307c34983bf17c2143c08b93b48113015c0218027018a035c044925f1819022604d839b01ae024402685510aaa2d5c60b8c1119fe02240bc80c301bb04ec0b1409181360e6c06b80dd24be) (ReplayFast.packedGroup 6 0x465463781051dee1c1c8c1841b0eca19b463984c708fe138c1f882c480eb00f46354073807a31b40528c6880c303cc00cc075003201cc01e831b0b1a0e1c19985a5151a031c3f787e70101006603980750006018401e83970b42290c06686c1180201dc98d87650fd600640214073800601d4039803d016202b42c68387019633342aa8fa68197163407a40b18006458c7848073018605e403a8061007a02b45fd80a517ed02b68b18f09237203640c0861a814b163426083c10a9e029441b85ab0ae215bc17640a5902220842bb407580ea00f4017838719a6162c0684075805e018401e8bf880e701d41c3802f000600f421d80a50b1a0ccc056802d19c201cc7d340ad814a163403a8387015715347d340a580ea00bc01e8cd5005e0e742d28387007a1534799808d8b16334a03ac061007a2ff401e8061000600bc5fc94150da6168c2d78837108220843f88061007a16841cb807500ef10e452180430d8230041808bf480eb10e47849163057e05e45fd8043014e0f040658bf680e7151403985510aaa3402039cf0922c60afc04684f708a2116403980ab020101362a688cc805f01d4017800300c201dc05280eb014a2f7c0d3802d009a23342d98be5099e02b45ed40a58b3e079c41a8ed701f616941ce8f99041e0414230886d00861aec80993cd0e021b0c7f5852281071184885407780ea00bc03b407580ea16941ce80831dba1fa476b820f020a3b2c0cc87ef0fce0e1c979802f000602942a2854d005a167c1cb84910a82142417940a58b3e079c4668ea10b6612fc0528cbf0d7641c4436408380ea00bc01e81190b4a02068058a8680eb00bc0018061007a290c1cb859f03ce01d4269930b180101d65fd83870aa216cc42087f11d562fd45e480432526236c265402f800648941b98a0703024e7c07684dd2266056c12980748007000c01780830792020403b40038106169400181051171020e030803d17ae018401780810106163c08b80b10f5e1fac06340b19d5a5012041c061007a2f5c0408061010600bc2c7803d01de02c2041c08301e7018407d40ef81de1faa041c2d72636020a077c7af1d5a290a041c061010200bc01e80831485020600180810b4a04141ce820f1dae1fa409180b11dae20d4075c5a5017b00f48058c6c816310e402140818102000c0918061005e00f45eb8bf927de010a040c003016200f427986870eca16ec9858e3106de46a404081491c6902c6017800300c200f45eb8123020a163c030803d1802010c1cd829308721fa43f787df0fce49a41718bfd0d2e03cc5fd80b117ed00be07785a5000604141ce820f1dae1fa401e830c800700bc05e800301ee040c1e4806101d603fc3b28dc68207000c03080bd0792042407bc0bd00060294030803d01ee0f2407dc03d17ad03de1e4858f0f6a020e6008bf5008609649498082800700bc01e8a6301ee00bc00180bd007a040c54240f7805e00f45318003005e02f401e8a8d05762a12001c02f000601de01e8a62800700bc05e80770712163c01e916b1f4e12fc0018a8680ef00bc03b40bd80c200bc01e80bd01fe03dc07d810716e216941c392f31e424c6c5c1410782d6041c1c394171b51041e01e8b7081f72d545a580eb0992371c6d98db90d821ba45ae40f7805e00f451740bd805e00f405e80ef16e216941c38edd25e61fbc3f380f70a9a00b480b912081ef02942d988cd097e2e2c35d8fec81df018401e8b4e817b0184017803d2822053c51385a5073a029451e81471b5212fc2668fa514660fb405e407780c200f4521402f81ee00bc0838077282e03bc1c4803d01f631ac1998c7281f7169401e81190b5e16c407d855119b903ee76e82bb099a1fa46698ccb1dae151c765824b19a903bea0b803d17322e4419a8b7080ef041c01780ef023a01dc0b780fa80ef041c07783890b1e3b743f5916b0f5e12fc0fb80c3040e04fa001c54f0a8e163c1ce85a51dba000c3f487eb05263b5c3ef87af1d96083c02d8fed0d2e0b7c10f807680070e242c7839d0b4a3b743f487eb19fe3b5c3d7817b02fa3b2c10781f7000626dc80b89be823b0e242c7839d0b4a464c2d78199106e1ebc81881f481df03bc0b780bc82330e7484640ef80c203ba083c0f7020e045e0308109807a30045eb8bf905762d3a083c061020e00f45fd85470a9e2ff480b8bf6820f018401e80ef040e010c06085a302de2ff2063c439018d00be07b802e82074fbc063d31b008500be01785a5073a1514063402f805e1514030803d180203bc5eb82bb17f1040604f815e805f1514017839d0b4a031e03083bd01dd00be030803d169e2fec0178bd7018e029460040c7818e069c0588bfd0ab62fda063c83710821ebc3f894230872030c02180c7179103be01e8b9316e206dc5a740cf83560712042c72322e9018610b8056809701842af403d810a02242d1851500ae00e401f803d282a45ec017839b009500f606780850112168c01c803f073e45ec077858b282e2ddc01e808f087212fc5cf87e91dae083c106810503323a241d28129216d03be04280890a2a033c01f917b017a00e42d185af10821fc421c808501121454067803f22f602f42d185af106a209c3ef8039073e471c0829193033207945b98b7709fe0e94a0090b7049a3e9c389836106ca148416f881b07c21a5c14140cf810a)) (q (ReplayFast.packedGroup 6 0x4adc5a78bf90bfa004201ac02714aa4e3c5404029804e003c01682d7005200ae1e486bb013100a61ce85a3047e28ba013c00315e2285c3608b14804b10cc006834b072e079c007802d00f615340128a4309a6016a012c00f232a041400cd0130d76017a006c019000a009c2d28019000a00ac00680430736055c58b8af10b1611ba00cc019004e000c0c985a30012010c1cd8057004a00a43498f01011e3b4c3869415077a018c5a84029804a006401380030326010c02b802900b2443442087f11d5600d41c48081017205b201ac0030326168c004839b042600d45a48b51012a06f201ac0b9031207fc06f80c303fa20ec3ce814500fa2f2c2ff85eb04660ddc4ff870d02a2098439287628053009400c80270006064c2d1804300ae2924528858d00720e2451380b91489009600c80270006064c2d1800900860e6c02b8a431262300410984d30a9a2d3c88681e70b4220dc41d88411da62fd4410879d0fe22fe41d28eab0b1a2fec1b2836309fe206c22d80b708be161c0a08145021600a4012841b0cda07348fe8ddc804b1c1c7a8804f0a0a0f040b285068033010c01a8025003100d62d2803d00062bc44e78a16804b010c029858f006a00947698b98806b064c2d2808d2822153404e809a804b064c2d2839b004a00d2029c6930326010c1cd809f01221534a25919303322a6405a805281230244546409f9e021a4c00485a5073623c401a808d011e1c3409883bd1462018e05a819c806b064c2a68ed3077a28ba00cc01900c6015c021808903265074012cf9909a63b5c41a910c8033015c0218089032616941cd9269106a3b5c962820d03320064546803515310066021839b0b4a20d476b820f021e015c0448193041a066c0cc92c510821fc441d877f101a20dc41083ad0712027c0158019006a28c200cc39b0b4a20d476b820f021e064c106819b258a20ec4068837104202e43bb8a911526222c26384ff004a295c00c87070bfd027e1cd83ad071202240c98887150a00bc263854d150e13fc01280190e0e1ccc131409d8f6e3e6204ac67f01690236769803c80ef404c38e87210d760e5c0f387a3012a01dc0e693970e5e04a402f813d0c2203c492d405b872e079c04a90130d761e4c02f401d834a0a9c0d791888033013c1e284ff0b1a49a441c877d106a209c76b84c70a9a0e7c14a92751d1a016c08784ed1012006438a87170039003e00780090005022601e800315e22c545678861142d02065db8a3d171617ec5ae407b8b1a023202fc05f04dd0196317835680b3134c2648c1c80ab081c006401b800a0af2006c01b00b20e74002803f162a163402a8b1d098e0cd42128af1020a0034588401b800a00fc0078b19000a00fc02c801b00aa2c5458e8af10b1a0cd202ac005001e0af200dc059073a001401f85a50036010c58a88c3163a1634263924d084a45ac41a88371076043c0888abb1dae0a54410877f0b423b2c31f850b033605e458b8ef7014e1c2400e401b800a003c3b283190036015202cd3c1000a00fc5674039898e0f1a013c02b00ae2b3a008cbf9249a3002002c003000a004418581a88023010c01c839f0b4a0044013823f0111014e1d281b4804f00e402180530022000c013855102ae334c8068cdc8073001427180430006016404f806506320c5401c808902b22ff2032c00500a6138c021800300b200e40448bfd1802156c5fd85511d1e131c0ab8bf880730e6c0748010803713dc00d4005800644e40298005007200440018065011233448b584c702ae332a032c0110712163c055400580ca00e4008800300b2010c5fb839b01d20012032c039000616a40a58c110aa201945fb4039800644e4029807b000a00e4008854b10821fc44f2801080f701ec008858f0aaa4ff203dc053278215540088389008630041cd84cd017d019618c804b1c51014e0cf800280370e5434485bb0eca1d2c37886f50c061a9432780db0036065c37d83790ebd0046001819f0006445c032839d00222e640018157176e163402980890a9a464c3638199006b0e9405290b6802301941ce85a5000602b42c684c7249a4f5441a88371076041476b8821101a1dfc106819900b60204021810f00f62e345b18315013a2e4c2a88035172a00446298435171d00d60cd88f7026a13fc0128b8f09c6362c01483ae804b19041e08025005200d203dc0650b4a02b492680810086163426383c706ca0d841ce88351dae08340cc87df27aa041400181e5011201ec19480a501f101ee3ef8b65062a02740579259173e093427a862f09fe01ec32887e50d2e116c8fd40ad8006055c5c88053011215345ce8329074a505c459819906aa02960e680b5023d01960018059169e000c5a480af03462d42029c00306160ea4029812b02aa019434781252595020689c8002809f151c02740298b2200a203dc39b05bd00962a9802480a7039c029407783d60cba03ac1e900f501ce0218ca2804b130c0124061871a049a02fc37d0699016602f8056806b0164214402f945e2d3c01a8b9080331ce480d93c6800700bc2c6800300c2169400c803d14c6132401a85b127aa010c41a81051dae3b2c0cc8c2d003200f463386bb04ae09bc924402f803200bc03a4003805e0064030800300ea16348b18f09057e030c0bc85a5007a02f46368073106e154405688111042) (ReplayFast.packedGroup 6 0x440018005002600fa002d25f001e00b4002803c800700441d283890072000c38e87230e4200b400c8329001e014c1ce85a700c60eb43f484611dae49d4106810503320d4412e859d04d6023c0ec824f0d863b1a00cc02d00220034010805500c20e742d392f300e60eb43f48ed724ea083408281990031000e8098039071200441d280030096497c00790b7005a014c0cc85a72201012e01c8003071200440068073075a1fa43f58ed70fbe1ebc02a810d0b3a012c6938dd706421a4c7809275041e082401685670332020c0df85872846183c061930480970e943b18697096612ac170824d27e20d5c04581af1f1900e67758010805700e4007804c805300a46008b1d1dd63322014c029005633847a18cc88057169c00a8a8d00562e6402580690f721ebc4278cd91f7e00ac5cc87b90f5e213c66c84d9009501a600a8a8d25ca0a8a001c003258d00de001803680c7000c52f406180060db202fc00314f9016e0018ab280b3000c5534057800633a202ac00317fd014e0018a4e809f000c66b404d80062c6a025c00319c501260018a6c8087000c5d6403f80062e5a01ec003147500e60018a22806b000c687402f80062a7a015cb1d0006338c2cd802b19c2001401491148057000c671859b0ab21704014c0030ece338a013c59b1dde0022011c06d07f5005e00180168003145c4578000802b000c1e5801680130024009c01500260014016916303aa073c01a84f900461b64015841a804713e4014802e802700540098005005a079c2d08f0909f2008c01c91832352434c01382028073008c00a84f91e12004c002802d20aa00e420d86d90406399c6cd85db1ba6123201cc01509f2001401687110a021bec01c803d022614fa01ec01509f2008c8d482030dc641540098f09072e1684140924b017612e201cc015004646a410186e50dc613e438886fb0cae1cfc8dc83dd22c6060400980491e12001401681d1050a00f4245807901a9008e00a84f9072e1684002802d0ab600e48c191a921a6008a01cc005005a005427c80130eca00e420d8005005a156c8b1818123723c240ef861b0226070c05d86cf26f900e62ad90d30e22091436e401f8366045200ad163000a00b400a91832282182400f81d5039e00aa00fc005005a004c00a91832282182486980391e1216840f3801f004f3a8c4b78281017601ba00fc00302d204dc1b69161003d00560019163002a073c0ea8013000a00b43b28021004e331a00ac03922c606040098014807b3c241cb85a103ce0a0492580bb23090056024839703ce1d94010828b002a0c8479882eb04ae0bbc0f9402380461b743884039800a00b42ad9163030246e4784861b017603840fd843b0042028c0ef853508a900d627c9183072e1684002802d03ce46a48698023232e442a00fc01f153d00be1018e67025900ae38885010df614fa014c0a30371009e391808506423752010c003187d00760018cce802b0a14117828e802700240018013000a00b49498cc68027000c66380030d5a458c0c08f09054e1684002802d0e460e94366801d06ba31241918e2a801b000c5454005802645a4002800d002200540434005802645a41c7800d052e001400840138012004a00cc3a104ae45d40358753060d004e006931b00062a2c006851508662ffc2d3801318e20084663401380060ea41cb85a119c6079c1c38edd1db61fac08287d920261aec00c838305220ac466b886d2292004c36140258d560ea41888257058e4fc417f8721053a17c437c4021a63601da006c00d003745a4004400d80060034039800f14f90036219800d000645ec66d400f80060082006c011001e079c006838f03120ca4833907920f64dc48a7823901f900360018c7115162ffc1c3800c801f003c008c0110006008454b40118006331a007ced30d5a000c27f80b91516338c5ff8cd70a9204340f285a725e64b142c883650f721ef441087750f3a02dc914400d8b4e4bca004c7672306450430485a103ce45948d490d30e2201a47a884a30eb500160f383128007002401e803f000a064c00185a90a9a1d9473581f9009500260018009270a015a004c009000a000c038801a8013002498d80028013010c00187650012428404440098326168c00186ad0eca0394292931b0a9a162402180c1005d000e0068003007a4adc001803d007e002400683a90256003c00286c7181a0f2454c4009801a000c01e92b7000600f401f800d075204ac00780050326168c0048f1b20261aec0088105043604f40fe8025004e49a40269410804f20d476b927317950096184806080230a5c1c683071e4a18e49a18585086d003e1c680d701ba0ca483c86850479000e0068055001a003c01280290006004455d83c9004d00a6006800f004a0e543498029005600d401c8ae1271e2c4201ccf0100ea1bfc0678fcc806b2f249c78bf480570b5c0154029852e064c517941124d220dc3d794230186295418482d0804b003400782a900062c74006800f0552000c00884d3004a009e9b78ace804b0e5c0f3859d0b4a0e7478482010186236408290130d76118443680251fd614a47c782f2804b079c2ce9013229621b2008c003142d003e006800f005a168c0088cd9151a2c742c684c9000616c441b87af0a9a213c02d8b988023003c01685a3001a009c0128029006a))) (q (q (ReplayFast.packedGroup 5 0x16e400140598b6e000a02bc5970005007691580028027170c00140118026004400e401b80a21942008c01b0026004202ac05100860194328404380a2399a00eca91003a2a1201fc05120a9004e01f8043002500ae71c8d7f0056391a029cd7b006238da028c0030c02180c3b39064809700a42de8026801b012c0068d7b0072360a006c0211c7a00f4006404586b20112027cd891c8a00ac728404d806a35fa025c00d1afd00a6014804b1c7a0094725404b807200bc71b40299c8e38e40148e54801b39540068e3880934a44733404590de0d5a00ec3a5003900ce26f8556804f00cc7258e61004e38f2019c0490066011471b40499c9200a471d400d883a0032022c4190019010e262800c807f1344006403d882e003201cc415001900d6208800c80671034006403188160032017c409001900ae202800c8053100c006402788020032012c3ff00190086211800c803b08b400140018002101a00dc4c30019006600680331c89005e3058f64801f118426c86bb2026096c25c812f24810036007876722ae003c00680a1003500360078767002e003435e9282802f003c00b8019004e007459940198042005c0078029005a00ac00e8aa1004a1ee496280191829007600e84ef001d00ae00e800d19664e0464d4029801e1d9c7a1801a804b007400787670a4a320c3d792451a0500760078017003a0094010401d801a005c00e800f00221da40f78599224600a4336874f07222a0a00ec01b001a003c00e847508da32ca00ec01b001e11b40094017802e4594007401789ce003a006c431001d001626c800d10ce0014923400f802e00bc007801c805300845338a9b006229d2012c027006d0086021801b083e2e3a00dc0570ece006c8ab80568037015c3b38057004231d42cc852519ca2c7c00d849f18050086547802500422e6c66280c900ae16641c8874f19ce19b42c9878106ce0312012c76700ad00860128b1e8037015c00d8020804b009c02b402188d6015c0128029151e00840868431194d00a602b84e722ca015a012c057004a02cc547402580ae45cc6538475173500268bd8008804333ac6728b9b0b7e2a3a00fd0cd0bb9004e6788035074a004a00cc3ab002708b4014401180b600a41c882db1531003626c859700a248aa002d443081d000e00b802b0022000c0228003002200840098025007e01cc1c48eab0fd21d940088f43005a000c0068021004a01cc76b92c51dd60152001c011000600140068021002600fc1c4804f08ea01cc12b801f259e0062002c01100060ca4007800500b601641c482bb0b2a018c024838d0466082c83c805f02f20e6c96881f48007) (ReplayFast.packedGroup 4 0x62014c4a70071009e225862b00a2195200ccf6500d6006200ec04b014600a4022802900fa028c02a801d03b6009c864865a8053007401680a300fa018402b9087005201241ac80268053018c3ad84a700010076051801d0052129c1ac875a8053028c00e80290073011c00c402980fa013200ec0a300fa00e400e8029009b010c044875a8073024c051886b007100f6012865925aa00a401186330079011e032808a8063017c826835902e63952012c02500360032015d087004d002e005804c804b0094015402f80de00b40e980d2803f019c23080570936001407184f11f19007603d808a801700bc01880211c95001e02b801d091e44ac023800b000e007a026ce47009a395201cce5f1ce600e40108e45031e3622029c4610236020a023c48323ed00f681a8012805f360c0178d7c804b014c012803d1af9007600e8087008e0f742ea85d102e21412045c443210d006e316801a811318a400d404b80de01d2001c04b000500ce0198002801f003c0014005800a000a043d00f0005021624280028107096c001408184f6000a03ec4e5000501ee4ca800280f3491c0014077a2ca000a03ad127000501ce7d0800280e33c8c001406f8ab2000a035c55d000501a626f800280cb136400140638b8a000a030c5c10005017e2de800280b7)) (q (ReplayFast.packedGroup 3 0x1ac0378fcd001e000c0458041031e005c8678081010a001404192f5003e019c7c6830905f64832007c05f00d601bc03e803f209a010c0298011005d000e0358001000601ac03780151f9a000403e802300da40e400980971f92003c0088018801f01ac02d805f00f23d4c043800f1f190066000806b00de00c2009c06d00d601bc00a800100fa02a401d8071002200c2000cf1b002a004c02b8fcd00fa0074025802d0032018c01484a70002009c019802a8053012c00e8fcd0026006403181db00d2456c96a806d2619006602b807d00d60164045803c802701f400e804b00c201cc00992bf00521d6c44a902f2522) (q (ReplayFast.packedGroup 2 0x17c0274003800e001403784a700be000a002c00700be000403580051b11001e004806b000201bc005800d07b6001c69d80211a350026035807d000201bc72a80150022350c0058007001900060e980008007225402f80590942129c00140059ce600d472840038eb601743104001802a0024000805b00be) (ReplayFast.packedGroup 0 0x3a8001006e019403b400180d6000c03e80890036020c03f8001004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29338 : (runProg 6 (evenMask 217) (s29338,get4 s29338 0) p29338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h28 h32 h60 h64 h80 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u32 (R u28 Z1420 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1426 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1431 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1432 28) 32) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u32 Z1606 32)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s29338 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),(R Z4655 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1820,(R Z5243 u26 26),Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3984,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1031,(R (R Z4826 u26 26) u27 27),Z1031,Z1031⟩,⟨Z1949,Z5468,Z1949,Z1949⟩,⟨Z2770,(R (R Z7486 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z298,(R Z4143 u27 27),Z298,Z298⟩,⟨Z1197,(R (R Z4966 u12 12) u26 26),Z1197,Z1197⟩,⟨(R u109 Z2121 109),(R Z5768 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z486,(R Z4343 u106 106),Z486,Z486⟩,⟨(R u93 Z1496 93),(R Z5103 u27 27),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4745 u12 12),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1836,(R Z5293 u106 106),Z1836,Z1836⟩,⟨(R u49 Z2588 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z186,Z4030,Z186,Z186⟩,⟨(R u93 Z1088 93),Z4864,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2004 103),(R Z5515 u26 26),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u127 Z2815 127),Z7741,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u103 Z335 103),Z4176,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1251 u96 96),(R (R Z4993 u12 12) u27 27),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2210,Z6046,Z2210,Z2210⟩,(R u127 Z3043 127)⟩,⟨⟨(R (R Z536 u12 12) u27 27),Z4388,(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,⟨(R u93 Z1590 93),(R Z5132 u27 27),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6856,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z928,Z4770,Z928,Z928⟩,⟨Z1858,(R (R Z5353 u20 20) u27 27),Z1858,Z1858⟩,⟨(R u60 Z2645 60),(R (R Z7449 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z244,(R Z4068 u12 12),Z244,Z244⟩,⟨Z1134,(R (R Z4914 u12 12) u106 106),Z1134,Z1134⟩,⟨Z2041,Z5573,Z2041,Z2041⟩,⟨Z2843,(R Z7822 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4218,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1356 u92 92),(R (R Z5038 u12 12) u106 106),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2240 u111 111),(R (R Z6323 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u126 Z3196 126)⟩,⟨⟨Z558,(R Z4446 u26 26),Z558,Z558⟩,⟨Z1723,Z5179,Z1723,Z1723⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z6942 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z972,Z4799,Z972,Z972⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5425,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2705,(R (R Z7468 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z282,(R Z4107 u12 12),Z282,Z282⟩,⟨(R Z1171 u24 24),(R (R (R Z4939 u12 12) u20 20) u26 26),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2062 103),(R Z5639 u26 26),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2882⟩,⟨⟨(R Z404 u80 80),(R (R Z4262 u20 20) u26 26),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5074 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2290 u106 106),Z6535,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4568,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1765,Z5216,Z1765,Z1765⟩,⟨(R u113 Z2514 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z745 u16 16),Z4679,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1824,(R Z5252 u27 27),Z1824,Z1824⟩,⟨(R u113 Z2553 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z3998 u26 26),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1038,(R Z4832 u26 26),Z1038,Z1038⟩,⟨Z1962,Z5476,Z1962,Z1962⟩,⟨(R u126 Z2775 126),(R Z7571 u24 24),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z305,Z4155,Z305,Z305⟩,⟨Z1228,(R (R Z4972 u12 12) u106 106),Z1228,Z1228⟩,⟨Z2150,(R Z5798 u106 106),Z2150,Z2150⟩,(R u60 Z2949 60)⟩,⟨⟨Z497,Z4350,Z497,Z497⟩,⟨(R u32 (R u29 Z1503 29) 32),Z5110,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨Z2329,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2329,Z2329⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,(R Z4752 u20 20),Z883,Z883⟩,⟨Z1844,Z5303,Z1844,Z1844⟩,⟨(R u113 Z2602 113),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z190,Z4036,Z190,Z190⟩,⟨Z1112,Z4872,Z1112,Z1112⟩,⟨(R u103 Z2010 103),(R Z5523 u27 27),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u127 (R u103 Z2821 103) 127),Z7749,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R u103 Z342 103),Z4196,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1281 93),(R (R Z4998 u12 12) u27 27),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2218,(R (R Z6235 u16 16) u80 80),Z2218,Z2218⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨Z543,Z4402,Z543,Z543⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5150 u106 106),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2435,(R Z6868 u64 64),Z2435,Z2435⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z933,Z4775,Z933,Z933⟩,⟨Z1862,(R Z5377 u20 20),Z1862,Z1862⟩,⟨Z2666,(R (R Z7454 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z261,(R (R Z4074 u12 12) u27 27),Z261,Z261⟩,⟨Z1140,(R (R Z4921 u12 12) u20 20),Z1140,Z1140⟩,⟨Z2045,(R (R Z5594 u26 26) u27 27),Z2045,Z2045⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z382,(R Z4228 u106 106),Z382,Z382⟩,⟨Z1401,(R Z5057 u20 20),Z1401,Z1401⟩,⟨(R u60 Z2245 60),(R (R Z6333 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z562,(R Z4452 u26 26),Z562,Z562⟩,⟨Z1734,(R (R Z5195 u20 20) u26 26),Z1734,Z1734⟩,⟨(R u49 Z2494 49),(R Z6975 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z983,(R Z4806 u106 106),Z983,Z983⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5433 u26 26),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,Z4124,Z286,Z286⟩,⟨Z1177,(R (R (R Z4945 u12 12) u20 20) u106 106),Z1177,Z1177⟩,⟨(R u103 Z2066 103),(R Z5667 u27 27),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2886⟩,⟨⟨(R u1 Z414 1),(R (R Z4286 u20 20) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1476 29),(R Z5082 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2298 45),Z6542,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4595 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1789,(R Z5223 u27 27),Z1789,Z1789⟩,⟨(R u113 Z2518 113),(R Z7111 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),(R (R Z4735 u12 12) u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1828,(R Z5270 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z174,Z4012,Z174,Z174⟩,⟨Z1042,(R Z4840 u27 27),Z1042,Z1042⟩,⟨Z1968,(R Z5490 u106 106),Z1968,Z1968⟩,⟨Z2779,(R Z7667 u24 24),Z2779,Z2779⟩⟩,⟨⟨Z317,(R Z4164 u106 106),Z317,Z317⟩,⟨Z1234,(R (R (R Z4979 u12 12) u26 26) u27 27),Z1234,Z1234⟩,⟨Z2158,(R Z5838 u106 106),Z2158,Z2158⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R Z508 u106 106),Z4355,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5118 u26 26),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2334 45),Z6840,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z907 u20 20) u26 26),(R Z4756 u27 27),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1849,(R Z5321 u20 20),Z1849,Z1849⟩,⟨(R u113 Z2612 113),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,(R Z4055 u12 12),Z194,Z194⟩,⟨(R Z1119 u24 24),Z4890,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2019 103),(R Z5528 u27 27),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 Z2828 127),Z7770,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4201 u26 26),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1293 93),(R Z5016 u12 12),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2225,Z2225⟩,(R u60 Z3066 60)⟩,⟨⟨Z547,Z4408,Z547,Z547⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5158 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6933 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3454⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R (R Z958 u20 20) u27 27),Z4780,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1866,(R (R Z5397 u20 20) u106 106),Z1866,Z1866⟩,⟨(R Z2675 u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z265,(R Z4088 u12 12),Z265,Z265⟩,⟨Z1145,(R (R Z4925 u12 12) u27 27),Z1145,Z1145⟩,⟨Z2049,(R Z5613 u26 26),Z2049,Z2049⟩,Z2869⟩,⟨⟨Z391,Z4234,Z391,Z391⟩,⟨(R Z1407 u92 92),(R Z5061 u27 27),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u60 Z2254 60),(R (R Z6342 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z595,(R (R Z4487 u27 27) u106 106),Z595,Z595⟩,⟨Z1751,(R Z5203 u20 20),Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z7017,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,(R Z4813 u26 26),Z1016,Z1016⟩,⟨Z1931,(R Z5438 u26 26),Z1931,Z1931⟩,⟨Z2750,(R (R Z7477 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z290,Z4134,Z290,Z290⟩,⟨Z1182,(R (R Z4953 u12 12) u26 26),Z1182,Z1182⟩,⟨Z2071,(R Z5676 u27 27),Z2071,Z2071⟩,Z2890⟩,⟨⟨(R u65 Z446 65),(R Z4298 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),(R Z5089 u26 26),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z6578,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3320⟩,⟨⟨(R Z692 u16 16),Z4603,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u103 Z1798 103),Z5230,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2523 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z776 u111 111),(R (R Z4739 u12 12) u27 27),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1832,Z5279,Z1832,Z1832⟩,⟨(R u49 Z2576 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z182,(R Z4023 u106 106),Z182,Z182⟩,⟨(R u93 Z1076 93),(R Z4845 u27 27),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1973,(R (R Z5509 u26 26) u27 27),Z1973,Z1973⟩,⟨Z2791,Z7733,Z2791,Z2791⟩⟩,⟨⟨(R u103 Z330 103),Z4171,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1243,(R (R Z4985 u12 12) u26 26),Z1243,Z1243⟩,⟨Z2198,(R (R Z5895 u16 16) u80 80),Z2198,Z2198⟩,(R (R Z3025 u27 27) u63 63)⟩,⟨⟨Z512,(R Z4376 u27 27),Z512,Z512⟩,⟨Z1553,(R Z5123 u26 26),Z1553,Z1553⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6848,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z923,Z4762,Z923,Z923⟩,⟨Z1853,(R Z5334 u20 20),Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4062 u12 12),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,(R Z4907 u12 12),Z1127,Z1127⟩,⟨(R (R u103 Z2027 103) u111 111),Z5554,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u103 Z2832 103),Z7798,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z357,(R Z4207 u27 27),Z357,Z357⟩,⟨Z1343,(R Z5024 u12 12),Z1343,Z1343⟩,⟨Z2235,(R (R Z6315 u16 16) u80 80),Z2235,Z2235⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z554,(R Z4431 u26 26),Z554,Z554⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5172 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2473,(R (R Z6938 u16 16) u80 80),Z2473,Z2473⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3821,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z968,(R Z4789 u20 20),Z968,Z968⟩,⟨Z1870,(R Z5408 u20 20),Z1870,Z1870⟩,⟨(R Z2679 u124 124),(R (R Z7464 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z275,(R Z4100 u12 12),Z275,Z275⟩,⟨Z1160,(R Z4932 u12 12),Z1160,Z1160⟩,⟨(R u103 Z2058 103),(R Z5621 u26 26),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2877⟩,⟨⟨(R Z400 u80 80),Z4239,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1411 u92 92),Z5067,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2275,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2275,Z2275⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z613 u80 80),(R Z4496 u27 27),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1760 u106 106),(R Z5210 u27 27),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2510 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3978,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1022,(R Z4819 u106 106),Z1022,Z1022⟩,⟨Z1940,(R Z5448 u27 27),Z1940,Z1940⟩,⟨(R u126 Z2762 126),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z294,(R Z4138 u26 26),Z294,Z294⟩,⟨Z1190,(R (R Z4959 u12 12) u106 106),Z1190,Z1190⟩,⟨Z2076,(R Z5694 u27 27),Z2076,Z2076⟩,(R u49 Z2902 49)⟩,⟨⟨Z459,(R Z4322 u27 27),Z459,Z459⟩,⟨(R u93 Z1490 93),Z5096,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3327⟩,⟨⟨Z714,Z4608,Z714,Z714⟩,⟨(R u103 Z1809 103),(R Z5238 u26 26),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2529 49),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z721 u80 80),(R Z4656 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1821,(R Z5248 u27 27),Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z163 u12 12),(R Z3986 u20 20),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1034,(R Z4828 u26 26),Z1034,Z1034⟩,⟨Z1956,Z5469,Z1956,Z1956⟩,⟨(R u126 Z2771 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z299,Z4151,Z299,Z299⟩,⟨Z1198,(R (R Z4967 u12 12) u27 27),Z1198,Z1198⟩,⟨(R u109 Z2122 109),(R Z5770 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z488,Z4346,Z488,Z488⟩,⟨(R (R u93 Z1499 93) u125 125),Z5106,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2324 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4746 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,(R Z5294 u106 106),Z1837,Z1837⟩,⟨(R u49 Z2589 49),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z187,Z4031,Z187,Z187⟩,⟨Z1091,(R Z4869 u106 106),Z1091,Z1091⟩,⟨(R u103 Z2006 103),(R Z5516 u26 26),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2816 103),Z7742,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4190 u20 20),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1252 u96 96),(R (R (R Z4995 u12 12) u27 27) u106 106),(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨Z2211,Z6062,Z2211,Z2211⟩,(R u127 Z3044 127)⟩,⟨⟨Z539,(R Z4395 u106 106),Z539,Z539⟩,⟨(R u93 Z1591 93),(R Z5133 u27 27),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2383 45),Z6857,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z929,(R Z4771 u26 26),Z929,Z929⟩,⟨Z1859,(R (R Z5358 u20 20) u27 27),Z1859,Z1859⟩,⟨(R Z2651 u20 20),(R (R Z7451 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z247,(R (R Z4069 u12 12) u26 26),Z247,Z247⟩,⟨Z1135,(R Z4915 u12 12),Z1135,Z1135⟩,⟨Z2042,Z5577,Z2042,Z2042⟩,⟨Z2846,Z7830,Z2846,Z2846⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4219,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1357 u92 92),(R Z5042 u12 12),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2241 u111 111),(R (R Z6326 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u126 Z3198 126)⟩,⟨⟨Z559,(R Z4447 u26 26),Z559,Z559⟩,⟨Z1729,Z5183,Z1729,Z1729⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z6943 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z979,(R Z4800 u26 26),Z979,Z979⟩,⟨(R u109 Z1905 109),Z5426,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,(R Z4108 u12 12),Z283,Z283⟩,⟨(R Z1172 u24 24),(R (R (R Z4940 u12 12) u20 20) u27 27),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2063 103),(R Z5643 u26 26),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z2883⟩,⟨⟨(R Z405 u80 80),(R (R Z4266 u20 20) u27 27),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z5075 u20 20) u26 26),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6538,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4572,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1786 u39 39),Z5217,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2515 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z746 u16 16),Z4695,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1825,(R Z5253 u27 27),Z1825,Z1825⟩,⟨(R u113 Z2554 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4001 u27 27),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1039 u92 92),(R Z4833 u26 26),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1963,Z5477,Z1963,Z1963⟩,⟨Z2776,(R Z7644 u24 24),Z2776,Z2776⟩⟩,⟨⟨Z306,Z4156,Z306,Z306⟩,⟨Z1230,(R Z4973 u12 12),Z1230,Z1230⟩,⟨Z2151,Z5802,Z2151,Z2151⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨Z499,Z4351,Z499,Z499⟩,⟨(R u29 Z1508 29),Z5111,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),(R Z6821 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z904 u20 20) u26 26),Z4753,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1846,(R Z5313 u20 20),Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z191,(R Z4050 u12 12),Z191,Z191⟩,⟨Z1114,(R Z4883 u106 106),Z1114,Z1114⟩,⟨(R u103 Z2013 103),(R (R Z5525 u27 27) u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u127 Z2822 127),(R Z7753 u64 64),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z343,Z4198,Z343,Z343⟩,⟨(R u93 Z1286 93),(R Z5012 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2219,(R (R Z6294 u16 16) u80 80),Z2219,Z2219⟩,(R u60 Z3060 60)⟩,⟨⟨Z544,Z4404,Z544,Z544⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5151,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2456 u64 64),(R Z6873 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,(R Z4777 u106 106),Z934,Z934⟩,⟨Z1863,(R Z5378 u20 20),Z1863,Z1863⟩,⟨Z2667,(R (R Z7455 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z262,(R (R Z4075 u12 12) u27 27),Z262,Z262⟩,⟨Z1142,(R Z4922 u12 12),Z1142,Z1142⟩,⟨Z2046,(R Z5608 u26 26),Z2046,Z2046⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z383,Z4230,Z383,Z383⟩,⟨Z1402,Z5058,Z1402,Z1402⟩,⟨Z2247,(R (R Z6334 u16 16) u80 80),Z2247,Z2247⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z563,(R Z4454 u26 26),Z563,Z563⟩,⟨Z1735,(R (R Z5196 u20 20) u27 27),Z1735,Z1735⟩,⟨(R u49 Z2497 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,Z4807,Z985,Z985⟩,⟨Z1924,(R Z5434 u26 26),Z1924,Z1924⟩,⟨(R Z2731 u125 125),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z287,(R Z4126 u20 20),Z287,Z287⟩,⟨Z1179,(R (R Z4946 u12 12) u20 20),Z1179,Z1179⟩,⟨Z2068,(R Z5668 u27 27),Z2068,Z2068⟩,Z2887⟩,⟨⟨(R u65 Z434 65),(R Z4290 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),(R Z5083 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2300 45),Z6543,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4596 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1791 u39 39),Z5226,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2519 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4736 u12 12),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1829,Z5271,Z1829,Z1829⟩,⟨(R u113 Z2558 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z175,Z4015,Z175,Z175⟩,⟨(R u29 Z1044 29),(R (R Z4842 u27 27) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1969,Z5494,Z1969,Z1969⟩,⟨(R u126 Z2780 126),(R Z7668 u24 24),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z323 u39 39),Z4166,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1237,(R (R Z4981 u12 12) u26 26),Z1237,Z1237⟩,⟨Z2159,(R Z5839 u106 106),Z2159,Z2159⟩,Z2999⟩,⟨⟨(R Z509 u106 106),(R Z4369 u26 26),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1534 93),(R (R Z5120 u26 26) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z6841,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z920,Z4758,Z920,Z920⟩,⟨Z1850,(R Z5322 u20 20),Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4056 u12 12),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1122,Z4894,Z1122,Z1122⟩,⟨(R u103 Z2022 103),Z5547,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2829 103),Z7776,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z347,(R Z4202 u26 26),Z347,Z347⟩,⟨(R u93 Z1299 93),(R Z5017 u12 12),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,(R (R Z6310 u16 16) u80 80),Z2229,Z2229⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z548,(R (R Z4422 u26 26) u27 27),Z548,Z548⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5159,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6934 u16 16) u24 24) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z959 u20 20),(R Z4785 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1867,(R (R Z5398 u20 20) u106 106),Z1867,Z1867⟩,⟨(R Z2676 u124 124),(R (R Z7461 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z267,(R (R Z4095 u12 12) u106 106),Z267,Z267⟩,⟨Z1146,(R Z4928 u12 12),Z1146,Z1146⟩,⟨Z2050,(R (R Z5618 u26 26) u106 106),Z2050,Z2050⟩,Z2871⟩,⟨⟨Z392,Z4235,Z392,Z392⟩,⟨(R Z1408 u92 92),Z5063,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u60 Z2256 60),(R (R Z6343 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u127 Z3242 127)⟩,⟨⟨Z600,(R Z4491 u27 27),Z600,Z600⟩,⟨Z1754,(R Z5204 u20 20),Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,(R Z4814 u27 27),Z1018,Z1018⟩,⟨Z1934,(R Z5439 u26 26),Z1934,Z1934⟩,⟨(R Z2756 u62 62),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z291,Z4135,Z291,Z291⟩,⟨Z1183,(R (R Z4954 u12 12) u27 27),Z1183,Z1183⟩,⟨Z2072,(R (R Z5688 u27 27) u106 106),Z2072,Z2072⟩,Z2891⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),(R Z5090 u27 27),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2304 45),Z6630,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3321⟩,⟨⟨(R Z693 u16 16),Z4604,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1799,Z5231,Z1799,Z1799⟩,⟨(R u49 Z2525 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z830,(R Z4741 u12 12),Z830,Z830⟩,⟨Z1833,Z5280,Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z183,Z4025,Z183,Z183⟩,⟨(R u93 Z1077 93),Z4859,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1974,(R Z5511 u26 26),Z1974,Z1974⟩,⟨Z2794,Z7734,Z2794,Z2794⟩⟩,⟨⟨Z332,Z4172,Z332,Z332⟩,⟨Z1246,(R (R Z4986 u12 12) u26 26),Z1246,Z1246⟩,⟨Z2199,(R (R Z5970 u16 16) u80 80),Z2199,Z2199⟩,(R u127 Z3037 127)⟩,⟨⟨Z525,Z4383,Z525,Z525⟩,⟨(R u32 (R u29 Z1555 29) 32),(R Z5128 u27 27),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u109 Z2359 109),Z6849,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z924,Z4763,Z924,Z924⟩,⟨Z1854,(R Z5335 u20 20),Z1854,Z1854⟩,⟨(R u113 Z2617 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4064 u12 12),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,(R (R Z4908 u12 12) u26 26),Z1128,Z1128⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5566 u106 106),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7799,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z360,(R Z4208 u27 27),Z360,Z360⟩,⟨Z1353,(R Z5025 u12 12),Z1353,Z1353⟩,⟨(R Z2236 u111 111),(R (R Z6318 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z555,(R Z4436 u26 26),Z555,Z555⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5173 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2475,(R (R Z6939 u16 16) u80 80),Z2475,Z2475⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z969,(R (R Z4792 u20 20) u106 106),Z969,Z969⟩,⟨Z1871,(R Z5418 u26 26),Z1871,Z1871⟩,⟨(R Z2680 u124 124),(R (R Z7465 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z276,(R Z4102 u12 12),Z276,Z276⟩,⟨Z1167,(R Z4933 u12 12),Z1167,Z1167⟩,⟨(R u103 Z2059 103),(R (R Z5633 u26 26) u106 106),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2878⟩,⟨⟨(R Z401 u80 80),Z4240,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1412,Z5068,Z1412,Z1412⟩,⟨Z2277,(R (R Z6490 u24 24) u64 64),Z2277,Z2277⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4497 u27 27),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1761,Z5212,Z1761,Z1761⟩,⟨(R u113 Z2511 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3531⟩⟩,⟨⟨⟨Z139,Z3979,Z139,Z139⟩,⟨Z1025,Z4820,Z1025,Z1025⟩,⟨Z1943,(R Z5449 u27 27),Z1943,Z1943⟩,⟨Z2764,(R (R Z7483 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z295,(R Z4139 u26 26),Z295,Z295⟩,⟨Z1193,(R Z4960 u12 12),Z1193,Z1193⟩,⟨Z2082,(R Z5698 u27 27),Z2082,Z2082⟩,(R u113 Z2921 113)⟩,⟨⟨Z466,(R Z4324 u27 27),Z466,Z466⟩,⟨(R u93 Z1491 93),Z5097,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3328⟩,⟨⟨Z715,(R Z4649 u106 106),Z715,Z715⟩,⟨Z1815,(R (R Z5240 u26 26) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2530 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z722,Z4675,Z722,Z722⟩,⟨Z1822,(R Z5249 u27 27),Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3996,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1036 u92 92),(R Z4829 u26 26),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1957,(R Z5474 u106 106),Z1957,Z1957⟩,⟨Z2773,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z300,Z4152,Z300,Z300⟩,⟨Z1199,(R Z4969 u12 12),Z1199,Z1199⟩,⟨(R Z2133 u106 106),(R Z5796 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z2942 u125 125)⟩,⟨⟨Z491,Z4347,Z491,Z491⟩,⟨Z1500,(R Z5108 u106 106),Z1500,Z1500⟩,⟨(R u109 Z2326 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4747 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1838,Z5298,Z1838,Z1838⟩,⟨(R u49 Z2590 49),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z188,Z4032,Z188,Z188⟩,⟨Z1095,Z4870,Z1095,Z1095⟩,⟨(R u103 Z2007 103),(R Z5517 u26 26),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u127 Z2818 127),(R Z7747 u64 64),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z340,(R Z4192 u20 20),Z340,Z340⟩,⟨(R Z1253 u96 96),(R (R Z4996 u12 12) u27 27),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨Z2212,Z6070,Z2212,Z2212⟩,(R Z3049 u124 124)⟩,⟨⟨Z541,Z4399,Z541,Z541⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5134 u27 27),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2386 45),(R Z6862 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z930,(R Z4772 u27 27),Z930,Z930⟩,⟨Z1860,(R (R Z5359 u20 20) u27 27),Z1860,Z1860⟩,⟨Z2660,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z255,(R (R Z4070 u12 12) u26 26),Z255,Z255⟩,⟨Z1137,(R Z4916 u12 12),Z1137,Z1137⟩,⟨Z2043,(R (R Z5588 u26 26) u27 27),Z2043,Z2043⟩,Z2852⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4220,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1358,(R Z5043 u12 12),Z1358,Z1358⟩,⟨Z2242,(R (R Z6330 u16 16) u80 80),Z2242,Z2242⟩,(R u126 Z3199 126)⟩,⟨⟨Z560,(R Z4450 u26 26),Z560,Z560⟩,⟨Z1730,(R Z5193 u20 20),Z1730,Z1730⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z6944 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3856,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,(R Z4801 u27 27),Z980,Z980⟩,⟨(R u109 Z1906 109),Z5427,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z284,Z4122,Z284,Z284⟩,⟨(R Z1173 u24 24),(R (R Z4942 u12 12) u20 20),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2064 103),(R Z5663 u27 27),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2884⟩,⟨⟨Z406,(R Z4274 u20 20),Z406,Z406⟩,⟨(R u29 Z1472 29),(R (R Z5076 u20 20) u27 27),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6539,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4576,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1787 u39 39),Z5218,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2516 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z747 u16 16),(R Z4733 u12 12),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1826,(R Z5254 u27 27),Z1826,Z1826⟩,⟨(R u113 Z2555 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z172,(R Z4002 u27 27),Z172,Z172⟩,⟨(R Z1040 u92 92),(R Z4834 u26 26),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1966,(R Z5488 u106 106),Z1966,Z1966⟩,⟨(R u126 Z2777 126),(R Z7645 u24 24),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z308,(R Z4162 u106 106),Z308,Z308⟩,⟨Z1231,(R Z4974 u12 12),Z1231,Z1231⟩,⟨Z2156,Z5803,Z2156,Z2156⟩,(R u126 Z2979 126)⟩,⟨⟨Z502,Z4352,Z502,Z502⟩,⟨(R u93 Z1531 93),(R (R Z5115 u26 26) u27 27),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),(R Z6822 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z905 u20 20) u26 26),Z4754,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1847,(R (R Z5314 u20 20) u26 26),Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z192,(R Z4051 u12 12),Z192,Z192⟩,⟨(R Z1116 u24 24),(R Z4885 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2015 103),(R Z5526 u27 27),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2823 103),(R Z7758 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4199,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1287 93),(R (R Z5014 u12 12) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,(R (R Z6295 u16 16) u80 80),Z2223,Z2223⟩,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨Z545,Z4406,Z545,Z545⟩,⟨(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),Z5152,(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z6886 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,Z4778,Z936,Z936⟩,⟨Z1864,(R (R Z5383 u20 20) u106 106),Z1864,Z1864⟩,⟨Z2670,(R (R Z7457 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z263,(R Z4084 u12 12),Z263,Z263⟩,⟨Z1143,(R Z4923 u12 12),Z1143,Z1143⟩,⟨Z2047,(R (R Z5610 u26 26) u106 106),Z2047,Z2047⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z385,Z4231,Z385,Z385⟩,⟨Z1404,Z5059,Z1404,Z1404⟩,⟨(R u60 Z2248 60),(R (R Z6335 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z564,(R Z4476 u27 27),Z564,Z564⟩,⟨Z1736,(R Z5199 u20 20),Z1736,Z1736⟩,⟨(R u49 Z2498 49),Z6994,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,Z4808,Z986,Z986⟩,⟨Z1927,(R (R Z5436 u26 26) u106 106),Z1927,Z1927⟩,⟨Z2734,(R (R Z7475 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z288,Z4130,Z288,Z288⟩,⟨Z1180,(R (R Z4947 u12 12) u20 20),Z1180,Z1180⟩,⟨Z2069,(R Z5674 u27 27),Z2069,Z2069⟩,Z2888⟩,⟨⟨(R u65 Z440 65),(R Z4294 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1483 29),(R Z5084 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),Z6546,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3318⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4599,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u103 Z1796 103),(R Z5228 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2521 113),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4737 u12 12),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1830,Z5273,Z1830,Z1830⟩,⟨Z2574,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z176,Z4016,Z176,Z176⟩,⟨(R u29 Z1057 29),(R Z4843 u27 27),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1971,Z5495,Z1971,Z1971⟩,⟨Z2783,(R Z7671 u24 24),Z2783,Z2783⟩⟩,⟨⟨Z328,Z4167,Z328,Z328⟩,⟨Z1239,(R (R Z4982 u12 12) u26 26),Z1239,Z1239⟩,⟨Z2189,(R Z5843 u106 106),Z2189,Z2189⟩,(R u60 Z3002 60)⟩,⟨⟨(R Z510 u106 106),(R Z4370 u26 26),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5121 u26 26),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2338 45),Z6842,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z921,Z4759,Z921,Z921⟩,⟨Z1851,(R (R Z5328 u20 20) u27 27),Z1851,Z1851⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4058 u12 12) u20 20),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1124,(R Z4904 u12 12),Z1124,Z1124⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z5552 u106 106),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7781 u64 64),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z353,(R Z4203 u26 26),Z353,Z353⟩,⟨Z1304,(R (R Z5022 u12 12) u106 106),Z1304,Z1304⟩,⟨Z2230,(R (R Z6311 u16 16) u80 80),Z2230,Z2230⟩,(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨Z550,(R (R Z4423 u26 26) u27 27),Z550,Z550⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5160,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6936 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R (R Z4786 u20 20) u26 26),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1868,(R (R Z5399 u20 20) u106 106),Z1868,Z1868⟩,⟨Z2677,(R (R Z7462 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z269,(R (R Z4096 u12 12) u106 106),Z269,Z269⟩,⟨Z1147,(R (R Z4930 u12 12) u106 106),Z1147,Z1147⟩,⟨(R Z2053 u39 39),(R Z5619 u26 26),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2872⟩,⟨⟨Z395,Z4236,Z395,Z395⟩,⟨(R Z1409 u92 92),Z5064,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u60 Z2259 60),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u127 Z3244 127)⟩,⟨⟨Z606,(R Z4494 u27 27),Z606,Z606⟩,⟨Z1757,Z5208,Z1757,Z1757⟩,⟨(R u113 Z2508 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3923 u26 26),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1019,Z4816,Z1019,Z1019⟩,⟨Z1936,(R Z5444 u27 27),Z1936,Z1936⟩,⟨Z2757,(R (R Z7479 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z292,Z4136,Z292,Z292⟩,⟨Z1184,(R Z4956 u12 12),Z1184,Z1184⟩,⟨Z2074,(R (R Z5689 u27 27) u106 106),Z2074,Z2074⟩,Z2892⟩,⟨⟨(R u65 Z452 65),(R Z4318 u26 26),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1487 93),Z5093,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2305 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3323⟩,⟨⟨(R Z694 u16 16),Z4606,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1800,(R (R Z5235 u26 26) u27 27),Z1800,Z1800⟩,⟨(R u49 Z2526 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4742 u12 12),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1834,Z5281,Z1834,Z1834⟩,⟨(R u49 Z2579 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z184,Z4027,Z184,Z184⟩,⟨(R u93 Z1082 93),(R Z4861 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,(R Z5512 u26 26),Z1975,Z1975⟩,⟨(R (R Z2808 u39 39) u63 63),Z7735,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R u103 Z333 103),Z4174,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1248 u96 96),(R (R Z4987 u12 12) u26 26),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2203,(R (R Z6042 u16 16) u80 80),Z2203,Z2203⟩,(R u127 Z3038 127)⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4384,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,⟨(R u32 (R u29 Z1556 29) 32),(R Z5129 u27 27),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6850,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,Z4764,Z926,Z926⟩,⟨Z1855,(R Z5336 u20 20),Z1855,Z1855⟩,⟨Z2626,(R (R Z7447 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),(R Z4065 u12 12),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1132,(R (R Z4909 u12 12) u27 27),Z1132,Z1132⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5567 u106 106),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2840,(R Z7802 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z366,Z4215,Z366,Z366⟩,⟨(R Z1354 u92 92),(R (R Z5036 u12 12) u106 106),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2237 u111 111),(R (R Z6321 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z556,(R (R Z4443 u26 26) u106 106),Z556,Z556⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5174 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2478,(R (R Z6940 u16 16) u80 80),Z2478,Z2478⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z970,(R Z4793 u20 20),Z970,Z970⟩,⟨(R u45 Z1879 45),(R Z5419 u27 27),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2681,(R (R Z7466 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z277,(R Z4103 u12 12),Z277,Z277⟩,⟨(R Z1169 u24 24),(R (R Z4937 u12 12) u20 20),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2060 103),(R (R Z5634 u26 26) u106 106),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z2879⟩,⟨⟨Z402,(R Z4254 u20 20),Z402,Z402⟩,⟨(R u29 Z1468 29),Z5069,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2286,Z6533,Z2286,Z2286⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z615 u92 92),(R Z4498 u27 27),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1762 u106 106),Z5213,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2512 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3534⟩⟩,⟨⟨⟨Z141,Z3980,Z141,Z141⟩,⟨Z1027,Z4821,Z1027,Z1027⟩,⟨Z1946,(R Z5450 u27 27),Z1946,Z1946⟩,⟨(R u126 Z2768 126),(R (R Z7484 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z296,(R Z4140 u26 26),Z296,Z296⟩,⟨Z1195,(R Z4961 u12 12),Z1195,Z1195⟩,⟨Z2083,(R Z5754 u106 106),Z2083,Z2083⟩,(R u113 Z2927 113)⟩,⟨⟨Z477,Z4331,Z477,Z477⟩,⟨(R u93 Z1493 93),Z5098,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3333⟩,⟨⟨(R Z718 u80 80),(R Z4651 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1818,(R Z5241 u26 26),Z1818,Z1818⟩,⟨(R u49 Z2531 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z4676,Z724,Z724⟩,⟨Z1823,(R (R Z5251 u27 27) u106 106),Z1823,Z1823⟩,⟨(R u113 Z2552 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z3997 u26 26),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1037 u92 92),(R (R Z4831 u26 26) u106 106),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1961,Z5475,Z1961,Z1961⟩,⟨(R u126 Z2774 126),(R Z7505 u24 24),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z302,Z4154,Z302,Z302⟩,⟨Z1200,(R Z4970 u12 12),Z1200,Z1200⟩,⟨Z2140,(R Z5797 u106 106),Z2140,Z2140⟩,Z2946⟩,⟨⟨Z496,Z4349,Z496,Z496⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5109,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z6791 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4751,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1839,Z5299,Z1839,Z1839⟩,⟨(R u49 Z2591 49),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z189,Z4035,Z189,Z189⟩,⟨Z1101,Z4871,Z1101,Z1101⟩,⟨(R u103 Z2009 103),(R Z5522 u27 27),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2819 103),Z7748,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z341 103),Z4194,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1254,(R (R Z4997 u12 12) u27 27),Z1254,Z1254⟩,⟨Z2217,(R (R Z6110 u16 16) u80 80),Z2217,Z2217⟩,(R u60 Z3054 60)⟩,⟨⟨Z542,Z4400,Z542,Z542⟩,⟨(R u93 Z1593 93),Z5148,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),Z6863,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,Z4774,Z932,Z932⟩,⟨Z1861,(R (R Z5375 u20 20) u106 106),Z1861,Z1861⟩,⟨Z2661,(R (R Z7453 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z256,(R (R Z4071 u12 12) u26 26),Z256,Z256⟩,⟨Z1139,(R Z4917 u12 12),Z1139,Z1139⟩,⟨Z2044,(R (R Z5593 u26 26) u27 27),Z2044,Z2044⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z380,(R Z4227 u106 106),Z380,Z380⟩,⟨(R Z1359 u92 92),(R Z5047 u12 12),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2243,(R (R Z6331 u16 16) u80 80),Z2243,Z2243⟩,(R u126 Z3202 126)⟩,⟨⟨Z561,(R Z4451 u26 26),Z561,Z561⟩,⟨Z1733,(R Z5194 u20 20),Z1733,Z1733⟩,⟨(R u49 Z2490 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3857,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z982,Z4803,Z982,Z982⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5431 u26 26) u27 27),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2714 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z285,Z4123,Z285,Z285⟩,⟨Z1175,(R (R Z4943 u12 12) u20 20),Z1175,Z1175⟩,⟨(R u103 Z2065 103),(R (R Z5665 u27 27) u106 106),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z2885⟩,⟨⟨(R u1 Z408 1),(R Z4278 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1474 29),(R (R Z5081 u20 20) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z6541,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4593 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1788 u39 39),(R Z5222 u26 26),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2517 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z748 u16 16),(R Z4734 u12 12),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1827,Z5268,Z1827,Z1827⟩,⟨(R u113 Z2556 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z173,Z4011,Z173,Z173⟩,⟨(R Z1041 u92 92),(R Z4839 u27 27),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1967,(R Z5489 u106 106),Z1967,Z1967⟩,⟨(R u126 Z2778 126),(R Z7660 u24 24),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z314,(R Z4163 u106 106),Z314,Z314⟩,⟨Z1233,(R Z4975 u12 12),Z1233,Z1233⟩,⟨Z2157,Z5807,Z2157,Z2157⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z507 u106 106),Z4354,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1532 93),(R Z5117 u26 26),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z6839,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z906 u20 20),(R Z4755 u26 26),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1848,(R (R Z5320 u20 20) u106 106),Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z193,(R Z4052 u12 12),Z193,Z193⟩,⟨(R Z1117 u24 24),Z4889,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2016 103),(R Z5527 u27 27),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7769,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u103 Z345 103),Z4200,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1292 93),(R Z5015 u12 12),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,(R (R Z6298 u16 16) u80 80),Z2224,Z2224⟩,(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨Z546,Z4407,Z546,Z546⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5153,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6932 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3452⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,⟨(R (R Z957 u20 20) u27 27),Z4779,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1865,(R Z5385 u20 20),Z1865,Z1865⟩,⟨Z2673,(R (R Z7459 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z264,(R Z4087 u12 12),Z264,Z264⟩,⟨Z1144,(R (R Z4924 u12 12) u26 26),Z1144,Z1144⟩,⟨Z2048,(R Z5612 u26 26),Z2048,Z2048⟩,Z2867⟩,⟨⟨Z389,Z4232,Z389,Z389⟩,⟨Z1406,(R Z5060 u26 26),Z1406,Z1406⟩,⟨Z2253,(R (R Z6338 u16 16) u80 80),Z2253,Z2253⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z593,(R Z4478 u27 27),Z593,Z593⟩,⟨Z1750,(R Z5202 u20 20),Z1750,Z1750⟩,⟨(R u49 Z2505 49),Z7009,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z988,Z4809,Z988,Z988⟩,⟨Z1930,(R Z5437 u26 26),Z1930,Z1930⟩,⟨Z2737,(R (R Z7476 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z289,Z4132,Z289,Z289⟩,⟨Z1181,(R Z4952 u12 12),Z1181,Z1181⟩,⟨Z2070,(R Z5675 u27 27),Z2070,Z2070⟩,Z2889⟩,⟨⟨(R u65 Z441 65),(R Z4296 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1484 93),Z5088,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),Z6574,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3319⟩,⟨⟨Z671,Z4602,Z671,Z671⟩,⟨(R u103 Z1797 103),Z5229,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2522,(R (R Z7192 u16 16) u80 80),Z2522,Z2522⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3679,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4738 u12 12) u26 26),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1831,(R Z5278 u106 106),Z1831,Z1831⟩,⟨Z2575,(R (R Z7414 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z181,(R Z4022 u106 106),Z181,Z181⟩,⟨(R u93 Z1070 93),(R Z4844 u27 27),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1972,Z5499,Z1972,Z1972⟩,⟨Z2787,(R Z7676 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z329,Z4170,Z329,Z329⟩,⟨Z1240,(R (R (R Z4984 u12 12) u26 26) u106 106),Z1240,Z1240⟩,⟨Z2197,Z5853,Z2197,Z2197⟩,(R u60 Z3007 60)⟩,⟨⟨(R Z511 u106 106),(R Z4374 u27 27),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5122 u26 26),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2357 109),(R Z6847 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,(R Z4761 u106 106),Z922,Z922⟩,⟨Z1852,(R Z5331 u20 20),Z1852,Z1852⟩,⟨(R u113 Z2615 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4059 u12 12) u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1125,(R Z4906 u12 12),Z1125,Z1125⟩,⟨(R (R u103 Z2025 103) u111 111),Z5553,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u127 Z2831 127),Z7797,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z354,(R Z4206 u27 27),Z354,Z354⟩,⟨Z1342,(R Z5023 u12 12),Z1342,Z1342⟩,⟨Z2231,(R (R Z6314 u16 16) u80 80),Z2231,Z2231⟩,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z551,(R Z4429 u26 26),Z551,Z551⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5161,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2472,(R (R Z6937 u16 16) u80 80),Z2472,Z2472⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z967,(R (R Z4787 u20 20) u27 27),Z967,Z967⟩,⟨Z1869,(R Z5403 u20 20),Z1869,Z1869⟩,⟨(R Z2678 u124 124),(R (R Z7463 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z270,(R Z4099 u12 12),Z270,Z270⟩,⟨Z1148,(R Z4931 u12 12),Z1148,Z1148⟩,⟨(R u103 Z2057 103),(R Z5620 u26 26),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2873⟩,⟨⟨Z398,Z4238,Z398,Z398⟩,⟨(R Z1410 u92 92),(R Z5066 u106 106),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2273,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2273,Z2273⟩,(R u127 Z3246 127)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4495 u27 27),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1759 u106 106),(R Z5209 u26 26),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2509 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3976 u12 12),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1021,Z4817,Z1021,Z1021⟩,⟨Z1937,(R (R Z5447 u27 27) u106 106),Z1937,Z1937⟩,⟨(R Z2759 u62 62),(R (R Z7481 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z293,(R Z4137 u26 26),Z293,Z293⟩,⟨Z1186,(R Z4957 u12 12),Z1186,Z1186⟩,⟨Z2075,(R Z5693 u27 27),Z2075,Z2075⟩,(R u49 Z2895 49)⟩,⟨⟨Z455,(R Z4320 u26 26),Z455,Z455⟩,⟨(R u93 Z1489 93),(R Z5095 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3325⟩,⟨⟨(R Z695 u16 16),Z4607,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u103 Z1808 103),(R Z5237 u26 26),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2528 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4744 u12 12) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1835,(R Z5292 u106 106),Z1835,Z1835⟩,⟨(R u49 Z2587 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z185,Z4028,Z185,Z185⟩,⟨(R u93 Z1083 93),Z4863,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1976,(R (R Z5514 u26 26) u106 106),Z1976,Z1976⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z7740 u64 64),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z334,Z4175,Z334,Z334⟩,⟨(R Z1249 u96 96),(R (R Z4992 u12 12) u27 27),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨Z2209,(R (R Z6043 u16 16) u80 80),Z2209,Z2209⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z534 u12 12),Z4386,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1567 29),(R (R Z5131 u27 27) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),(R Z6855 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,Z4769,Z927,Z927⟩,⟨Z1856,(R (R Z5347 u20 20) u26 26),Z1856,Z1856⟩,⟨(R u60 Z2633 60),(R (R Z7448 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4066 u12 12),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,(R Z4912 u12 12),Z1133,Z1133⟩,⟨Z2030,(R Z5568 u106 106),Z2030,Z2030⟩,⟨Z2841,(R Z7807 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4216,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1355 u92 92),(R (R Z5037 u12 12) u106 106),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2238 u111 111),(R (R Z6322 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u126 Z3195 126)⟩,⟨⟨Z557,(R Z4445 u26 26),Z557,Z557⟩,⟨Z1712,Z5178,Z1712,Z1712⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z6941 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z971,(R Z4794 u20 20),Z971,Z971⟩,⟨(R u45 Z1880 45),Z5422,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z281,(R Z4104 u12 12),Z281,Z281⟩,⟨(R Z1170 u24 24),(R (R Z4938 u12 12) u20 20),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2061 103),(R Z5638 u26 26),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2880⟩,⟨⟨(R Z403 u80 80),(R Z4258 u20 20),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5073 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6534,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4556,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1763 u106 106),(R Z5215 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2513 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3536⟩⟩,⟨⟨⟨Z148,Z3982,Z148,Z148⟩,⟨Z1028,Z4822,Z1028,Z1028⟩,⟨Z1948,(R Z5466 u106 106),Z1948,Z1948⟩,⟨(R u126 Z2769 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z297,(R Z4142 u27 27),Z297,Z297⟩,⟨Z1196,(R Z4962 u12 12),Z1196,Z1196⟩,⟨(R u45 Z2084 45),Z5757,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4334,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u93 Z1494 93),(R Z5102 u26 26),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3335⟩,⟨⟨(R Z719 u80 80),(R Z4652 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1819,(R Z5242 u26 26),Z1819,Z1819⟩,⟨(R u49 Z2532 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29338 ok29338)
