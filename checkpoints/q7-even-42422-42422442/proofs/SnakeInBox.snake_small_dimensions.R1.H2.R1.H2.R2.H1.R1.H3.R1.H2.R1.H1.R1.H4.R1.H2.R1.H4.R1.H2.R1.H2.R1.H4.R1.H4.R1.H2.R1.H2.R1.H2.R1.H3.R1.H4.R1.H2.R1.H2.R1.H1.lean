import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s40015 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443547829) (lf 7231871351402665394188) (lf 57349)) (node (lf 4362313753) (lf 900803493190197272) (lf 4362313753) (lf 4362313753)) (node (lf 1548443) (lf 7895918118056491204636) (lf 1548443) (lf 1548443)) (node (lf 65427317907527) (lf 1130517864806744072) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 10268778631) (lf 8657838145) (lf 7674674278363839266836) (lf 10268778631)) (node (lf 1044936280432230564) (lf 131954482855966) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 9445602264933595545776) (lf 1080959578684112926) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8523604055) (lf 1130500273559961622) (lf 8523604055) (lf 8523604055))) (node (node (lf 5436219401) (lf 3211569) (lf 9445615762534310641702) (lf 5436219401)) (node (lf 7010555477762724118670) (lf 954870336271843392) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455614661) (lf 1144046258291195948) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 12348489755) (lf 15906676901) (lf 15906676901))) (node (node (lf 6715326495144419672198) (lf 3473761) (lf 134153572876356) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 6715326495137909162008) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040845521) (lf 1080987068085829686) (lf 16040845521) (lf 16040845521)) (node (lf 8855504637150434525356) (lf 1130538762775740532) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1335435) (lf 16577781975) (lf 8560226075896518934540) (lf 1335435)) (node (lf 10773348927599370608674) (lf 878288799225069596) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 532541) (lf 7895990175650529263644) (lf 532541) (lf 532541)) (node (lf 1108003719927611542) (lf 1130494775330652172) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1155085) (lf 3350935) (lf 90170020102166) (lf 1155085)) (node (lf 1417261) (lf 131952939393068) (lf 1417261) (lf 1417261)) (node (lf 42336097181701) (lf 9371810767442782191646) (lf 42336097181701) (lf 42336097181701)) (node (lf 12987084341976450695248) (lf 16845668388) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 46732801187861) (lf 3326265) (lf 9002839867066505691184) (lf 46732801187861)) (node (lf 16174686383) (lf 1008916274136809539) (lf 16174686383) (lf 16174686383)) (node (lf 1679563) (lf 8265042160611307880494) (lf 1679563) (lf 1679563)) (node (lf 16040927463) (lf 1062957274601717828) (lf 16040927463) (lf 16040927463))) (node (node (lf 3825410057) (lf 3195245) (lf 135253889826896) (lf 3825410057)) (node (lf 135802505322663) (lf 9371720692151699734552) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750395977) (lf 1080981571198697536) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 81372987424776) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 10000343173) (lf 140753999134952) (lf 90169483231246) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 1008895937198424092) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592303) (lf 8265006121918684200988) (lf 4362592303) (lf 4362592303)) (node (lf 1810587) (lf 1098963530625744908) (lf 1810587) (lf 1810587))) (node (node (lf 918828892453707914) (lf 3375389) (lf 127553416003606) (lf 918828892453707914)) (node (lf 130303739125901) (lf 819754099167117364) (lf 130303739125901) (lf 130303739125901)) (node (lf 7822338331541218279556) (lf 8264925065921484406828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 936839992360697894) (lf 1892581) (lf 1892581))) (node (node (lf 99516339626117) (lf 3342663) (lf 130853695766576) (lf 99516339626117)) (node (lf 1482805) (lf 1008922871206674499) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114947140) (lf 7896071253637961613364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145191) (lf 1153030364848504859) (lf 16175145191) (lf 16175145191))) (node (node (lf 1269907) (lf 3449251) (lf 140753461313646) (lf 1269907)) (node (lf 106115288719541) (lf 8264961083723387158552) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839167571) (lf 1080987069562224716) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 8707655911099364409352) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2617434119) (lf 70927023792239) (lf 108861181181966) (lf 2617434119)) (node (lf 11879637129) (lf 819744752982736926) (lf 11879637129) (lf 11879637129)) (node (lf 12819226783) (lf 1080981568782778396) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 1130531059349127182) (lf 6241820749) (lf 6241820749))) (node (node (lf 122893) (lf 3326245) (lf 127554355527716) (lf 122893)) (node (lf 1433647) (lf 878307492667850806) (lf 1433647) (lf 1433647)) (node (lf 15503777927) (lf 8265006130714777223212) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 936845489918836784) (lf 1876069) (lf 1876069))) (node (node (lf 47832447049751) (lf 3473749) (lf 130854232637496) (lf 47832447049751)) (node (lf 134702322573477) (lf 139654084190334) (lf 134702322573477) (lf 134702322573477)) (node (lf 130306960629957) (lf 7527136373262611120182) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 16846323828) (lf 15906726091) (lf 15906726091))) (node (node (lf 855771350710796430) (lf 3539327) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953526425) (lf 1080976070956122136) (lf 12953526425) (lf 12953526425)) (node (lf 102762974726246480931749908) (lf 698136016694919176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913395) (lf 135249057988616) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 155659) (lf 69826975260759) (lf 9445525676248111906828) (lf 155659)) (node (lf 6510092317) (lf 954870333587488792) (lf 6510092317) (lf 6510092317)) (node (lf 1564827) (lf 6641602571436743295004) (lf 1564827) (lf 1564827)) (node (lf 12618104422856248672278) (lf 1130531058946473992) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 110511187370117) (lf 141304358904033) (lf 107762072190996) (lf 110511187370117)) (node (lf 1044936280432214152) (lf 783720904101576748) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1153027620096901296) (lf 8264952079822667284510) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1843423) (lf 16845553686) (lf 1843423) (lf 1843423))) (node (node (lf 12013707411) (lf 3391797) (lf 9445669805729839185958) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 1008911880586788928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912455614601) (lf 7084369475098456277038) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041038983332) (lf 1130538758749208632) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7896026205551489900678) (lf 3195235) (lf 8707800060372300988486) (lf 7896026205551489900678)) (node (lf 65424767508503) (lf 7822131139562495524888) (lf 65424767508503) (lf 65424767508503)) (node (lf 13624729743) (lf 1080973874617188416) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 6493884492663606050824) (lf 1957999) (lf 1957999)))) (node (node (node (lf 7158066364012550996100) (lf 140204310323415) (lf 129751768203276) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 878297595318222876) (lf 11611185285) (lf 11611185285)) (node (lf 4094009373) (lf 7527082315773431414812) (lf 4094009373) (lf 4094009373)) (node (lf 761931) (lf 882790748511567884) (lf 761931) (lf 761931))) (node (node (lf 42334217805837) (lf 3178761) (lf 6789194535126662774806) (lf 42334217805837)) (node (lf 59926672416781) (lf 1144021519279570988) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115943859833552900) (lf 1080976071358775326) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709958095056) (lf 1071946881670430756) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 86321931657363) (lf 3506491) (lf 107763951239216) (lf 86321931657363)) (node (lf 132504104607917) (lf 954875276826345539) (lf 132504104607917) (lf 132504104607917)) (node (lf 1663115) (lf 8265096203806836424750) (lf 1663115) (lf 1663115)) (node (lf 16040911047) (lf 1130538759554515012) (lf 16040911047) (lf 16040911047))) (node (node (lf 101715094462601) (lf 3211631) (lf 8781713142954398154832) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 8264925054926368129048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1513262256791060552) (lf 1144046259633373248) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203773452463) (lf 7305586267904576503816) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 11074117765) (lf 140753999036600) (lf 7231916388498450808846) (lf 11074117765)) (node (lf 11745419399) (lf 131951864864796) (lf 11745419399) (lf 11745419399)) (node (lf 4228309023) (lf 7896107269240841109532) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 1153006726154289164) (lf 1826971) (lf 1826971))) (node (node (lf 3154239499) (lf 3490077) (lf 140747555733526) (lf 3154239499)) (node (lf 103915728511117) (lf 900818892459933748) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 7527082324569524437036) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1130531060959739942) (lf 1876131) (lf 1876131))) (node (node (lf 6641530511650192507012) (lf 3244363) (lf 8707908134668730171440) (lf 6641530511650192507012)) (node (lf 29140480991253) (lf 1144030862041055299) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827939107644646129676) (lf 1080973873811882036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145189) (lf 1044949473161969744) (lf 16175145189) (lf 16175145189))) (node (node (lf 85837127663780156267462668) (lf 3391869) (lf 9003074085033454960744) (lf 85837127663780156267462668)) (node (lf 12953526455) (lf 7527136356769936703512) (lf 12953526455) (lf 12953526455)) (node (lf 16309215443) (lf 1080987070099095636) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347121) (lf 8707691939896383438856) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 10134560903) (lf 14093889002892771967038) (lf 130851414065166) (lf 10134560903)) (node (lf 15637733513) (lf 878307491057238046) (lf 15637733513) (lf 15637733513)) (node (lf 1581121) (lf 1144046257217454108) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 1130534357884059662) (lf 6241755165) (lf 6241755165))) (node (node (lf 5435940873) (lf 3260711) (lf 135250937036836) (lf 5435940873)) (node (lf 61026184060967) (lf 1008906378532118582) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259987013) (lf 1080973873275011116) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 1130531061630828592) (lf 7047258149) (lf 7047258149))) (node (node (lf 118207768879251) (lf 3408215) (lf 7674737355146901635140) (lf 118207768879251)) (node (lf 101716973625493) (lf 6346382606463792283672) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898132676) (lf 1080969475899523126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742765) (lf 17181925504) (lf 7315742765) (lf 7315742765))) (node (node (lf 8191210140077751713934) (lf 878287699444989976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499763) (lf 9371900836136794882072) (lf 499763) (lf 499763)) (node (lf 134704470319253) (lf 1130485978969063432) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880275) (lf 78074720927756) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1204357) (lf 13798732086116386390070) (lf 8560117989505461846028) (lf 1204357)) (node (lf 794689) (lf 1008913529116033048) (lf 794689) (lf 794689)) (node (lf 2056371) (lf 7822194192156302082076) (lf 2056371) (lf 2056371)) (node (lf 118211661586583) (lf 1130538755527983112) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1006739467) (lf 17248952513) (lf 114359142055956) (lf 1006739467)) (node (lf 7181033515) (lf 878307491996762156) (lf 7181033515) (lf 7181033515)) (node (lf 614467) (lf 8264961087021922041886) (lf 614467) (lf 614467)) (node (lf 17114587351) (lf 1130538756467507222) (lf 17114587351) (lf 17114587351))) (node (node (lf 14161436819) (lf 3359031) (lf 134151559610406) (lf 14161436819)) (node (lf 3288719405) (lf 131954280783936) (lf 3288719405) (lf 3288719405)) (node (lf 128106595131529) (lf 1080963977804431406) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 936856480001851419) (lf 7047274567) (lf 7047274567))) (node (node (lf 13745439023113) (lf 3342691) (lf 130855172161606) (lf 13745439023113)) (node (lf 65424633159703) (lf 9371657641756916432920) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040845455) (lf 8265060184905422045248) (lf 16040845455) (lf 16040845455)) (node (lf 16175194347) (lf 8707493781512778776584) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2483101701) (lf 16577896633) (lf 9445777877827245113356) (lf 2483101701)) (node (lf 15369281669) (lf 864780749122306076) (lf 15369281669) (lf 15369281669)) (node (lf 12953559213) (lf 7379517370382741323804) (lf 12953559213) (lf 12953559213)) (node (lf 680011) (lf 10403020812) (lf 680011) (lf 680011))) (node (node (lf 112711552835723) (lf 3244301) (lf 7305739397988488773654) (lf 112711552835723)) (node (lf 90673421238059478307651620) (lf 900827139535339566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125908377215173) (lf 8265105202209998159902) (lf 125908377215173) (lf 125908377215173)) (node (lf 140752589652176) (lf 1153011673150554139) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 117108525670547) (lf 3408193) (lf 9445615768031868780592) (lf 117108525670547)) (node (lf 3691421747) (lf 1008918479804039244) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162635) (lf 1080981569990737966) (lf 59928820162635) (lf 59928820162635)) (node (lf 15503777959) (lf 13288128539) (lf 15503777959) (lf 15503777959))) (node (node (lf 101165338640532) (lf 3342703) (lf 134155988795496) (lf 101165338640532)) (node (lf 35737953558581) (lf 7527082313574408159256) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101206729) (lf 8265105225299742343240) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107241) (lf 7231862342004387381256) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13221798021) (lf 2056427) (lf 7674674275065304383502) (lf 13221798021)) (node (lf 100617059360903) (lf 774708756708950046) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341855) (lf 7822338307344378200092) (lf 8523341855) (lf 8523341855)) (node (lf 2056395) (lf 1130494775464869902) (lf 2056395) (lf 2056395))) (node (node (lf 10671480971) (lf 3440927) (lf 96768029491236) (lf 10671480971)) (node (lf 130304812884133) (lf 1008905279020490804) (lf 130304812884133) (lf 130304812884133)) (node (lf 12027736542807803314182) (lf 7084369473998944649260) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892515) (lf 1130534359494672422) (lf 1892515) (lf 1892515))) (node (node (lf 7822230220957683957892) (lf 3440973) (lf 9076680890955053170744) (lf 7822230220957683957892)) (node (lf 64325255864357) (lf 131955757334595) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886871749) (lf 1080976072835170356) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974505) (lf 1130538760359821392) (lf 1974505) (lf 1974505))) (node (node (lf 990878240020267148) (lf 3506557) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1515703) (lf 1080969473886257176) (lf 1515703) (lf 1515703)) (node (lf 1744981) (lf 9371954913417183887446) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 114358336749576) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 11208351879) (lf 9445881521099734106302) (lf 6789077440436839301140) (lf 11208351879)) (node (lf 12416491657) (lf 954870333990141982) (lf 12416491657) (lf 12416491657)) (node (lf 8657575985) (lf 7822194193255813709854) (lf 8657575985) (lf 8657575985)) (node (lf 15101304989) (lf 1130500273425743892) (lf 15101304989) (lf 15101304989))) (node (node (lf 106505) (lf 3391789) (lf 7231916401692590342182) (lf 106505)) (node (lf 61026049777679) (lf 900825489529700416) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 1080976072298299436) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 1130534360165761072) (lf 7852564517) (lf 7852564517))) (node (node (lf 100615582834823) (lf 3539287) (lf 9076689904751377694788) (lf 100615582834823)) (node (lf 134702322458773) (lf 7526974227183351070744) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854107422429315212) (lf 8265042165009354391606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 1130537662458789992) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6509813789) (lf 774702703288090648) (lf 6509813789) (lf 6509813789)) (node (lf 516139) (lf 9371954879332323426328) (lf 516139) (lf 516139)) (node (lf 134704470204565) (lf 792718755695558664) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 7674512144379207122956) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1204359) (lf 16577880247) (lf 8707745985290935238668) (lf 1204359)) (node (lf 1368227) (lf 1143997876692082712) (lf 1368227) (lf 1368227)) (node (lf 9224227824150015983770) (lf 6641611578635998052380) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804116066455) (lf 1130484879725854732) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 13624254603) (lf 3187075) (lf 140747421515796) (lf 13624254603)) (node (lf 11745452171) (lf 963864884029186092) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 7822284265248361283614) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 792723704772952100) (lf 17114587295) (lf 17114587295))) (node (node (lf 29139004497941) (lf 3522871) (lf 7231952435987167510576) (lf 29139004497941)) (node (lf 11879702701) (lf 1144021520621748288) (lf 11879702701) (lf 11879702701)) (node (lf 1044949476249747592) (lf 7896071250339426730030) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927719) (lf 13154607172) (lf 7449927719) (lf 7449927719))) (node (node (lf 31337759301641) (lf 3260777) (lf 127557308317776) (lf 31337759301641)) (node (lf 93696104730988573316399126) (lf 7822194189957278826520) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1071978771065159822) (lf 8265096213702441074752) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192058031) (lf 8707502788712033533960) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 2483200005) (lf 17248985321) (lf 6789068429939049660430) (lf 2483200005)) (node (lf 1368103) (lf 918820090991370268) (lf 1368103) (lf 1368103)) (node (lf 12684992669) (lf 7379562406379015110684) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 1062934733606715404) (lf 1827037) (lf 1827037))) (node (node (lf 112711552966797) (lf 3457297) (lf 8707691947592964833302) (lf 112711552966797)) (node (lf 97318390292645) (lf 131953073610798) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111747289221) (lf 1144046257351671838) (lf 117111747289221) (lf 117111747289221)) (node (lf 827427) (lf 1130504672680280102) (lf 827427) (lf 827427))) (node (node (lf 117108525703317) (lf 3227973) (lf 8707800048277673082928) (lf 117108525703317)) (node (lf 12282388627) (lf 1144026463994478659) (lf 12282388627) (lf 12282388627)) (node (lf 59928820162629) (lf 7379517383576880857140) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353597059760200) (lf 1062958374113345606) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 237595) (lf 3162487) (lf 134156257230956) (lf 237595)) (node (lf 1405158271937331252) (lf 1080962876816392216) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 132506252353741) (lf 1080980472492359756) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363561) (lf 91268592222216) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 2617319431) (lf 1711438234930348092) (lf 8707745986390446866446) (lf 2617319431)) (node (lf 12416508069) (lf 878297595452440606) (lf 12416508069) (lf 12416508069)) (node (lf 17114341567) (lf 9371864809538799108124) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 1130511268139532302) (lf 6510321749) (lf 6510321749))) (node (node (lf 11745222791) (lf 3195173) (lf 7305793448880598712356) (lf 11745222791)) (node (lf 8707655931444491223180) (lf 1144013269854871604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15503794375) (lf 1080963977670213676) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 828759092217905179) (lf 1990851) (lf 1990851))) (node (node (lf 30238650343447) (lf 3244369) (lf 114361557975096) (lf 30238650343447)) (node (lf 93091568025198314593337364) (lf 131956428505155) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724033677) (lf 1080987067951611956) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 15838961772) (lf 7449976939) (lf 7449976939))) (node (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 1080973871932833816) (lf 12953526453) (lf 12953526453)) (node (lf 12544308438262509879364) (lf 138004682096667) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8892402629997261095088) (lf 127552476479496) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13356032135) (lf 2105473) (lf 7231916391796985692180) (lf 13356032135)) (node (lf 15637881009) (lf 1008893184392585246) (lf 15637881009) (lf 15637881009)) (node (lf 106115557171377) (lf 6715398556030482104350) (lf 106115557171377) (lf 106115557171377)) (node (lf 1008927826794610844) (lf 1044920335634071572) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 663565) (lf 3359023) (lf 7231952430489609371686) (lf 663565)) (node (lf 96218744414351) (lf 918839882200670272) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729796874249) (lf 8265105209906579554348) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 882806692436803640) (lf 15638241477) (lf 15638241477))) (node (node (lf 118208171532435) (lf 3473755) (lf 9445669822222513602628) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 1080949682676662296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027415695) (lf 8265096208204882935862) (lf 14027415695) (lf 14027415695)) (node (lf 132507057627309) (lf 1130537662727225452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 532511) (lf 878301993096364056) (lf 532511) (lf 532511)) (node (lf 11584834534455200006170) (lf 7084261378811794538524) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1098995421161226388) (lf 1130511267736879112) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724904574675183108148) (lf 82472767504396) (lf 13724904574675183108148) (lf 13724904574675183108148)))))) (node (node (node (node (node (lf 155653) (lf 16443416757) (lf 6789194529629104635916) (lf 155653)) (node (lf 6509797401) (lf 918817891968114712) (lf 6509797401) (lf 6509797401)) (node (lf 2056381) (lf 8264852999531353325596) (lf 2056381) (lf 2056381)) (node (lf 65426780905495) (lf 9127026696) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 110511187370119) (lf 17249067249) (lf 101165002326036) (lf 110511187370119)) (node (lf 1044931881714614408) (lf 1144003926154002462) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1153027620231151800) (lf 9371729702649489375262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6376054815) (lf 1130511268676403222) (lf 6376054815) (lf 6376054815))) (node (node (lf 663601) (lf 3244337) (lf 108862791794726) (lf 663601)) (node (lf 8781505959783715651750) (lf 963875884313002048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595147973) (lf 7084360467899201519662) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 16845832248) (lf 16443547845) (lf 16443547845))) (node (node (lf 7895918115861830975622) (lf 3490145) (lf 135253084520516) (lf 7895918115861830975622)) (node (lf 31339772796951) (lf 7084261376612771282968) (lf 31339772796951) (lf 31339772796951)) (node (lf 14966988943) (lf 9371954895824997842998) (lf 14966988943) (lf 14966988943)) (node (lf 1080994218401956012) (lf 1153055653616320539) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 1597579) (lf 16577781943) (lf 8707800028486463782924) (lf 1597579)) (node (lf 10773348923200854310916) (lf 774708756574732316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4094074925) (lf 8264925057125391384604) (lf 4094074925) (lf 4094074925)) (node (lf 1108007568553853078) (lf 792718755963994124) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 3020136461) (lf 3449251) (lf 6494001593950499291158) (lf 3020136461)) (node (lf 59926403964965) (lf 131952938606636) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734143692805) (lf 8265042151815214858270) (lf 46734143692805) (lf 46734143692805)) (node (lf 141302345490641) (lf 1044925283906158628) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 83417800140907063963435012) (lf 3359035) (lf 9076626843361478115376) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 1008916280780783688) (lf 132504104607919) (lf 132504104607919)) (node (lf 15772262603) (lf 1080973873409228846) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 1130533261996294212) (lf 16577798375) (lf 16577798375))) (node (node (lf 10330428896601853558792) (lf 3244397) (lf 140751448047696) (lf 10330428896601853558792)) (node (lf 135801968320663) (lf 6641611576436974796824) (lf 135801968320663) (lf 135801968320663)) (node (lf 5436448841) (lf 9371909865326282195008) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485231) (lf 8707529810309797806088) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 11074084997) (lf 1153056760913526968) (lf 7231871352502177021966) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 1008892084880957468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592287) (lf 1080969474154692636) (lf 4362592287) (lf 4362592287)) (node (lf 1827027) (lf 1130537656284774412) (lf 1827027) (lf 1827027))) (node (node (lf 7527046286980775231620) (lf 3391773) (lf 129752439291926) (lf 7527046286980775231620)) (node (lf 103915728511141) (lf 864790095440904244) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412634141899923931268) (lf 1080959579623637036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 1130517866820010022) (lf 1925349) (lf 1925349))) (node (node (lf 117108525670533) (lf 3375433) (lf 134152230699056) (lf 117108525670533)) (node (lf 31339638579237) (lf 131955623747668) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344237589254090412032012) (lf 8265006135112823734324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404873) (lf 13959299099) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1269899) (lf 3187075) (lf 140753863966836) (lf 1269899)) (node (lf 12416639157) (lf 1080963976328036376) (lf 12416639157) (lf 12416639157)) (node (lf 14430150867) (lf 9371954907919625748556) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 9445525674049088651272) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4764917767) (lf 14093889002893308969054) (lf 9445669792535699652622) (lf 4764917767)) (node (lf 15637815463) (lf 819741998096760862) (lf 15637815463) (lf 15637815463)) (node (lf 17114325167) (lf 9371909845535072895004) (lf 17114325167) (lf 17114325167)) (node (lf 761941) (lf 1062934733740933134) (lf 761941) (lf 761941))) (node (node (lf 3288457229) (lf 3162407) (lf 129753378816036) (lf 3288457229)) (node (lf 26941189349415) (lf 900827140072210486) (lf 26941189349415) (lf 26941189349415)) (node (lf 8486466154191170060422) (lf 1080969475228434476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 1130517867491098672) (lf 7315726437) (lf 7315726437))) (node (node (lf 84023517546404981246148614) (lf 3490133) (lf 135252279214136) (lf 84023517546404981246148614)) (node (lf 134702322573461) (lf 139654083887171) (lf 134702322573461) (lf 134702322573461)) (node (lf 121509793800333) (lf 7822284278442500816950) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 16509747227) (lf 16040943787) (lf 16040943787))) (node (node (lf 999886538786652302) (lf 107212852977692) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581241) (lf 7896161310237346398232) (lf 1581241) (lf 1581241)) (node (lf 12544308438262509764628) (lf 1130481580922486792) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577896691) (lf 140746616209416) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826975260727) (lf 7231952416195958210572) (lf 77978150488493595035746308)) (node (lf 532505) (lf 963853888912908312) (lf 532505) (lf 532505)) (node (lf 2056383) (lf 7084324429206577840156) (lf 2056383) (lf 2056383)) (node (lf 12618104419007622332438) (lf 1062934733338279944) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 13490004101) (lf 141304358904001) (lf 9445615752638705991700) (lf 13490004101)) (node (lf 1400875) (lf 878297596391964716) (lf 1400875) (lf 1400875)) (node (lf 1597507) (lf 1080962877219045406) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 1130531059885998102) (lf 17114603743) (lf 17114603743))) (node (node (lf 14161191059) (lf 3424565) (lf 127554489745446) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 1008911876090257472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595147913) (lf 7379517380278345973806) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 891820483057057819) (lf 1892455) (lf 1892455))) (node (node (lf 7896026205551422750854) (lf 3228003) (lf 9445669823322025230406) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 7895918115857467949080) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040681615) (lf 9371846814931498893376) (lf 16040681615) (lf 16040681615)) (node (lf 69826438324271) (lf 6789032397843495747592) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1089541) (lf 9372058511608756486326) (lf 130851279847436) (lf 1089541)) (node (lf 15369347237) (lf 819744752848519196) (lf 15369347237) (lf 15369347237)) (node (lf 499757) (lf 8264952078723155656732) (lf 499757) (lf 499757)) (node (lf 761883) (lf 891797947766325260) (lf 761883) (lf 761883))) (node (node (lf 81000834017453136196747268) (lf 3260681) (lf 96767089967126) (lf 81000834017453136196747268)) (node (lf 59927477723173) (lf 878301994572759086) (lf 59927477723173) (lf 59927477723173)) (node (lf 117111747322053) (lf 9371864810638310735902) (lf 117111747322053) (lf 117111747322053)) (node (lf 140752589668572) (lf 1130534359360454692) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 99516071190675) (lf 3522875) (lf 8707746005082144538672) (lf 99516071190675)) (node (lf 16174817457) (lf 963882476215304259) (lf 16174817457) (lf 16174817457)) (node (lf 15772246155) (lf 1080980470479093806) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 1153059506470518852) (lf 16040911015) (lf 16040911015))) (node (node (lf 101715094446217) (lf 3244399) (lf 9445795929609149972560) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 1080959578281459736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027432137) (lf 1080976074177347656) (lf 14027432137) (lf 14027432137)) (node (lf 16040911023) (lf 82472499068936) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 13221601413) (lf 140753864818872) (lf 96766553096206) (lf 13221601413)) (node (lf 15503581351) (lf 131954482839580) (lf 15503581351) (lf 15503581351)) (node (lf 8523341879) (lf 8265042150715703230492) (lf 8523341879) (lf 8523341879)) (node (lf 1728715) (lf 738675560569667598) (lf 1728715) (lf 1728715))) (node (node (lf 3154370575) (lf 3522845) (lf 9445831926520331796502) (lf 3154370575)) (node (lf 130304812916909) (lf 918833285130903604) (lf 130304812916909) (lf 130304812916909)) (node (lf 56630687899719) (lf 7822230229749414133804) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925351) (lf 1062940781927301158) (lf 1925351) (lf 1925351))) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 9445840948013237714992) (lf 7822122132367603810436)) (node (lf 64324987412517) (lf 1008923975214694486) (lf 64324987412517) (lf 64324987412517)) (node (lf 100344827939109294114897932) (lf 9371846808334429126708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241481) (lf 1130531063778312272) (lf 15638241481) (lf 15638241481))) (node (node (lf 103914386137229) (lf 3416479) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288719513) (lf 7822284261949826400280) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430134419) (lf 9371954912317672259668) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 107761266884616) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11208302727) (lf 14093884494345342271550) (lf 135249460641806) (lf 11208302727)) (node (lf 12416589989) (lf 918823944785068062) (lf 12416589989) (lf 12416589989)) (node (lf 4362543153) (lf 6420241643651337650206) (lf 4362543153) (lf 4362543153)) (node (lf 761885) (lf 1130538755930636302) (lf 761885) (lf 761885))) (node (node (lf 401423) (lf 3309863) (lf 140748495257636) (lf 401423)) (node (lf 61026184060943) (lf 131953610481718) (lf 61026184060943) (lf 61026184060943)) (node (lf 40136939708425) (lf 9371846803936382615596) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 1062946279485440048) (lf 7315693637) (lf 7315693637))) (node (node (lf 87421443301511) (lf 3424599) (lf 108864805060676) (lf 87421443301511)) (node (lf 134702591025317) (lf 6641530511643681980440) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117504253868195217548) (lf 9371810780636921724982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 1062977065811017832) (lf 7315497005) (lf 7315497005))) (node (node (lf 2080612377) (lf 734173610880778264) (lf 2080612377) (lf 2080612377)) (node (lf 499755) (lf 8265105198911463276568) (lf 499755) (lf 499755)) (node (lf 134705007206597) (lf 738675560167014408) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 8707502790911056789516) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1335429) (lf 13798700558169410289718) (lf 8707691942095406694412) (lf 1335429)) (node (lf 303139) (lf 131952335323160) (lf 303139) (lf 303139)) (node (lf 1400987) (lf 7895981168451274506268) (lf 1400987) (lf 1400987)) (node (lf 135804116164759) (lf 1153059502443986952) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 5033271307) (lf 17248821441) (lf 127553281785876) (lf 5033271307)) (node (lf 11745468587) (lf 900827139401121836) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 1080963976730689566) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 1153006726825377814) (lf 14967038111) (lf 14967038111))) (node (node (lf 7748434236364146507923) (lf 3408183) (lf 140748629475366) (lf 7748434236364146507923)) (node (lf 4362477615) (lf 131954483134528) (lf 4362477615) (lf 4362477615)) (node (lf 1044949476249747652) (lf 9371765740242601426990) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274535) (lf 936856485035114564) (lf 7047274535) (lf 7047274535))) (node (node (lf 31337759301653) (lf 3178857) (lf 134153707094086) (lf 31337759301653)) (node (lf 93694038668630720082395158) (lf 7084324427007554584600) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1071978771065159878) (lf 1080976073640476736) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507192090799) (lf 9445363544462503018504) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 4630585349) (lf 17249001705) (lf 9445795892225754628108) (lf 4630585349)) (node (lf 99517413499013) (lf 864776894858919964) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559197) (lf 7527091322972686172188) (lf 12953559197) (lf 12953559197)) (node (lf 679963) (lf 16845471756) (lf 679963) (lf 679963))) (node (node (lf 95118293049477) (lf 3244303) (lf 7674674279463350894614) (lf 95118293049477)) (node (lf 90673421184014633310388236) (lf 918841538044854318) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117111478853765) (lf 1080981568916996126) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 1153059504323035172) (lf 843877) (lf 843877))) (node (node (lf 117110136283283) (lf 3522881) (lf 108863462883376) (lf 117110136283283)) (node (lf 12282405043) (lf 131955086876748) (lf 12282405043) (lf 12282405043)) (node (lf 59928551710789) (lf 1080987067548958766) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 13288824902) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 828746454143238280) (lf 3482023) (lf 135255500439656) (lf 828746454143238280)) (node (lf 31339772813337) (lf 7822230218754297856024) (lf 31339772813337) (lf 31339772813337)) (node (lf 16174948553) (lf 1080987069293789256) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363565) (lf 90169080578056) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 7231862348606289805445) (lf 8658002029) (lf 101164599672846) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 774706001822973982) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 7896125283639350624284) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 792718756098211854) (lf 1663131) (lf 1663131))) (node (node (lf 11745222795) (lf 3473695) (lf 9445525689442251440164) (lf 11745222795)) (node (lf 130303739076749) (lf 131953476263988) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 7379517379178834346028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 1130537658029604902) (lf 1990891) (lf 1990891))) (node (node (lf 7822230220957885309060) (lf 3457357) (lf 9445615772429915291704) (lf 7822230220957885309060)) (node (lf 64325255864341) (lf 131955758227542) (lf 64325255864341) (lf 64325255864341)) (node (lf 112713566560397) (lf 8265096207105371308084) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145161) (lf 15570108443) (lf 16175145161) (lf 16175145161))) (node (node (lf 990895282651873428) (lf 3539325) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12416639129) (lf 9371810764144247308312) (lf 12416639129) (lf 12416639129)) (node (lf 64327135158341) (lf 1144046261109768278) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419117745) (lf 8707800026287440527368) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 13355835527) (lf 9445881521099733975230) (lf 82473304375316) (lf 13355835527)) (node (lf 15637880997) (lf 963857187447791646) (lf 15637880997) (lf 15637880997)) (node (lf 96718788228421268288241712) (lf 8264916051025648255006) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 14832804045) (lf 936833944576983060) (lf 14832804045) (lf 14832804045))) (node (node (lf 3288440841) (lf 3457325) (lf 96768163708966) (lf 3288440841)) (node (lf 91276186993368266130636814) (lf 900825483422752832) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729796874309) (lf 8265096202707324796972) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 1130537658700693552) (lf 6778560549) (lf 6778560549))) (node (node (lf 118207768879239) (lf 3359067) (lf 9445624786226239815748) (lf 118207768879239)) (node (lf 6936804533563976614036) (lf 7822122132363240767512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8707854109071898083468) (lf 1080973873946099766) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 1130538761970434152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 253977) (lf 810731500307120152) (lf 253977) (lf 253977)) (node (lf 516123) (lf 1144046256949018648) (lf 516123) (lf 516123)) (node (lf 1098999269653364932) (lf 1130500272620437512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852679221) (lf 81373255860236) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 1335431) (lf 17114783975) (lf 7674737324360576057356) (lf 1335431)) (node (lf 1400995) (lf 1144021517937393688) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 6715398554930970476572) (lf 1548349) (lf 1548349)) (node (lf 1108007568553951430) (lf 738675560435449868) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 11476787339) (lf 3195139) (lf 8707908119275567382548) (lf 11476787339)) (node (lf 15772016811) (lf 1008900885470511148) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 7896071241543333707806) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 882795697320525860) (lf 1843297) (lf 1843297))) (node (node (lf 46731190542357) (lf 3178809) (lf 7674674293757002055728) (lf 46731190542357)) (node (lf 106114751783085) (lf 918844280247222339) (lf 106114751783085) (lf 106114751783085)) (node (lf 1044949476249731208) (lf 8265006131814288850990) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986798663) (lf 16845930564) (lf 7986798663) (lf 7986798663))) (node (node (lf 1677893641) (lf 3309929) (lf 129756331606096) (lf 1677893641)) (node (lf 135802102669463) (lf 7895981166252251250712) (lf 135802102669463) (lf 135802102669463)) (node (lf 1071978771065127054) (lf 1080980471687053376) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114734831) (lf 6493920521460625080328) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 4630683653) (lf 17248985273) (lf 6789077437138304417806) (lf 4630683653)) (node (lf 30239724199943) (lf 918841536836894748) (lf 30239724199943) (lf 30239724199943)) (node (lf 864795044384964764) (lf 7527136358968959959068) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1810643) (lf 1130533258238197772) (lf 1810643) (lf 1810643))) (node (node (lf 774704907278172292) (lf 3277077) (lf 107762206408726) (lf 774704907278172292)) (node (lf 97318390292621) (lf 131953072824366) (lf 97318390292621) (lf 97318390292621)) (node (lf 125907840311429) (lf 7084333445201925619756) (lf 125907840311429) (lf 125907840311429)) (node (lf 942183) (lf 882796796832153638) (lf 942183) (lf 942183))) (node (node (lf 99516071190661) (lf 3293509) (lf 9445669811227397324848) (lf 99516071190661)) (node (lf 16308953267) (lf 1144026468625399884) (lf 16308953267) (lf 16308953267)) (node (lf 44535388872717) (lf 8264961099116549947444) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059760200) (lf 1130533262130511942) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 253979) (lf 3252619) (lf 135255768875116) (lf 253979)) (node (lf 1405154423445291032) (lf 9371756720948718764056) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 132506252353737) (lf 9371900864724097204300) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 9445480638052814864392) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4764803079) (lf 1711438234393477180) (lf 8781532962685419290638) (lf 4764803079)) (node (lf 11208532105) (lf 810737553727979550) (lf 11208532105) (lf 11208532105)) (node (lf 12819292335) (lf 8265096193911231774748) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 1130512367651176462) (lf 6510321741) (lf 6510321741))) (node (node (lf 11745353871) (lf 3227941) (lf 107763145932836) (lf 11745353871)) (node (lf 8707709976289488486540) (lf 1144021519816441908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490512007) (lf 7527136367765052981292) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 882802294390292528) (lf 1990819) (lf 1990819))) (node (node (lf 47830836387863) (lf 3375445) (lf 9002947957855609290808) (lf 47830836387863)) (node (lf 93091568025196665124454420) (lf 131956429316192) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130306960662733) (lf 9371954894725486215220) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315742795) (lf 16846258284) (lf 7315742795) (lf 7315742795))) (node (node (lf 2080563215) (lf 3441023) (lf 2080563215) (lf 2080563215)) (node (lf 12416622745) (lf 7822338305145354944536) (lf 12416622745) (lf 12416622745)) (node (lf 12544200348022960848916) (lf 138005084799003) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445818464107209818288) (lf 129751499767816) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1122313) (lf 8658083937) (lf 96766955749396) (lf 1122313)) (node (lf 15637815433) (lf 1008913529518686238) (lf 15637815433) (lf 15637815433)) (node (lf 141300197728433) (lf 7084333437505344225310) (lf 141300197728433) (lf 141300197728433)) (node (lf 6510338135) (lf 1071941933398343700) (lf 6510338135) (lf 6510338135))) (node (node (lf 5436219405) (lf 3408175) (lf 101166210285606) (lf 5436219405)) (node (lf 131403384971407) (lf 918841539252813888) (lf 131403384971407) (lf 131403384971407)) (node (lf 12101424440460528091144) (lf 1080981569856520236) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638241445) (lf 1130512370469748792) (lf 15638241445) (lf 15638241445))) (node (node (lf 100615985488007) (lf 3318163) (lf 127556503011396) (lf 100615985488007)) (node (lf 9002857884217955877012) (lf 9371648634557661675544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966988999) (lf 1080980471015964726) (lf 14966988999) (lf 14966988999)) (node (lf 130307497500845) (lf 1153059509154873452) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 794655) (lf 864780748853870616) (lf 794655) (lf 794655)) (node (lf 1564861) (lf 7379409283991684235292) (lf 1564861) (lf 1564861)) (node (lf 9003002017000365523092) (lf 891797947497889800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 6789140486433576091660) (lf 16443662549) (lf 16443662549)))))) (node (node (node (node (node (lf 155655) (lf 1103514964915290292) (lf 7674638245168773726220) (lf 155655)) (node (lf 532509) (lf 918841536568459288) (lf 532509) (lf 532509)) (node (lf 1564851) (lf 1080950782456741916) (lf 1564851) (lf 1564851)) (node (lf 12618104422856248672326) (lf 10402988040) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 13490004103) (lf 17249067233) (lf 8707691946493453205524) (lf 13490004103)) (node (lf 1044936279761125512) (lf 1144001175226966046) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1153027620231151792) (lf 7084360459103108497438) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8523603999) (lf 1130512368188047382) (lf 8523603999) (lf 8523603999))) (node (node (lf 10035389090457404407816) (lf 3326257) (lf 114360350015526) (lf 10035389090457404407816)) (node (lf 8781442908838841073806) (lf 963875879145463872) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 110514274869385) (lf 8264952088618760306734) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 1130534360702631992) (lf 16443547813) (lf 16443547813))) (node (node (lf 7896026205551489900690) (lf 3514795) (lf 140750642741316) (lf 7896026205551489900690)) (node (lf 31339772698647) (lf 7379409281792660979736) (lf 31339772698647) (lf 31339772698647)) (node (lf 16040730767) (lf 1144046258962284598) (lf 16040730767) (lf 16040730767)) (node (lf 1067481769849749676) (lf 1153055655428358260) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1335443) (lf 16577650871) (lf 9445669791436188024844) (lf 1335443)) (node (lf 10773348927598900822020) (lf 774704902311346204) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4094074909) (lf 1080959578549895196) (lf 4094074909) (lf 4094074909)) (node (lf 9076798001593970114710) (lf 1130500272888872972) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 5167620109) (lf 3514795) (lf 7305658333195195957270) (lf 5167620109)) (node (lf 26941055082509) (lf 131954482970668) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 1080973872335487006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474257) (lf 1062939682415673380) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 83418980840616371656237074) (lf 3391803) (lf 9445561724836340236336) (lf 83418980840616371656237074)) (node (lf 12953460909) (lf 131954818703432) (lf 12953460909) (lf 12953460909)) (node (lf 13758980235) (lf 8265060175009817395246) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 1071964473856475204) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122774184073) (lf 3309933) (lf 8707908152260916215888) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 7084333434206809341976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510223437) (lf 1080987068756918336) (lf 6510223437) (lf 6510223437)) (node (lf 16040943791) (lf 6124994647185017716744) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13221568645) (lf 140753999134904) (lf 91268994875406) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 1008913529384468508) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523358271) (lf 9371810766343270563868) (lf 8523358271) (lf 8523358271)) (node (lf 1827019) (lf 1107970729880502284) (lf 1827019) (lf 1827019))) (node (node (lf 918828892453707908) (lf 3440925) (lf 134150485868566) (lf 918828892453707908)) (node (lf 97318390243469) (lf 864790088998453300) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670170696942895236) (lf 7084360466799689891884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 11141341222) (lf 1990885) (lf 1990885))) (node (node (lf 117110136348821) (lf 3408201) (lf 135251742343216) (lf 117110136348821)) (node (lf 31339638579221) (lf 131955623100483) (lf 31339638579221) (lf 31339638579221)) (node (lf 100344827885064449117683724) (lf 1080969475765305396) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257865) (lf 13959913552) (lf 15638257865) (lf 15638257865))) (node (node (lf 1286173) (lf 3219847) (lf 140753998184566) (lf 1286173)) (node (lf 101717107974297) (lf 9371765728147973521432) (lf 101717107974297) (lf 101717107974297)) (node (lf 16309199059) (lf 1144046260438679628) (lf 16309199059) (lf 16309199059)) (node (lf 132507057856721) (lf 7674674271766769500168) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4765048839) (lf 14093889002893308969022) (lf 127552879132686) (lf 4765048839)) (node (lf 12416508041) (lf 864780749256523806) (lf 12416508041) (lf 12416508041)) (node (lf 17114325151) (lf 1080987066340999196) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 1130533258372415502) (lf 6241820701) (lf 6241820701))) (node (node (lf 122889) (lf 3211559) (lf 130852890460196) (lf 122889)) (node (lf 61026184060971) (lf 918834384642531382) (lf 61026184060971) (lf 61026184060971)) (node (lf 1646665) (lf 9371810775139363586092) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 11812429872) (lf 7852597349) (lf 7852597349))) (node (node (lf 87421443301523) (lf 3539285) (lf 140749837434936) (lf 87421443301523)) (node (lf 103916265447573) (lf 139654084452478) (lf 103916265447573) (lf 103916265447573)) (node (lf 130305886822541) (lf 7896071254737473241142) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 16846340214) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 999903581552459926) (lf 734172511369134104) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953526425) (lf 8265096191712208519192) (lf 12953526425) (lf 12953526425)) (node (lf 134704470319301) (lf 698139315229851656) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 9445831918823750402056) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1106053) (lf 69826975162455) (lf 7305739392490930634764) (lf 1106053)) (node (lf 794649) (lf 1008895936929988632) (lf 794649) (lf 794649)) (node (lf 1466539) (lf 7379472334386467536924) (lf 1466539) (lf 1466539)) (node (lf 103367511432038389123694614) (lf 1071941932593037320) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 13490135177) (lf 141304358772929) (lf 108861583835156) (lf 13490135177)) (node (lf 3154485291) (lf 864785697394393132) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 7084369466302363254814) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 1130533258909286422) (lf 15101321375) (lf 15101321375))) (node (node (lf 12013723795) (lf 3506485) (lf 129753513033766) (lf 12013723795)) (node (lf 1450033) (lf 1008913531800387648) (lf 1450033) (lf 1450033)) (node (lf 128107132035269) (lf 7822239238048180518958) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 891820488761327684) (lf 7449944167) (lf 7449944167))) (node (node (lf 1253401) (lf 3260771) (lf 127556637229126) (lf 1253401)) (node (lf 65424633258023) (lf 8264852997332330070040) (lf 65424633258023) (lf 65424633258023)) (node (lf 14966907023) (lf 7822338327135587500096) (lf 14966907023) (lf 14966907023)) (node (lf 1648378493627318318) (lf 7674476113383164837896) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 872488965) (lf 17249001717) (lf 135249326424076) (lf 872488965)) (node (lf 12148056197) (lf 819740898585133084) (lf 12148056197) (lf 12148056197)) (node (lf 499741) (lf 1080962877084827676) (lf 499741) (lf 499741)) (node (lf 778323) (lf 1130512367516958732) (lf 778323) (lf 778323))) (node (node (lf 95118293049483) (lf 3293449) (lf 9076590800270807924758) (lf 95118293049483)) (node (lf 59926403915789) (lf 864786796906020910) (lf 59926403915789) (lf 59926403915789)) (node (lf 125907840344261) (lf 8265096195010743402526) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942032) (lf 1130537657895387172) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 117108257235091) (lf 3350935) (lf 9002893910262034235440) (lf 117108257235091)) (node (lf 1080969475564880044) (lf 1008918477656555596) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1679437) (lf 9371900848231422787630) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 936857584546742342) (lf 16577781959) (lf 16577781959))) (node (node (lf 828746454143238280) (lf 3285391) (lf 129757942218856) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 7084360455804573614104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101206733) (lf 8265096218100487585864) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 8707538817509052563464) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 11074183301) (lf 2089211) (lf 8707655914397899292686) (lf 11074183301)) (node (lf 12282290311) (lf 1144000075715338268) (lf 12282290311) (lf 12282290311)) (node (lf 4228243487) (lf 1080973872201269276) (lf 4228243487) (lf 4228243487)) (node (lf 2056403) (lf 1130493675953225742) (lf 2056403) (lf 2056403))) (node (node (lf 9961448981879698046982) (lf 3359007) (lf 91270471270436) (lf 9961448981879698046982)) (node (lf 130304007577741) (lf 963869282075697204) (lf 130304007577741) (lf 130304007577741)) (node (lf 47833655336967) (lf 8264952087519248678956) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990887) (lf 1130533259983028262) (lf 1990887) (lf 1990887))) (node (node (lf 7822230220957885309074) (lf 3375437) (lf 7305793459875714990136) (lf 7822230220957885309074)) (node (lf 64324987412501) (lf 1008923970718318659) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724082885) (lf 7822338320538517733428) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908965) (lf 1062963871671484496) (lf 1908965) (lf 1908965))) (node (node (lf 121506572181645) (lf 3441021) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526455) (lf 7896071238244798824472) (lf 12953526455) (lf 12953526455)) (node (lf 16309182611) (lf 1144046260975550548) (lf 16309182611) (lf 16309182611)) (node (lf 141303419314385) (lf 9445615746041636225032) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 13355786375) (lf 141304358953199) (lf 140747018862606) (lf 13355786375)) (node (lf 11879620745) (lf 918821190502998046) (lf 11879620745) (lf 11879620745)) (node (lf 70922862534705) (lf 7084324430306089467934) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101305045) (lf 747682760227078164) (lf 15101305045) (lf 15101305045))) (node (node (lf 663567) (lf 3326247) (lf 8707908128071660404772) (lf 663567)) (node (lf 61026049810471) (lf 131954483052598) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874311) (lf 7896125292435443646508) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 1130533260654116912) (lf 7315693605) (lf 7315693605))) (node (node (lf 100615985504407) (lf 3473751) (lf 8781541999571487998020) (lf 100615985504407)) (node (lf 103915996881045) (lf 7084252369413516525592) (lf 103915996881045) (lf 103915996881045)) (node (lf 8707800064226900869260) (lf 7527172402059630149686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429720636300764741676) (lf 1130533264412213352) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 253981) (lf 711652308504789016) (lf 253981) (lf 253981)) (node (lf 499739) (lf 1080981568514342936) (lf 499739) (lf 499739)) (node (lf 121510330671253) (lf 1130493675550572552) (lf 121510330671253) (lf 121510330671253)) (node (lf 16309182643) (lf 6493920523659648335884) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1597573) (lf 17114783987) (lf 7674728317161321299980) (lf 1597573)) (node (lf 319523) (lf 131951596429336) (lf 319523) (lf 319523)) (node (lf 2056363) (lf 8264916049926136627228) (lf 2056363) (lf 2056363)) (node (lf 135804653068487) (lf 698136016963354636) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 9597722763) (lf 141303419248833) (lf 129752305074196) (lf 9597722763)) (node (lf 11611234443) (lf 918828892922937388) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 7379562407478526738462) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 747687708499165220) (lf 2089183) (lf 2089183))) (node (node (lf 1220629) (lf 3424567) (lf 8707908129171172032550) (lf 1220629)) (node (lf 4362477613) (lf 1144019869408149568) (lf 4362477613) (lf 4362477613)) (node (lf 936859236700815496) (lf 7527136368864564609070) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986864231) (lf 1130517868833275972) (lf 7986864231) (lf 7986864231))) (node (node (lf 1677910025) (lf 3211625) (lf 135253218738246) (lf 1677910025)) (node (lf 93696104730989123407855654) (lf 7379472332187444281368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999913480043151502) (lf 9371864829330008408128) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 140203907735783) (lf 6493893499862860808200) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 2483134469) (lf 17249001657) (lf 9445831921022773657612) (lf 2483134469)) (node (lf 125906229502117) (lf 878307490923020316) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 8264961085922410414108) (lf 12685058221) (lf 12685058221)) (node (lf 614427) (lf 1044920335097200652) (lf 614427) (lf 614427))) (node (node (lf 112710479093893) (lf 3375377) (lf 101165136543766) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 1008901984982138926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125907571875973) (lf 1080987066475216926) (lf 125907571875973) (lf 125907571875973)) (node (lf 876645) (lf 792724804284579878) (lf 876645) (lf 876645))) (node (node (lf 86321931657349) (lf 3547567) (lf 8707755012281399296048) (lf 86321931657349)) (node (lf 12148170899) (lf 131955086164035) (lf 12148170899) (lf 12148170899)) (node (lf 42336231399437) (lf 9371954891426951331886) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 16845946950) (lf 1908841) (lf 1908841))) (node (node (lf 101165338640520) (lf 3195253) (lf 140753058660456) (lf 101165338640520)) (node (lf 35737953558553) (lf 7896017195049270280216) (lf 35737953558553) (lf 35737953558553)) (node (lf 16175079633) (lf 9371954905720602493000) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107217) (lf 9445471630853560107016) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1105927) (lf 7852630077) (lf 7305793436785970806798) (lf 1105927)) (node (lf 8486322024707295297670) (lf 878296495940796446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 8265060165114212745244) (lf 12953575599) (lf 12953575599)) (node (lf 9224371956932425629850) (lf 1130504671069667342) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 96217938911367) (lf 3490079) (lf 101166076067876) (lf 96217938911367)) (node (lf 6936768500368374268044) (lf 131953475477556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12027736550504384708614) (lf 7822239236948668891180) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925315) (lf 1130538757541249062) (lf 1925315) (lf 1925315))) (node (node (lf 1237015) (lf 3490125) (lf 108863999754296) (lf 1237015)) (node (lf 64324987297813) (lf 1144031961552699459) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510062301381) (lf 8265105214304626065460) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908937) (lf 15570526312) (lf 1908937) (lf 1908937))) (node (node (lf 990895282651873420) (lf 3359103) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526453) (lf 7822320290746845429784) (lf 12953526453) (lf 12953526453)) (node (lf 64327672045637) (lf 1144046261780856928) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445818464107210014928) (lf 9002947931467330224136) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 11208417415) (lf 9445881521099197104318) (lf 8707538824106122330132) (lf 11208417415)) (node (lf 15637717129) (lf 963877533244899358) (lf 15637717129) (lf 15637717129)) (node (lf 141300197744825) (lf 1080958479172468766) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832803997) (lf 10403086356) (lf 14832803997) (lf 14832803997))) (node (node (lf 5435924489) (lf 3506477) (lf 9076590809066900946982) (lf 5435924489)) (node (lf 91277957943850287122169870) (lf 900827140743299136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535120437257) (lf 1080980470344876076) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 1153018270220419099) (lf 15906709733) (lf 15906709733))) (node (node (lf 118209782161559) (lf 3391835) (lf 114362363281476) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 7895909108658213191704) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027415751) (lf 8265060179407863906358) (lf 14027415751) (lf 14027415751)) (node (lf 132507057823949) (lf 1071986464089030764) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 4362330137) (lf 878300893584719896) (lf 4362330137) (lf 4362330137)) (node (lf 417835) (lf 6346391615862070296604) (lf 417835) (lf 417835)) (node (lf 990909030104334484) (lf 1130504670667014152) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852564533) (lf 9002677717688710758412) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1597575) (lf 17114783959) (lf 108861046964236) (lf 1597575)) (node (lf 1466531) (lf 734173611149213724) (lf 1466531) (lf 1466531)) (node (lf 4362575925) (lf 7084333436405832597532) (lf 4362575925) (lf 4362575925)) (node (lf 999917328870719638) (lf 1130493675819008012) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 13624270987) (lf 3219847) (lf 9445777882225291624468) (lf 13624270987)) (node (lf 15771984011) (lf 1008900880973979692) (lf 15771984011) (lf 15771984011)) (node (lf 1613893) (lf 8265006123018195828766) (lf 1613893) (lf 1613893)) (node (lf 8657838173) (lf 891802896575283236) (lf 8657838173) (lf 8657838173))) (node (node (lf 46732801155093) (lf 3211577) (lf 101166881374256) (lf 46732801155093)) (node (lf 132503030849709) (lf 918844288233209928) (lf 132503030849709) (lf 132503030849709)) (node (lf 1663051) (lf 1080969475362652206) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 1044942876092203076) (lf 7986798631) (lf 7986798631))) (node (node (lf 3825410069) (lf 3342697) (lf 130855843250256) (lf 3825410069)) (node (lf 135801968418983) (lf 8264916047727113371672) (lf 135801968418983) (lf 135801968418983)) (node (lf 1071978770662473870) (lf 9371900858127027437632) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203907735727) (lf 6789068426640514777096) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 4630814725) (lf 16443580601) (lf 7231799294908138962958) (lf 4630814725)) (node (lf 56628540203047) (lf 954848888547205148) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564735) (lf 7822284264148849655836) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 1071941932861472780) (lf 1810635) (lf 1810635))) (node (node (lf 918820095354028164) (lf 3277079) (lf 108861718052886) (lf 918820095354028164)) (node (lf 95119232770189) (lf 131954482987054) (lf 95119232770189) (lf 95119232770189)) (node (lf 125908377182341) (lf 7527055302971760164908) (lf 125908377182341) (lf 125908377182341)) (node (lf 942187) (lf 1130511269750145062) (lf 942187) (lf 942187))) (node (node (lf 117108257235077) (lf 3162439) (lf 127555160834096) (lf 117108257235077)) (node (lf 16308920467) (lf 963886874261880899) (lf 16308920467) (lf 16308920467)) (node (lf 59928820162573) (lf 1080963978207084596) (lf 59928820162573) (lf 59928820162573)) (node (lf 197919140266056) (lf 1130534361642156102) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1286299) (lf 3277175) (lf 140753327095916) (lf 1286299)) (node (lf 1405158271937331224) (lf 7084369463003828371480) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1080987069898653896) (lf 8265105227498765598796) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363537) (lf 7674638242969750470664) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 2617368583) (lf 1711431637323710524) (lf 9002893891570336563214) (lf 2617368583)) (node (lf 15637733541) (lf 810734798842003486) (lf 15637733541) (lf 15637733541)) (node (lf 12819292319) (lf 1080980469271134236) (lf 12819292319) (lf 12819292319)) (node (lf 794717) (lf 1130517865209397262) (lf 794717) (lf 794717))) (node (node (lf 783713206178758790) (lf 3260709) (lf 108862657576996) (lf 783713206178758790)) (node (lf 8707709974640019669132) (lf 864791194952532022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503909063) (lf 7822284272944942678060) (lf 15503909063) (lf 15503909063)) (node (lf 1597603) (lf 1130511270421233712) (lf 1597603) (lf 1597603))) (node (node (lf 47832447000599) (lf 3391829) (lf 127555697705016) (lf 47832447000599)) (node (lf 101716973740181) (lf 1144037461594194016) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510062301325) (lf 1144046258828066868) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960523) (lf 16846274670) (lf 7449960523) (lf 7449960523))) (node (node (lf 86441664369572064459407374) (lf 3473791) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1515701) (lf 7896125281440327368728) (lf 1515701) (lf 1515701)) (node (lf 12544308438262509879316) (lf 698134917183275016) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445818464106941382832) (lf 130851011411976) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 4899151881) (lf 8658083905) (lf 8707655917696434176020) (lf 4899151881)) (node (lf 15637880969) (lf 131952335372318) (lf 15637880969) (lf 15637880969)) (node (lf 141300197695665) (lf 7527055295275178770462) (lf 141300197695665) (lf 141300197695665)) (node (lf 8523620447) (lf 1130538756333289492) (lf 8523620447) (lf 8523620447))) (node (node (lf 401417) (lf 3457327) (lf 7305793449980110340134) (lf 401417)) (node (lf 105015105872015) (lf 954868685058244672) (lf 105015105872015) (lf 105015105872015)) (node (lf 99135754491495030974873608) (lf 1080987067414741036) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443613413) (lf 936849887965347896) (lf 16443613413) (lf 16443613413))) (node (node (lf 118208171532423) (lf 3375457) (lf 129755526299716) (lf 118208171532423)) (node (lf 9002857885867424645268) (lf 6420178589958019465240) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16040730823) (lf 8265105215404137693238) (lf 16040730823) (lf 16040730823)) (node (lf 1080994218402152652) (lf 1130537662861443182) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 6510092319) (lf 864774695835664408) (lf 6510092319) (lf 6510092319)) (node (lf 1548467) (lf 7526983236581629083676) (lf 1548467) (lf 1548467)) (node (lf 1098999269653250196) (lf 1130512367248523272) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662517) (lf 90169349013516) (lf 16443662517) (lf 16443662517)))))) (node (node (node (node (node (lf 548871) (lf 2023543) (lf 96766418878476) (lf 548871)) (node (lf 794653) (lf 954846689523949592) (lf 794653) (lf 794653)) (node (lf 1564843) (lf 6420241642551826022428) (lf 1564843) (lf 1564843)) (node (lf 12617996332616565440534) (lf 16845438984) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 10268778629) (lf 17249067201) (lf 9445561709443177447444) (lf 10268778629)) (node (lf 1044936280432230536) (lf 1144021518340046878) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1153027620231119024) (lf 7379508364282998194206) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321431) (lf 10403102742) (lf 15101321431) (lf 15101321431))) (node (node (lf 10134659219) (lf 3375413) (lf 8707800042780114944038) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 963877535526600768) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035271) (lf 1080962878292787246) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 1107986673805738040) (lf 15369543845) (lf 15369543845))) (node (node (lf 7896026202252887867526) (lf 3162467) (lf 114362497499206) (lf 7896026202252887867526)) (node (lf 65424767508519) (lf 7526983234382605828120) (lf 65424767508519) (lf 65424767508519)) (node (lf 16040681671) (lf 8265042170506912530496) (lf 16040681671) (lf 16040681671)) (node (lf 1080994217999302828) (lf 1153056753127964699) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 1597587) (lf 140204310421719) (lf 127552744914956) (lf 1597587)) (node (lf 12148121765) (lf 878296495806578716) (lf 12148121765) (lf 12148121765)) (node (lf 499765) (lf 7084360458003596869660) (lf 499765) (lf 499765)) (node (lf 761939) (lf 828747552983023628) (lf 761939) (lf 761939))) (node (node (lf 5167751181) (lf 3547567) (lf 91269531746326) (lf 5167751181)) (node (lf 59926672416805) (lf 1144008871808360492) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115941660810297348) (lf 8265060166213724373022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 1130533259848810532) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 83418980840616371656237060) (lf 3473723) (lf 7305793455477668479024) (lf 83418980840616371656237060)) (node (lf 16174686381) (lf 1144024269602144328) (lf 16174686381) (lf 16174686381)) (node (lf 1925323) (lf 1080976072432517166) (lf 1925323) (lf 1925323)) (node (lf 16577847527) (lf 1130537660042870852) (lf 16577847527) (lf 16577847527))) (node (node (lf 101715094462613) (lf 3162479) (lf 9445777915210640457808) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 7822203197156533583896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510223433) (lf 9371954901322555981888) (lf 6510223433) (lf 6510223433)) (node (lf 17114718439) (lf 6789077433839769534472) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 10000375941) (lf 135256306679992) (lf 6789194530728616263694) (lf 10000375941)) (node (lf 12282355879) (lf 131952335355932) (lf 12282355879) (lf 12282355879)) (node (lf 4228309039) (lf 7527172387765978988572) (lf 4228309039) (lf 4228309039)) (node (lf 2056415) (lf 1130538755796418572) (lf 2056415) (lf 2056415))) (node (node (lf 1171471) (lf 3473693) (lf 135249997512726) (lf 1171471)) (node (lf 130304007577765) (lf 878307492533633076) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172895966150788) (lf 7379508371979579588652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 16845684774) (lf 1876163) (lf 1876163))) (node (node (lf 117110136283269) (lf 3457353) (lf 140749300564016) (lf 117110136283269)) (node (lf 64325255864371) (lf 131955624009812) (lf 64325255864371) (lf 64325255864371)) (node (lf 100344827939109294114947084) (lf 9371810779537410097204) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908967) (lf 16846028880) (lf 1908967) (lf 1908967))) (node (node (lf 1946329101) (lf 3375485) (lf 8781713156148537688168) (lf 1946329101)) (node (lf 12416639157) (lf 7379562404179991855128) (lf 12416639157) (lf 12416639157)) (node (lf 14295916691) (lf 8265105231896812109908) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347153) (lf 101164197019656) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 9597689991) (lf 14093889002893308837950) (lf 129751902421006) (lf 9597689991)) (node (lf 15637880999) (lf 864777994370547742) (lf 15637880999) (lf 15637880999)) (node (lf 9371810785588483047582) (lf 9371954881531346681884) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 761933) (lf 1071941932995690510) (lf 761933) (lf 761933))) (node (node (lf 3288457225) (lf 3227943) (lf 134151425392676) (lf 3288457225)) (node (lf 26941189316623) (lf 1008906383028650038) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120453701) (lf 7527172396562072010796) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 16845766704) (lf 7047258181) (lf 7047258181))) (node (node (lf 100615582834835) (lf 3359063) (lf 9445777902016500924472) (lf 100615582834835)) (node (lf 134702859493557) (lf 5829873772398985314328) (lf 134702859493557) (lf 134702859493557)) (node (lf 130306960629901) (lf 8265006136212335362102) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 17181139072) (lf 1941613) (lf 1941613))) (node (node (lf 999903581552459918) (lf 702645109250031640) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1515673) (lf 1080980469002698776) (lf 1515673) (lf 1515673)) (node (lf 117112149942421) (lf 1130484879457419272) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 6789041407241773760524) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1138821) (lf 69826975031351) (lf 7674674273965792755724) (lf 1138821)) (node (lf 6510092313) (lf 1008889885857701912) (lf 6510092313) (lf 6510092313)) (node (lf 1466523) (lf 7527046286976412385308) (lf 1466523) (lf 1466523)) (node (lf 135804116164807) (lf 1130537656016338952) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 900803497552822404) (lf 17248952545) (lf 9445624759837960749076) (lf 900803497552822404)) (node (lf 7181017131) (lf 864785690951942188) (lf 7181017131) (lf 7181017131)) (node (lf 581699) (lf 7527091324072197799966) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 1130534358420930582) (lf 1827031) (lf 1827031))) (node (node (lf 14161207443) (lf 3522869) (lf 130853024677926) (lf 14161207443)) (node (lf 35737416622125) (lf 131954281570368) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912455598217) (lf 8264961095818015064110) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986815079) (lf 1130512371275055172) (lf 7986815079) (lf 7986815079))) (node (node (lf 1677910037) (lf 3309923) (lf 129755660517446) (lf 1677910037)) (node (lf 65425170161703) (lf 1080950782188306456) (lf 65425170161703) (lf 65425170161703)) (node (lf 16040648847) (lf 7896125303430559924288) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735787) (lf 76974940848136) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 1409359877) (lf 16577896681) (lf 140746884644876) (lf 1409359877)) (node (lf 15369412773) (lf 864776894657355804) (lf 15369412773) (lf 15369412773)) (node (lf 12953559221) (lf 7084369465202851627036) (lf 12953559221) (lf 12953559221)) (node (lf 778315) (lf 936833944040112140) (lf 778315) (lf 778315))) (node (node (lf 112710479093899) (lf 3326217) (lf 7231952421693516349462) (lf 112710479093899)) (node (lf 90671650296583557193433100) (lf 878307492130979886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 112713432342661) (lf 1080980469405351966) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589668560) (lf 1130538757407031332) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 99516339626131) (lf 3375425) (lf 9076680886557006659632) (lf 99516339626131)) (node (lf 1466419) (lf 1008918473160097859) (lf 1466419) (lf 1466419)) (node (lf 44535388921925) (lf 8265105211006091182126) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 1130517868967493702) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122707067016) (lf 3309935) (lf 130857453863016) (lf 84122707067016)) (node (lf 1515577) (lf 7379508360984463310872) (lf 1515577) (lf 1515577)) (node (lf 16174948557) (lf 1080980472223924296) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762366017710) (lf 9445408580458776805384) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 13221666949) (lf 2056435) (lf 7231952417295469838350) (lf 13221666949)) (node (lf 15503515783) (lf 1144021518205829148) (lf 15503515783) (lf 15503515783)) (node (lf 8523341871) (lf 9371846795140289593372) (lf 8523341871) (lf 8523341871)) (node (lf 1728667) (lf 747682759824424974) (lf 1728667) (lf 1728667))) (node (node (lf 96217938911371) (lf 3408159) (lf 6789194542823244169252) (lf 96217938911371)) (node (lf 103915460010125) (lf 1008905283517022260) (lf 103915460010125) (lf 103915460010125)) (node (lf 12027736550504451858498) (lf 1080962878158569516) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892547) (lf 1071947981182058534) (lf 1892547) (lf 1892547))) (node (node (lf 7822230218758660702340) (lf 3391821) (lf 107764488110136) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 131955757965398) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724082829) (lf 8265060178308352278580) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145161) (lf 1130534362313244752) (lf 16175145161) (lf 16175145161))) (node (node (lf 846763051944411276) (lf 3473789) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416639129) (lf 8265006119719660945432) (lf 12416639129) (lf 12416639129)) (node (lf 8929188018558074372242) (lf 1080987070233313366) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419314353) (lf 108860778528776) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 10134610055) (lf 9445881521099734106334) (lf 8707908115977032499214) (lf 10134610055)) (node (lf 15637815461) (lf 954849988058832926) (lf 15637815461) (lf 15637815461)) (node (lf 8657575993) (lf 7527046288075924013086) (lf 8657575993) (lf 8657575993)) (node (lf 15101305037) (lf 1130494775867523092) (lf 15101305037) (lf 15101305037))) (node (node (lf 5436219407) (lf 3375405) (lf 6789194543922755797030) (lf 5436219407)) (node (lf 61027123585063) (lf 1144014369366499382) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535120453641) (lf 8265060173910305767468) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 1071953478740197424) (lf 7852564549) (lf 7852564549))) (node (node (lf 118208171548823) (lf 3490135) (lf 9002902928456405270596) (lf 118208171548823)) (node (lf 134702859460757) (lf 7379400274593406222360) (lf 134702859460757) (lf 134702859460757)) (node (lf 8707854109071898132620) (lf 7822320307239519846454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873101) (lf 1130534363923857512) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 4362330141) (lf 878288798956634136) (lf 4362330141) (lf 4362330141)) (node (lf 516147) (lf 1080987066072563736) (lf 516147) (lf 516147)) (node (lf 134705007206549) (lf 1130494775062216712) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056519836713138) (lf 7231790286609372577804) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1138823) (lf 16577880279) (lf 107761535320076) (lf 1138823)) (node (lf 1351843) (lf 131954482806808) (lf 1351843) (lf 1351843)) (node (lf 2056347) (lf 1080958479038251036) (lf 2056347) (lf 2056347)) (node (lf 135804653068439) (lf 698139315498287116) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 11476770955) (lf 1157564758318907584) (lf 134150351650836) (lf 11476770955)) (node (lf 15772000427) (lf 918841537910636588) (lf 15772000427) (lf 15772000427)) (node (lf 1630403) (lf 7527136360068471586846) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 1130494776941264932) (lf 1826975) (lf 1826975))) (node (node (lf 29139004465171) (lf 3506487) (lf 9445831935316424818726) (lf 29139004465171)) (node (lf 1369129474381430828) (lf 1144019866924638272) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1044945627757707400) (lf 7822284274044454305838) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927751) (lf 13153894427) (lf 7449927751) (lf 7449927751))) (node (node (lf 3825410071) (lf 3228009) (lf 140750776959046) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 7527046284777389129752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1071971074081079438) (lf 7896161332227578953792) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194343) (lf 78074452492296) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 4630618117) (lf 16577798329) (lf 6493920524759159963662) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 900827138327379996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058205) (lf 1080963976596471836) (lf 12685058205) (lf 12685058205)) (node (lf 12765570287955020955674) (lf 1130531059214909452) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 112711552835717) (lf 3408145) (lf 8560117995003019984918) (lf 112711552835717)) (node (lf 90673421238059478307602444) (lf 1008901980485607470) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 125908377247941) (lf 9371954882630858309662) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 1130500274633703462) (lf 942181) (lf 942181))) (node (node (lf 99516339658901) (lf 3195205) (lf 114361021104176) (lf 99516339658901)) (node (lf 16308936883) (lf 131955087138892) (lf 16308936883) (lf 16308936883)) (node (lf 59928551710733) (lf 7084369478396991160372) (lf 59928551710733) (lf 59928551710733)) (node (lf 197919140266084) (lf 1130531063107223622) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 101165338624136) (lf 3277173) (lf 130857722298476) (lf 101165338624136)) (node (lf 35737953542169) (lf 8264952076524132401176) (lf 35737953542169) (lf 35737953542169)) (node (lf 132505178579145) (lf 1144046260170244168) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107185) (lf 7305658325498614562824) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1543577607) (lf 1711438234930479164) (lf 107761669537806) (lf 1543577607)) (node (lf 11879637157) (lf 783715955963707422) (lf 11879637157) (lf 11879637157)) (node (lf 12953575583) (lf 1080976071224557596) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 882790748645785614) (lf 1810525) (lf 1810525))) (node (node (lf 10671480967) (lf 3178789) (lf 8707691955289546227748) (lf 10671480967)) (node (lf 8707709976289488486564) (lf 131954483036212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430052551) (lf 8264961094718503436332) (lf 14430052551) (lf 14430052551)) (node (lf 1925283) (lf 1153012772662198299) (lf 1925283) (lf 1925283))) (node (node (lf 47830433718291) (lf 3539277) (lf 9445624779629170049080) (lf 47830433718291)) (node (lf 93091568025198314593337380) (lf 131956429054048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323589) (lf 1080981570393391156) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 16846225512) (lf 1925227) (lf 1925227))) (node (node (lf 8117414155484147122316) (lf 3383707) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288703129) (lf 8265042148516679974936) (lf 106115288703129) (lf 106115288703129)) (node (lf 64327135043605) (lf 2056219) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014896) (lf 9445669789237164769288) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 13355901063) (lf 9408965512754617893054) (lf 6789194534027151147028) (lf 13355901063)) (node (lf 12416589961) (lf 1008895937332641822) (lf 12416589961) (lf 12416589961)) (node (lf 141300197744817) (lf 6641611579735509680158) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832738461) (lf 16845537300) (lf 14832738461) (lf 14832738461))) (node (node (lf 401421) (lf 3522861) (lf 9445525690541763067942) (lf 401421)) (node (lf 131403519221903) (lf 918839888039215168) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729259970569) (lf 9371900847131911159852) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 1153059505128341552) (lf 16443580645) (lf 16443580645))) (node (node (lf 100615985488019) (lf 3440987) (lf 8707800059272789360708) (lf 100615985488019)) (node (lf 9002857885867424759956) (lf 8264843990133075312664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040730827) (lf 1080976072969388086) (lf 16040730827) (lf 16040730827)) (node (lf 132507057823917) (lf 1130534364192292972) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6509813785) (lf 819738699561877528) (lf 6509813785) (lf 6509813785)) (node (lf 417819) (lf 6420178592157042720796) (lf 417819) (lf 417819)) (node (lf 1098999269653364884) (lf 882790748243132424) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 9445399575458545303564) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1204363) (lf 17114783927) (lf 114358605185036) (lf 1204363)) (node (lf 1351717) (lf 711654507528044572) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 7822203199355556839452) (lf 4362575917) (lf 4362575917)) (node (lf 1108007568553951382) (lf 747682759690207244) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 7453250302387237781643) (lf 3293443) (lf 9445831925420820168724) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 1008913530458210348) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734412161093) (lf 1080969474288910366) (lf 46734412161093) (lf 46734412161093)) (node (lf 8657838161) (lf 1130512369127571492) (lf 8657838161) (lf 8657838161))) (node (node (lf 29139004465157) (lf 3277113) (lf 8707691961886615994416) (lf 29139004465157)) (node (lf 12953460911) (lf 963880284506996808) (lf 12953460911) (lf 12953460911)) (node (lf 12175328511995280900106) (lf 9371810776238875213870) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 6912794663) (lf 1130531062973005892) (lf 6912794663) (lf 6912794663))) (node (node (lf 31337759285257) (lf 3178861) (lf 134154378182736) (lf 31337759285257)) (node (lf 135801968418967) (lf 1080958478769815576) (lf 135801968418967) (lf 135801968418967)) (node (lf 1712209) (lf 8265105220901695832128) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 7674512142180183867400) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 9463472261) (lf 17248886969) (lf 82472901722126) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 963856087936163868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592311) (lf 7896071240443822080028) (lf 4362592311) (lf 4362592311)) (node (lf 2056413) (lf 1130534357749841932) (lf 2056413) (lf 2056413))) (node (node (lf 918828891447050372) (lf 3490073) (lf 114359276273686) (lf 918828891447050372)) (node (lf 130303739125925) (lf 1144021519413788718) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670172896167502018) (lf 7895990184446622285868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 1130512369261789222) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117110136316053) (lf 3293511) (lf 129754184122416) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 1008922875703066708) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 59928551661581) (lf 7527136372163099492404) (lf 59928551661581) (lf 59928551661581)) (node (lf 197919140249672) (lf 1130538759688732742) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1302683) (lf 3342711) (lf 135255903092846) (lf 1302683)) (node (lf 1405158271937314840) (lf 7379517368183718068248) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728595) (lf 1080981572004003916) (lf 1728595) (lf 1728595)) (node (lf 141303419363505) (lf 96766150443016) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 4764852231) (lf 2089087) (lf 9445615749340171108366) (lf 4764852231)) (node (lf 12416589991) (lf 878300893987373086) (lf 12416589991) (lf 12416589991)) (node (lf 17114325175) (lf 8265105201110486532124) (lf 17114325175) (lf 17114325175)) (node (lf 6510321693) (lf 16845488142) (lf 6510321693) (lf 6510321693))) (node (node (lf 1006739465) (lf 3309861) (lf 114360215797796) (lf 1006739465)) (node (lf 8707709976289488437388) (lf 864791188510081078) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430036103) (lf 7896071249239915102252) (lf 14430036103) (lf 14430036103)) (node (lf 8929278100447367282850) (lf 891809493645049904) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 47830836371475) (lf 3424597) (lf 129754720993336) (lf 47830836371475)) (node (lf 99517816152213) (lf 1144037459110920259) (lf 99517816152213) (lf 99517816152213)) (node (lf 130306155323533) (lf 7379562420672666271798) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 16375513115) (lf 16040960235) (lf 16040960235))) (node (node (lf 105014031999119) (lf 3506559) (lf 105014031999119) (lf 105014031999119)) (node (lf 12416622745) (lf 8265060162915189489688) (lf 12416622745) (lf 12416622745)) (node (lf 12544308434414017740820) (lf 1130480481410842632) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445818463007429755056) (lf 134149546344456) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 9740205143286557491204) (lf 70927023611969) (lf 9445525680646158417940) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 131951999082526) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 869299194305118384) (lf 8264925058224903012382) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338079) (lf 1130494776001740822) (lf 6510338079) (lf 6510338079))) (node (node (lf 663561) (lf 3178801) (lf 107763280150566) (lf 663561)) (node (lf 131403384938639) (lf 954868679756505152) (lf 131403384938639) (lf 131403384938639)) (node (lf 12101532530700077006856) (lf 9371954890327439704108) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906676933) (lf 1130517868027969592) (lf 15906676933) (lf 15906676933))) (node (node (lf 118209782210711) (lf 3408225) (lf 130855037943876) (lf 118209782210711)) (node (lf 1499191) (lf 6641539518842936737816) (lf 1499191) (lf 1499191)) (node (lf 14027382927) (lf 1080981570527608886) (lf 14027382927) (lf 14027382927)) (node (lf 1080994218402152620) (lf 1130538762373087342) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 237593) (lf 878307490654584856) (lf 237593) (lf 237593)) (node (lf 1548459) (lf 7822131141761518780444) (lf 1548459) (lf 1548459)) (node (lf 1761367) (lf 936833943771676680) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 9445471633052583362572) (lf 16443547861) (lf 16443547861)))))))
set_option maxRecDepth 524288 in
private def p40015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa029a5c0f726954d4e2f38654a6a31d7c3d7534f812a02ea0f3c40107f61a340f3534d81a200a29a5c103203d4d26053902284ab11742308254a68f4d145e881f9171d27ae9a389fb03f227aa9a3c1f3041629929a2c1f30416327a9a1c45b07494d060838182a67f1b0436187aea67b224c35751eda3da0bd293cd279077d4cee389806526731cec99bc8991325088e1098035055a088a0f2c1bf08ae47640f29335820e053a999c09501b94cc63478654a65f025405f52c987f24b244e3520d837e483432a530b82624c2a996c8910fb94cae9958bef03f62e3a995c1f3041a32d2994c219264f1cbc12a52a1a54207fc5bc81ed171d4c8e31c9322a64b1a2435493238c7a164a990c4950cda19bc263531f87c6121a98ecda504162fba98dc211041a2f4298cd319042208344fd53199612082c50653178d2e0792986d29b26191ac619284848d5f1ac431c86aea62b19c495a531393c224ae1fc893512554c461cb930f93b624564e08914a61b4c345bb81ed17194c360f981ff18054c2e33a91d0a6134c1c984821103f62e0a984d307171a07e45e7530783e608341058c9ca60b0b5c16f829501794c0e44788850f5e493e230924ea60307fc97fc20b188507560de81d4a5fb0f8c23f448989124bee108820d040e2db297cc68d0d514bde97b820b03f208145b352f7a5ee2db40f68b82a5ef07cc0ff8bf8a5eb025405e52f3838606f405e52f18b8a1fba4dac9c513694bbe10d829500514bb61c38244a5d7115423f4899913224f426852e980361b7a973c71f09a3123c26852e591ba26de4d689b6a5c70ccc20c52e184321cac36f48a9a3e222a296fc0672555240e4dd8902a5bb1ce412192dba3e2264a96cc9c311fd4b5e2ec92d5939a257e4e0895ea5a731740f68caea5a3011426252cf8dbe213c3f48654a59b31940f68cb4a5970fe449792c993ae248a963c44108e5129624684a49fdf00d401e8feea58b270c49e52c38426088a960c20503fe2f4295fc069011d4af607880ff01fa4012838c19b032a068483852bb80ce01b42ca52b3909e4aca95cc48d0dce13cc25252b78a4215aa95ac6890d514ace3f28654a5630d3c374803904494abe1dd92ad91c6270c48d52ab8526026c06e52a9820e052a062c69908ca21d2060c0c1001e03128fbc45d23ed4a9e33984ab0ad54a8e215876b10b518a60df81e48a971a2c95145458a8a18a42a552a58cb21a82951c84d111a116443a52a196f207cc602529f841a4a761038b78a537083410381fb16cd4a666d2887d1ba912262448b77040a2f3a244c1ff041631020a9c52710a21a543d08875080e1d920a6c14d0022054a243c48907f6121a94bc04f098122762e5857f0c39226e005889d1135153e04c854f017d4a564ea897ca44b0c6c912529388c621da948c6f9097d4a3e37482228bd7117c43845e58bca17ac32a528d8e1a1cf217cc09b05f20372945c33b08314a264018846a50f125c283872509c54a1619983a6a507013c0a7528191b2247293fc9c3132549f6150832ca4d706f4935527b820e061a43bc84d10ed49e64cc891f935a247a93bc495042e014401452758dfe158426352738ce61952938d26f0e75269e4e189a68af715d42bd86110ca9399e7348e670ca949be46c899492771c1c02884c291c325ec49d48d9938a2362450c8a111c1027e0e1809ea4db02940538c16a4d7195420181d6a4d319bc29085ad0ad5499e1148028a4cb15fc2be8306a4c7213412a872b0e5e21da930c21904a9497e0838180919319c4464525d81b60c1a92dc43903a549660a181310051495e096813d00514956149830683a719d40e952538ce617d2928c3e108620c9423f524f8d2e06fc06d81e6a48706f4921524d909a1a543d68874a49708643988254a49310c424148b1937622c2920c1bd248122ee4d688ba934726ec4d1490f8cde15aa453c8a7121d24de4e2893692cf275c4b35247918625fa478c9cb11e125be4e4897e92d726144b748a3914625aa922c96f130a245a921c677248310cc0ea523f863e120291ec93b12f6237a91dc7550a35474e33b91d2a4730f9c0db4871909a21c2003c00700021b9c25292378e7648d649b89c5132948ce3af877ea4630c7c911522f921627044e6522d85260c0a915c8a513a148a60a384b90bf9489e4ea89c6a44b10c423f522387c211fa8ebc3d723ad4886206830aa43f02d40ea521d8436087420c521b85260b6a90cc31519d1485e1ff8302a3f310fc8fc48c39396230a90ad20508e5484e21a82930632089c908855f05ad4846113843505a9483e06a81e6a41b043c0f2490993962422905c49909361952904c5c10c11481e1498435083148164e48930a40710dc900c13723a147fe0fc8ca4a3fb082c1028b6ea3f707540e88437029d47e61988396a3ef06fc0b681e4a3eb1c0c26251f391ae47c64e188e2a3df27842398933914e24ca4c3c899130e1afa8f6d1e710d147ae04091e982e206d28f3c9dd11fb26cc47e48f993ae23e28f2c1070051478e0df81e6a3c3170c2fb51df845a0a124e4c9cb139123364eb88cca3bb277c46ac98511a927564eb89d4a3b70ff41d351d987aa475e217847ea3ab10d416b51d3837a02e4464c43903a9229645288c883a706f409c81d2a3a306f40e951cf811a06da8e6c765082619528e5c5270b25) (ReplayFast.packedGroup 6 0x1a249b353818d2e11948f1537d979e2e340f78b76a6c3060c0c3845d25bb1a5c8f1528f9072121a93fc759279d498e39884e2a4531c94271521fa1be03b4820520fa56a1a2493f51fba4164fda262c495098947e6389937c9153016445451cd89e24e024ebc1bd23f5272e38992dc938b1c4ca0349c180b24f524dec42b26c126ee10c9262936721448e649ad892a507a4c8c3872781263e02c89c48d73018435c498d80ca4f1a4c5c213251d26163399228930719dc90f422184260882112c213044907260dc81c889531234254497b876247e20eec1bb03b908fe10a823e89a7123c2694243842a090a120c215048124d6230920e89ab123c26a4919926a2462465c9351195258e4c2898292ab26144b1492d930a255245fc985117d24864968920920b24b4482400b92f6002a49fc97b127d254e4d98952928f26cc4a348b9936622e2485c9c1121524a64e58928913f272c44f494f9396253a4a4c9d7129124464eb891092f326b44de49279376249a4acc9bb12b11afe4c886be92ef263c35f4975931a1afa4b9c98b0d7d18de4bb8636929725e431b494992e618da494c9750c6d147e4a5851e924f252428f43f992520fe2492c92707f1227e49283f88017227c00554238da61dfa9dec1bd2779508633892f8a72f01949cb43ad892e0eb212ac21904a94d5e10b9356a5e3213c97842238dda088a926c84d24994b9e03292e69fdf00e47f75297892a4a5a912c455244949d624a9274a523125494842f980e20be2464c1bd1191044e0e081128fdf213c3f7429f84360a7a437c84d10dd21ce426887290eb213443a41cf837a073a0e8c1bd03a1075e0de81d6846f085c11b44c1892a1302263c495098d1d96428876489c7125c271433f843a0cfa2e7c49b0b9d078e0df81e283d306fc0f441e1837e0782261c495098512fe24a84bea7cb1a549f253df8e5a4f7a062c84d0189492e03c924a9277125449d541f8ab2130a9c4c93f12f6266c39e44cf8e22123c9c484cea83b170c30d52db82ca00a2122c713042a4b6c122436386c6106216fc5290ca90b6616c83ff05bd506e31e8598a8331e7c3ec5417822a06c235ac78d0d6a1cdaa0ac01f0175504e0228512a82318e493fc63d0b29238e38888e324fe4d6a1b2c6ff06c923b649688eca81f0f740a7493d8c76186a471c215091e238c49e824509a60dfc2ff8186a81b14842b752dd842a0ba496e52d18e224b42a05c6912525502623483bea66f1c4499b5279a4f21cdaa03d2ed25b74b6c39d54058dce1c4499c54038d1e187aa00c69727ff14842c947838cee1e0a9fec97f12bb272c4ae53fb84320a129fcc5270ef94fde9598655021e173a9fac10b0ca94d4e2f69352a7e708541788242894f123425353b7842a0912993c2150e264eda1d1c07504320e8c99353f18e2213429f7c0d300514e1610a9384a7db1c4c9ca53eb813219529f4c7610ca94f9e3af877ca7cb1eb494953ab8c2a4eaa9f1c8ed0d7e24b44c853e18b1a19529efc49700ee186427153dd834a023a9edc6730bed4f6695683bca7af26f44d688e925d9131602784c5098617b42cd53c180b24f024e2c19f06a64f524d0c9c51341166e29086548b2f165c322859aa7ab0e1c95792ec935726ec4d553d385521bac29f93b2a7a31c7c032821505d21d6412193cf8f1a4f36476892d1361248e4eb892307f14f2e3a686dea79311644458484a72b08549ca53c7870a4e5a9e2c041011d4f0e3aa808ea72701949c99396a7831c7497687e1137f204c4df88ec8bfb20941d545f98bf218ec2fe5393a72623b29dfc49509894ef633a81d0a777192c322861aa5b34b6447153b987fe0c0235cc6b90d664ede1c28244a75b192c30d4365892a012c9d6435d86ca0d7420c48af80b622bc03f53b58a421662976c21525d94ece3ac876ca62f4c5c99953b18d9e4ebe3688028a75b159426153ab8c1e19529d4c7170f194e9e02380bca74b05d40da53a380b613424e1c8150dbd0e761ce83a1083126fe49689be931327144c486be9373270c4dc53a1842a0164976c71d25d94e7e2468033094d49ee0d3927aa73b0a6c20c539b839605429ccc2150e3a0e441225397842a1c7c122539585ce090a457c8af272724b44a092e6a723119434c8628a71f1f84409499d933a23b2164c2c905761062968d2d111d94e3636987aea7171b8c39d53898e764e1e9628992a70b0ba412152d1925a25042684623892e141496846218c42190c31153838b86187a8fac49523e9058e02b8163000601fa9bbc39126ed2676496899d0e6d4e069ad805b133601fc456c97b11590eb6396806d09c50eae1d5840507594dfe01f932ea563084c9585377842a4dda9bec215070e091496d873c916726ec459537b802200340c05379801a060a454c215048622a403f53778e26018412248bd935a22f21bec22d028e0de61be83fd06f14dd634784d70c354dce33693718d0e1aa29b7c16f0d26187a9b6c1390cea17da9b5c5b526d31a24356524d8d2a1e6c437418988c649320c2c189003206122f5c81f0bd54d9e2908594a6cb041c0a453638b76223c35747878cda1aa23c1c01f015e47ea361c7870d861e0a9b0c667014e4a8c3b582b526bf273c479c9b311e54d762cd8593013a037247bc93511ed4d6e388873aa6b30a3417a53578e0e08da9aac3a30736)) (q (ReplayFast.packedGroup 6 0x4540e755e1848e0c0aaefc433090557761958486abb70c7c24255d988aa0c8c24255af840a0844ad755d78ed6199c42e55d58d16221435555d38cce4a8aae8c6712b29573e2908568ab9b0cc43fb959aab971d4414455c987b606daae3c6870d5957164af85dcab8709449a14977801625daae0c7770ee21b7aad7cca317f619c4aca8ca4a80f56bca0395c10422328aae0d407194a56fe44795b78b6a1abaad7d4072b6e2fecad782071945529e22994a6ab5f501cadb8bfb192a07fc5c295af2b770f94a1755afa80e56bc64a55b7a80e3254adb8b852b7619c41068ca2aac32244ab055bd884e1fdc42c55bba80e56dc5c2820d1946224c9b58ca4ab7354d430455b787ca0c942438891194956d6113833506e556be1948ca4a7930ca49e45407a80e07e4acf95af2b6719c4ab495b1911e3622ad7c1ed187156b61138372ab571bfc9df55a9a42a2162ad3c24d074948063389200ab4b11cc902885aab470e5c987d30f10cd568609f85f6ab3f07ec6c3559d8ce223248e88047015a04a4014559b884e48bc42c55998e06130aacbc67123a1565634495938b6a1aa2ac8c9d510d1563e2e38112ab1b232c4b2558b8ce255a2ac4c3e12b0f02040da558587ca120aac1c13706ed55fe1138374aa9710c418d954aaaef170c30e5407aaee55fca03558189ba1b7aabfc1fb1b6655f6194957b912255e61f28486aaef501c449957587ca0c942435573822a0de2ab8c13f06ed55be0388028aadb020414455258b9e5492a94c6c52a5155ae33888932ad31a24355540783e6501c5ec555d8ce25572a03c1f3280d559e4488484aacb27444b186a0a80f0ca423483e3280d558e1f1942caac30f64243555f88b2221c242555d912a4daaaadc68d23ed556622983cd090548be9178358aaaf0decaaac40d05ad554e20382d6aaa305148e8554fa44e2162aa6c95f0bb1552e22a8484aa9319c4a315547901e219aaa2c8932a75550e1988922aa831a1c355553f88461984054953d82420722a9dc66d0d5554e60e4953792a6231aa9ac96b13bd54ce49689d0aa63273c4a98546aa5f0b54a96c2970ef954ae0279434aa531b4c3be5527848e0c02852c76b20653ede33892409f5319c40ea4fa588a60f2c2414063a14a3ea403280631f493ea68528fb700c23ea2852c05700b2016c8525341834a4d02a26c50b28994a06a748351250154960238151037a073432a51e580de4792a91c71f04850426084833eaa431d8c20c54ad80e252b2a8fc6930c515476389805928824edca8dc331088e546617a88fd1249545e3898572aa2b1a2c439546f8bae51baa89c03323994abe4c68385255d5446389873aaa1f248c47782b4aa1b15f42b754f78e0e53daa85c69323c51f9e3f3833eaa1311b41df539b808e4e6aa83c9690c09541602584c0aa071ba4a6e55018e0e014426354ff853e10623b1c763053d53f6019807ea9f7042c2e752718dd21c3493894dca9f3041c1b4814ea9ef01449df54f585e25102a79c501135953c62c18654a9df1be428689aca89f013ca2749ad809626b2a76c95312954f862c493e0a70b1c649c254e986a253a2a75c6f3094953a63788224a9cf0ccc1d454e5844a4a0694083baa9c7041c31454e18a06130aa6fc4ed0e7148de91b84a4a9bb00d415292c2a9b700ec1a78224a9b301841c293b6a673019438986e709d24ce2a6bc5dd29ab257c31b54d388da0ee2a66c03d09d2533411254d18c72187aa67c1690225533646c899526b5532e2e19330a807170ca0154c98c861aa2a63c34f25624a041df54c580860b62a61d2711315530620382daa97f1a3c9da54bda56252ee46c89950e6d52e6347861aa96f1a5c3145475870a51d2a5ac137086e52ce33b91d0a96304dc21b855d23a115ce374873a8adb15b431e8572a95f4adc29086390b2552b617f94ab8e564982a2fd45f21415116014817701b950e6a229438a95320ac2e687eb0225529e1e5847ea94b114c24054a391e62492a50c33306e5527e14d86dea93b190c3258598a9370bac3c654998dea4f9aa4bc5f1098d52563d98596a9271b2c3be54918ec6025c14f548f88ae1212a46d24f1751522e2f9814ea913115c96e54878cee518aa42c5392571520e22f8418a9031bfc3be5369a8224da2993c061264d51fe33685f4a8fb264ca3dd2c525cd51e634c91e2a8ef265435954758dce0912a39c133022551c6372873aa87300dca1c546f8dde129aa36d1f1276d51ae02294698df2130aa33c04528cb01b4047546388664742a30c45703c1517e30190e8a8bb11740f05393870a4e4aa2dc3350225516619c8112a8af19dc0e854558bea192c2b5473f8c8a1aa239ec4c309821c0c2fb46b38e7e1acc39e54538d1a078aa28c6ff2819513e2f891f4a89b01b4914544b8d3207a2a24c525013d3a7674e8e9f0ca9511e34b81e2a88b48d4a1f54438a5216629f6c05d27d951063898242a87f1b9c39c543d8e52138aa1dc1a9011d476e8ed8480a87314ec95c47e390961f8c424543780be50924a0c94125cd50d637f84c2a867041c9b054318c86192c2ca5407a80e2f62a17c893090d50b644a8486a8571a348f15429910a1abaa13c67103a15096973871f05ce25064a088ed91da090aa0fd0dd09ce436a9c4c05f0e2213b49c484d0a80f2f1c9fbc891090d4f1e3718736a783) (q (ReplayFast.packedGroup 6 0x3ad454482f101ba394a44cc40108260b6c32981c10c82070c44c8eeb1c46288c74c82ad147615bc2b88495005208643648eb51e42088c76f88d70e3e01948f88243037e29442c280cb1ca528ee74c82ad0382070c54a853d0a7e3b8476d84950052086436484c30a1e14341414a239c463bac200841305b6194c0e081bd0c82070c10b9277005215c476d853f152e028c51d48998802104c16d86530382102432081c32986382c44c83011446085c93b80290ae2125c7a68e1f1c2a38a4715805d284a13a42758e3504ea37727a6c2a91e9a2a22511c4090802104c16d94c311320c047058653038219040e18ec10552288c5448029092a15c47a6ca950a7e3aec1738e569d83387c70a8e1b05ce0a9c5444a238802104c16d8e0b05523b0451185af1541288e0de82a91446029454a4ec18802104c16d8e0b1132530c36486530c9219042b78595152a3c8473148999c16100420982db2986194c32085850ade163c2c281c103863d341548a951cc614f424a92771d823cb401490df0e3e019436482230986235c27288989e9b16140e081c3037e3d3470d82a7152a398c24a80291e722a827a6c5850382070c0df821724ee00a47318b371e731e7c06e4a958382070c54a8a970051398e731853d0a7238a2731ce2f0a7e3c4a705c40108260b6c0e081c31c1600a471c82171d4a0a940de8a231cc6029454a4e639c72194c320856f0b0a038c7314f218ca61904790950d09853c8628285030505382e200841305b6530c7658e390ca6190424a84970ae23c8479c80370e3e01947058ea5054a1bcc54b92c30a76235c7a691f1272a16147314e0bacb63dac13a8e0aacb73b2c24b8f3900ca1c7c24a8f2109d2596c49f84d0acb7019438f81c3037e23ac9f682431cc60b8406e54c38ca6070432081c3043200a424a8571298638e4b2d8ea52cbf096c705c0f31c15596e0de82a52cb5530e3208653092a15c424b9651054e1bb454b965f1c5238ac01e96611c6a1c4427494c2acc3190432984950ae20a9c54b965f1c5214e4b308e2eacbf0a9c24a80350a7e14f4789965f1e3a59863dd8aa4acbf0a9c24b84951e1a1bb4388965da976262ab28c497092a06f4b2882a92cb72a5cb2cc0a5144d59460e081bd1c5238ac70d86eb04b2096c12e8e271bba38d401984f700b61c4439c8995133624dc45684a700fe17440c6819f0296385a9d1c40108260b6c71c87351c4638f43ec93a3139738f471c86e30802104c16d8e23038210240e18e1f06060ba454482a71c36085c93b80291c52125c715806509d2272a544c1c103862a2c5448028a7471c3437181c1038608640148495092e38a471584e90e72264c96293a32ca2595e1538e1aa747070c0e092771c521c3410c96550052125c71584e904b64e8c6ee56558386070493b8e290056010c0268ddd1c2e13dc39c899b115a59540cf82591c4d595603f80e700b63854b29c57f1c55594624b8e2b09d216cc549562f842258bab27c76f0eea1b7ab26c49b092e1872b25c6ff0dfa17cab24c693104a05fc30f56478cea027404a865508060752b22c17902fa00a2b21c3712c49590614c8306ac7f1174349817f0c5158f633d867d1b4558ee22e816d03c158e6349816f03c558de349816f0c5158d6057802887d702d40eb42b78c96191430f42b3856e0fac15956338b5e4ed2b18c67d0cfe3282b17c20703f62fe2acfc207146154c633187f710ba4b546a4c5c10bb92e1633395312bad0fe61fc8b851a9207e4acf562d903e117cb15c69510e558a609b8378a3ff107c18791feac4f1b4c40256258e0a08dab11c68f09be1672184c81d0d2221ca182c309080e0c12b10c68f02d2187ab0fc139277954fe21b953eac3b220c40e924cac3720749f2561980e6138a951c65b2aca4a8a8ffc28d056935261fc8b851a9247fcad956178b6a3622b0ac2470755584e44495b78f3a56da8ffcb8507f2352498a85b523fd584609c85f4ac0f1a2c44295b788c621d2a03c671240548064ed88669b5f21f4ad24d4983da07e461c4ce988b22234afb4ca3912a56da1fcd407170a0fe465148d58142073a1fcc3e107f2581467443f987c20fe4b0288d497f70a3418889bc91ab23540fd8db2924b04dc0db48d587c22fec6a4842f03da480462643f9ac0e224cb03842307c206ec243830d06560c7c69181ed019611341468c4d0866074c33895f91f4a36bc8e88db71ae60454342833112460fe4492890711aa23f40ee82f3070a583e3fb8358ac0f07ecb03560d87c25812b05c1292c13172c089560787c236ccb02c32b27ed48c622a9230ac07224caa0560188aa10ccaffc3e52bfd577e1f295deabff224c24155fd861a56eaafdc43310f25612aeec68508a2203caee55f98ce22234af855f7885e0f5c24155f5a7be498c1d355c5ab8a2732af9c4510d0a21a2af8c68b0d5557be294809eaa7f04dc0e74429885254fc3fb88cb13a6575a9c6c6cd271957b620c832f051a543aaf5c7e90b9d57a63f58108abbb058443591dd03b9328e5c281f3194556be22a942d87b2120a651cca317b1329640f887299472e140fd8891170a07cc0f68bd72bd22dba5fdc32b28592e1665295af192a2244ad78c9517f62e1465283e52bb92fee65295af192a0834651889503fe2fecaf4c67126d5579e336936aabcb19b4aa055e38866) (ReplayFast.packedGroup 6 0x29040f68a76939707040e189ca9c4f194c32492ba9c4709ec16b4e1b882610040de81c3017a030402482d69c2b07040e1821900f200a2705c653037a19040e180c10176012c2b44df18e3226926eec66b085a216a544c81d0c3502a604580a91c4603c40708df100ce394a054c0fd01ee03ac6ee80671c29022e544808b011a10040de8409037e02a423f92f681532a24045808d037a06fc1f192f681173b9407b8ee5037e0fe40458e0b1c4d022e0548a890116143c20984091c520c1c181857f1c3538a60548a890116143c20984090b0a15f41808e1b84d2386a713c0eb1c29387e0de81bf25ed386e7148e3509d238aa6fdcf191eaa13a479949cb8d8e1b2401449af88da2bd2287c6ff008a143c4d7408b951237ec04589cb04d23d224e5ca891bf6086471c808b1e261b9c71786530c8215ac7728413038210040e1826504b60b5470f90df29ba23644ca89cb0052125c7968e1789d21c44a1f49cba1be3bf420081bd081e0104739837313960d3c0528c0881173b9407d8a891bf6086471c8e29037e09a4132825b1c6a389c70d84f31c2e022c1fc4e17807a1b9c27981c1037a070c01484971c561c44a6f8995126e23642538225256217441a081511c2d390624b85929c3f38bc15290de9bff0474a984dfb9c3e37ec6ff8ee51c1a03ec7154e1f9bfe3b9407d8e1e9c7307040e18495008a00a270fcdff1dca03bc70a4dfb8802104c71c82d51bfe3b9405480fb0992194c3248e1f1c36390471a8dfb0b253906276947d2a2d38f636b87849c732a2432981c10c92070c10b80430052125c2ca81c3038249dc32986410ad62a2405481c30382085c02180290daa125c38086530c9206fc06e85930f3e1df2706c4130812070c0df80dd0b1e0c0a6ffce2f01ee3b926fdc6f50ebe1ec43bf4df78ca619242ce4deb878e0dda6f2c04d2c8537867028ce79e3213ac7994a899dca2a247024cc985fe3a5265ec6530c92164a559c04f26c92ac63af92e0952b085c10c82809477125424b851694471c3c39d49af8aae130a4d2c4f32871267e0e081c327612386365878491bf155c36140a99dca02a47ac44d1981a029467340a98152100420982db09a2237c32080450082194c2b88e310552238429f89cb1ce9238602288e101f63c4a470c58501c6395a46fc4d111be38c4470858501c63782470c0fb1bfd237e07984d1147604042c28e2e89a32694054802b09a2237c4d782a70dda4b0c46b88db134e268c4708e0d008a3c92470c9af0dda0a9c170841308121d643c6876d0e2e23840228e6324ca3c32470c413081237746fd80fb24ca37fa46fc40108260b6c1708409060e194c320849d0ae2237c47087591446377407d93d31bfe267c93289a7275237ea511c04301ee386a470ce0d00863aa246fc6eb005606f415392c311ae236c46f89a71346238454a8e3d1c1a14fc0208c0f144612a254ac6eb093a1d643c693d30eda1c5cb298e629203236448049af935e01440228dea935f37dc0218e9a89a32694054802b09a2399c54a86ed2586235c4d3841308120b8408080f31c5e38f493287590f1a1c5c71544d1882610244d2830705c207040e19277020203cc7178e3d156249943ac8e2b0e2e016c3c684d1127e26ba558ce2909d638a471584f50afe38ba54ac0f31c35269671889a5038606fc0718a8901ba3782544c0f31c6128ee0738e14934b100420982db0152269451d8e67151206f40df8e0b1c2a0bac60381ed18d52a263208653015201142b8840108260b6c4d28a3b1cce070c0df8a890446236c4d193d301c6037472b4a89808a070c0df8e9b0a7e32f417580dd1c9528ee7338ea90dda38f411188df11c228ec02280f31c19272e0de89ca947738f40158653037a19042b88f250a7e303c25480f31c1a0104511c0871cf6046c5cb49a58152100420982db0ca607040de8641038649dc0268571134a3c9471e8e7b0a7e0aa44e5c1c7181d269632086530386070493b85710152100420982db009a010c0e181c124ee00ac11689cb134a03cc6fb49a5855206f429f86eb27a632f46078cc9134a0ba447084a5095204847368de504ba13dc73c49cb8eb2010c0e181c124ee00ac7148ddd0dd6272c70f825d1c6a13dc3869655271638bc4ca89372909272e174871900b222669e782428153100420982db0ca6070420486410386226451d8217043e49dc51180290ae2125c54480a90552594471e8e291c56387c4e5830305d238d455e82750ea637742758ab0815319043298571082606f42048e391eea597c1818ecb05d22acc0548a289513100420982db1476070c0e0821700521b1c11b81bd081206fc52a8a2723b207bc5484a3b9132100420982db0382192420481c314763a947338a9515120c0c10c8029092a393c7318ec11c7a2a949d18e350f9a392443a8aa910c2214c722882f1c813b060de96589c9f399c0de8a27014a38e2544ce671512382c32981c10c92070c727821900523ad624b859c9ccf399cb2b8e389d4b28ec44c840108260b6c32981c1081219040e18571092a00a410c83031c16393c5448e671d8238e2733c2a505523a92727ce4f05d60b9c7674e4f8ca61924320864f1c9e0ba47334e0b838606fc06e4a3b9132100420982db0ca607042048641038606fc7758e231dde3a6451d82ad0ae2125401482190606)))) (q (q (ReplayFast.packedGroup 6 0xa2705c64b0b25194e32086531c1615bab3ed1d12cfa0752a4fd21d293e1062b41c443087e3242b40c313062a3302b3fc049269d59d62209674acfb011c05f567b886e59e60ea91d1008e4cbab3bc8831db559d621f8d0ea4ab118c92a5673892a125c289557faafe0dea720c4991c8159c602584c6acdf007c0c3566d932a2364110566b8fd21b7ab34c0670ac1599e0aa8396accb12ac2b4566381360a7ab30c31519f9597e34c846510ed596e3d486dea4cb19d493255558ed65552b2cc88303114f9640f93e4acaf10e405c82daacab1e7418e87d6aca7117420c565191e647fab23c327044e3b141b95425886e5092b21c64b0ad1588609f85f8abaf01dc01455bd845e0a22ad0c3271d51567619087930fad560e36f882304a60e9aabfc40d05b955be3aa884a9047206441186deaaab029c15a5551822a0cbc1bb55478f221e5c36f551787be1d3c1939516aa4f10dc8e855238b661f72a8bc08d2a1b089c14454f58d1e1662a75c4d70c411e4e3c987990dbd5386389938aa9bf06f4b2354cd8de65332a02c4e928091e0e00787829bd7200c6f54f218a423c82a6dc67b24113856386938a8a0738542814a238dca288a664c6f1199137fe2138dfea987172cb1054978b865842a3ec4372b0551be21a957ea8d70164a7a539580ba4e52493c491124d147e248851ea5d30c649744f758d0a3dd27a6c44b1e993c1e3448f0690371a5440d4e9b8cde3a6aa28c03d29d5512e0329522a883198cade5439807651ba9a0c069268150de21595d6a84b19d4aa853b188ae50aa9d1c71705d61d643c64983837a260a49ac1bf12694d5e21981d2a4c71a5c7964e2b8e0638aa70ac4971c291446288946a80f301e4931534380a24d5a979c4572c6d4ba623187a9049648b295dc68d0d5549de49d836505a949968e881d5012a496291ec14303ad37ae19981451bd53dd622888669ed7091c9a14f4d8d02551a7a4c68b08be21ca796c46101b607a2792c72d0c1e138a790d4510ad53c7621c959c9e271174199816d078a207c1d44e319c6638c432a4f0d82fe5172783c66f0b5a1a9a77ec5990c7a1a9a777c68d112a1ab2775c45b2a4d3b9634c846510e53b8640195a09dbf05b422e83a49db71e6c0624ecba3c60fe2762c40d07fa089c16b4ebb86060c1c04a956e9d4710d47514ea9886a0f741138ea3aaaa55fa40dc7a7103621ba74dc5210b5a15ba74cc81d10893a5640e886e9d0f01c49944e679cce166273dc04f26a656aa73cc7a10dbd39ce2d7940c9ccf4ccc03985929caf1d443eb49c39036270a729c4650d32031443987951385392e09792ee8ac31194a2545518aa2158432a4e3584aa18a2717c059288138ae02794968a175134347850b0df2188ca3586730b86166a281c6f90a06538403c93bf2452389e3398521299538360348107034a061a6fbc1c10386399a664c355044932f62d59366933f0e14122494180de062a042ce731c0a3a6c7ac81c1038602140458e2b25e615944a082190052125c1348cc892833a6c0e181bd010a022c05d82a11eb24bcc2b2852d1d32267c27281bf197a4ccc70682e11d2a38bc4a04cbd810a022c74d8f591d32267c27292f30aca39ec0e181bd01760a842968e2b1d9638bc7254085810a267e0548e9b1eb238ac74c8365197a267c036806b00ce487c7138dfb0e4237da713c1c3037a02ec15092f30a5a3d6474c8e7b1c5e395a65ecf591d360d9474c8e2b197a389c0478cc9092e38541f3828099934bcc7ac81c3037a02ec150852d1d3237ec73d8cc91d463c74717c6f31cf1389e74d8f591c56389a65ece9b25e63d640e181bd01761dcc7548e2b1c5e38d47298cbc9c6b3d6474d8e2b1d523a641b292f3038606f405d87731c5e09f413481c1080219242048641081e193c0df808f1d0e00a471a8839106617cc1ba861b074e054474ec18b036138d62008409090238d2743c4010c9210243208e870d4e12047144e879eb23aa40e086490812103c32781bf1066186c1d3818b15d63a1c762838507223c1a717ce9b04d2194c20981c10c9210240e1849700da138c0148e0d060216643d7881d10e622144438e299c5e38a274dc00d007e022a74cc1bd03860b4c05d4e579e1a3aeca1b8e56999306f40e180bd0a5a02ec15086530c92190432781bf1d321b9c73c8e9d21be1c44a6f89931c964ccca3d8cc90b253a663298649037e3c3474d87110dd21ce44c98ecb28f64ccc75d82ff0b25250678689411d753a5632986490c82193c74e8e95128301944a04e79807a39e273dce991db600f473d4ecf88da2c4a765cf1301de395a725d0df01de392a760c03d0de64b0a754c1bd038602ec3bc80bc9d4b1bd43be4e75803a4ba2729c01b003a1bd420984090ebe1ec439086df1d4a1ebc73a85851ca53a963248409081e193c40a887310721fba73ac6530c9239d43d74e7b9eb206f40e180bd017614b415082d31d321bcc73cc4a5247a4b0a73ac0d90b2939ce07e8ee496cf08240fe8b6683e307c45b649418e3e2502736c6f329b5399e10b80490051398e17082429ca709241804e4f8a0239262ab893a9c8b0b342af80c09c7338e40f781fd148938e651a81f1161938d60de81bf1c6929ee5348a21041229ea71ace3514d208145104e3583da07e451a4e2f837a06fcb174e2b8abe4bca714c1bd037e) (q (ReplayFast.packedGroup 6 0xabac11c44b101e4c447a658218fe2210ac0fc6fb05b15ab62db96acb03b494c32592a6b0371bdc40258198ffe212ac0bc7231055605622a831b0901604e3ff86deb023126c24a85f2b01f01240238372acb71e8cb2d5731b00a5cc405f580d8b3a135c2de42b5883e0ad2c05c7610b395dee190846124ba5dec125949eb01300340a5580786ee01341ba5805802e003405f58038046005405d56f5845a5bd2c00cf4d17d55ffe9bd92beaa671514a9995d2affb497c8e857fb934e1e32bfcc79f2c655fde3b58dc0afeb0a640579448afe702fc0eb48578546215aab9c7f12ae55fc624e8548afdf1bec37b8378afdb135cb8fc68f2e3d5dee06d977aacc359846d257eb90fa33fabf4c5c324a712ac92957e7a532225c89257e58dfa1dfabf1c07506095f8614c95eeafbf086c10c8302af974fbcbe557dd8a4e532abedc69110ed5f6688f90cf055a400abebc7010efd5f561258304afa7203c43557d1866620043fe9582a73b21449ce57cf8f4a1eac36f57c9af924d3abe6c17b02ee00a2be5c3052c82094401457c9808e01241bc57c78c7a14a4b3e476381361d8abe2c87d196d0fae33b843707d5548e3a99522af8754d430257c18b961952b7dc43702825beab60c69724165b02bdfc2f302aa5ef611c83a4ad0b509421b81bd0cee52d44c187832d0a549abddc07726cd56062cc85970a4e5602bdcc5af26cd2cc60de920b0cee2cc2652c45f19495ede1b9870506ed5c3e34b970eaf6b10dc0a083790092073abd6c077030d18c64a7895d0a8618c42ec535f88560ad49af885cab4f1174ad356538666594ab40d6812f5a346a159c0a70ed60acabd9d47d080a57dabd8c281051201ac93057af851a5e5a2a3c2b52a1e23d431a892d0a8d5eb6189831119c15eae43c8edaadf308e41d349778e9a0a1211ec13b2df108ee11e823b12ed5ea6037818090cb111c4ea891110ca248abd3c13306ed222e22c888aad330a3415748758d2a21d43d087a72d315e9644395f6af471d3c42557a18f1217aabcfd333001a4d3abcec45723c55e6e3398568af3320043fe9546af2f10aca1b935f2aa95e5634b9632af27111c2278d82af231a5c8fb578f88b25b12bc6c31119f953fe3a887dea3af115c8eb409d8ca2027429394feae0b16ccb82488b91165b12b5cc0ad059a5ae40145667acce18a2bc5c29306320b5abc4d333001a4bd2bc3c16b288d570e0b895c2af0b554c24057838b0a478abc0c45709055dfe322977d815a027abbdc79f06095de69a69446aeef13642cb57758ef25dce2d787daaee3172440b87fd2d355dbeae096930dbd5db63978848aed7031441a965eaed3163c310576786660e92b34c0692cd15d9634b97638c5201bc8f15761886a050405981ceaebf271cbaec9d51e995d6e0df931703c15d669a681e0aeaf18e431e859caeab01a40c0575389ae5d463478592ae9f103416a574d807e023a705c68f1c155d2e00780dcae93173c32a4e798d2a206c73c8874ae8f4e34b83435f86be1062ba2c2972d255d0e2d18d86ae071a5c314970323c55d0621a823302820dcab9fd16521925cf60cc8fe2ae771d54142573980d2061ab9bc03f05a95cd622c8482ae6708d475157318022061ab97c25306055cb614482812e5701ac99454ab80d652aab94c04106f1569e0bd95a6ad1f118cb475727903e3b92b92c31d05264976230925cae4702cc16a57218f3617aab8fd4310c395c76b3b8bf0ae37220cb625719ae32061a972d2e50ff126ee34c846513755c6619a810706e55c5e206837aae2b108442c57138f3621dab88c0c704720c1292ec79f24b95b5e47a85a32dad5c3e20283352d834d348f14865ad822192b86c16f03615c2e43587890fa95c26401813f06f15c1e393882aae0b1d3c28c568f8f521e8cb47570382ca4d32b80c801045e0de2729c0c50f1e394ab7fc7fd108d5bf614d96929c17382c30e56fb845a0dcab7cc22d06f15bde20382dcad8b1e6cb6256f582760dcab79c77905ad5bc634a879b1ccd5bbe033806f035d5bb626b8596824f1ff4a3e41258b46127c2a24003824e000c09256eb8f3e16bc3ee56e78d2e1e7cb7356e9827e0cd4b6456e781b658cab72c21d2d215b8e3ce80c4adc305bc93156df8ef24bd2b6ec1372b595b6e428829708315b6621a823510020dd2b6bc49f125a1512b6ac68f2c655b4e3a78846a5b705ac96d55a18ece5682b68c879103e58aab67ccb5019634cab44c0b92d115b3611a880106f117ae44185eaad971d443ea56c982ca563a9a6c0d726995b1e3a88327044e0a02b62c69510e95b0e2e1936cad830fd41768394ad7f200436f53ef81b24fba903c1c1066a481ab5ec2f307ea0e62b4fc0d52d3d5aee119813b06f10fae0a083eaad730a040358288ad6f4ccc006932ead6b447c892885322415ace34c91f6ad6304bc0a08028ad5f19ccb3256ad895615b2b55c441088631fab54d6450c5151e63af82d6937726ec0389478ad4f0c4c69956a585161062b51c22706f1527e20683ff0826527ab50c40d07fe0dd2b4fc0cf00513ad624c8eb4ad3b18a49068186ad370cdc3f7569995362a7c36f569796ae2d6c36f56958cce19ac62a540b903a502ab49c5270ec95a4619a8028ad1f10d4903921d066e1b7ab46d4251b315a2e3a787d4ad1319dc0eb5687849203541825685825e) (ReplayFast.packedGroup 6 0x1e8c17d843923a6487420c98b3021a5d84762934d263b1b1c3be4b5b87ba5c024bbc2af109a21d434c80c505922d6c9c0986d295a119431481bd263a25dca9f8437305a025490e92da92ef4c741f3887505920abcc368699018a2d6c9c094ad08ca18a477281bd316625dc21c98c10e9a20bc91996b531020abc43a8ee5102a0b24a478b5b08ca2c2473c56b585925ad24bbd38108ca0314426921d083225dc3b1531d90ea0b24a47931cb0db5c9c157572384525c8a17bc6750be90b26c3682af08ca1a6443a81bd109a633417b93810c5210e4164921d16b64d34c68c0b3026a073ac66c2af08ca1a6443a884d319a5d8c31482c9319f1194b938309030d0b2621c81bd021a041c16481ceb19b61b417b82aeb1670e7cc59586d855e21d4219978107b23ef677284332f02119434c862907365d8c9c080c5037a2134c5984190ec60b240e7830924f521d6c3698cb319256b424482af12ee21d27c6d2bd1f1a03dc7de497788ca5c0c11489769f8b3f1407c80ff1f153f1680780f11f8925de772881507ce1a648fb80c5270252b4232970312ee39e2c65ca41040a2c224bbc08712ed63265228205161961b643a986d055d631e0d48628b18b007c00c80dcacd7482cb358654b187163c2c28512b1830f9cc12884ab17f30ac1028d4285ef0bdc19658b3821a2a7a43ac8752a3560b61ed822d010e09faa8dcda5040a319254fc7eb067d21d6c5982af08b257dc6ac82af2a3660b477298b307c2121c18f869923ee4e0474384591dca205454d8a9f317e21d2b7cc81f2df20ea40aa81dcaa37546cc5958bfae0662f63a6808704620a12a8dc3e1090e0c7c1868427055e31949668d330372031434c9381051a1e248fb80c72a363602c59cc6503fe2fba157c2af1ba9621e06c8304aa7b1094332953cb05b30540f68c72a533041c0f042af855e4a646d2820b07ce2fbac13c6fd1009603609b91cf0b795f9e33b813531655e4e0b3982cab5b56b410281f9180556b662081ed193947be8f78f4ca5330abc6d28205041607e46328bef196a5e4c6c097e7249e496c6e4843916b62d5c6d292992d4e34cc9028d59026e5d84b8795aca40b10841d89441240a4b1abf3d24f19fa59846d29299065a34ccbf3828d310226f4a5a8dc0af270abc6d281f9196a082cbc88beeaae3200cab856cf98fe07b461156a982c2608ab33c17300ce06d2a51c6932d510abe1578431064a121c24283e108ae4caa157ccfd055e10ccb3383e126ae48c47d297811b9234ccb6794a31b025e4c65a8663051a1a14c068d592a7e5ecca5a80a10fe25fdc9af580d83760a3421587f706625e5c49198971b82241c46788fb0cee077417991d1070a6032b33c2af0866621c99542af88564b346328457037207fc051866b17de0f8497995f7090e373c6ac830d063e34cc227828d2cce06e4c1382af0391599e22784572f223604198880f312e244c34b9666ad1310e4b44523d8cea10e4059923cab0b115cac258bb88ae52dabe9c44b2fa562e62189558b0ab0464c2a58b7883a0d62c5ac10d0fcd62ce05a81d09ed70ce47b553e3842a4f8c12058b19a0a0ec468758af8842216ac56c04b265d48be9179890b143205cc5058ab8b921952c54c8170b92186ac53c81710425702c52c6752995628ec02974cb1432084b275787a69a5e1c014589f8b96044c2088654a59f1cb4967589d8b82127c2ec589b882a47ea6a4c11d1a91626622484511b05625e1468423113d523e219948eacaf1de4b2b589586564c7ac49c7f719596246213885c9ed70f447b5580d822a0d62a7ac68f301a53d2c47c00f003e053a1a5c0b303ad0ac6478889f06960ac2c46c62b10b55be646788d3113e23f419796f905e5622e9598804b11310ccc43c457310b0f8c24157f7afee33f2c41c697037a487433b89830a424834b6058819b020ec46ac5869845261a2c3fc247079e3b7aa06c585281961f61e883a6b0f708ac16c587984560a02c3bc3e70ea20a1ac3ac2d50ebe1c043be58738042006c06e57bd87ea0cbcbde82f2b0e3207c43b56d188be5b42c37c979102161b622c84310d6161ae1d98396aabf10c4192955eaa87111caa15869816e0b52c33c7ed0b960cfac32c33b074d0d5e1988356b0c71e7c3eb541b8c72506ac2ec319048e116c91653118a12023a3f7c5cd0fdd3e4e22597d3101e057498840fbb0ba03ec0808f92b0c31574905585f85024f0e9e1827eb0bb40940798fd6867b213c19e8418b0b7007c00880bcb0b3007c05e58578fee198c08e959aa5fb1154218831925f95f4e34097d28fbf1f7c2c287d6b0ab047462d5853a4565102c28c229010e0a22c27c22b100961364128848b0975a9c6d2524988ae4922c24c229016e0b62c23c03f0179488e22b9222b08b0c9422b843125f9610e0589644b0830574c11583f901e25eac12c281304a0a1a17bc0c505ee4e02989c2a32625576e22a95dab07b114cbc6c3c90901528ebc68d32a82b1c9436f43458d2e0fec8f142af869e0d14a5182aea737011ca0a939ab04f108cc135793af26343c2258d3486930d24157583b865621e498f583988be207cc1bc88710e560d6195983391224c7ac18c32b07924fdac17c0872c4960b619c8f6ab0570bdc196476385f61d8ac14c3c9090d609e46088c7124623cc1a15825808658921a1c3f50686))) (q (ReplayFast.packedGroup 6 0x52b48fb92faa5d70f7404e87630f7e1ee421b967b0c7e594ca5682869c6b162c339979b09724d3ca0642f98c8e19442c9409d85f2027444894252c5d08ce21792ea813b0f7417c8697100602741198e410fa61f1c7544233886a08cc1ba8379043a051cb874233886a035c068821704664d34b7297a6813b0be406b80db0d2e0f7404e87d30f9a0a1cc899288813b0be440183dd284a5f2406b80d101b61a5c0df8e412d7e148433992a71ce6164c3e187c9275e102c201809d1c695afe34b8e4105f20f74a12889101ae034406d96bf0f9e4fecc4092faad7f1a5c3a887d925122384c888286813b1a5c31480d701b606fc199963f013a57d42c9567fa69e15baa39c5c728e5598e27b9174aca706fcb2942f985f20c9cb3140b7816e4af42b6566385f20f743a8950cac535ac48e843a1874245ec275918c9c7b086c16b492587423f2c3b7c4e91f9d0e8627884f722d50d7e32d86591b190be644882f906be1f3c3e983a107be1a5c72093fb32350d7e17c889106be160c3e6876f07430e84b17476f87be036c06880d723ee2d9c1438289045a49843b786cf2d7d1dbe5b3828725b61b3c93043a187be24921afc2f911220e841af85210ede1f0c71e930fa96a58ba71ec52107be1a5c06d859323ee38d692582868edf0f7c3ec86530e9220e4b1483792f9204ecc7c435f85f20d7c3e18e3d07be06d40db8287051208bc1b88785108e1b54b8b83a286bf1d443ec42f98742598c29085af05f21f243e783dd0ede0c841af4653a9ee15a4b3f856c86bf194cc62990b06be01c499980dd0ada1e0c9df814b2e010d7e142930f06bd1dbe290869701b6035c720859327f65a141af924b2c7e01e21afd1df050a4d3ca7b856c85f30e84b3185af0a4238d41ee87510fb21d9c3ba876f010a2d9c143828900e20be411694f72dfe4c8c2c994af0c8e4ccc9a782fd086e0d7ca9356ff892e1cc403c97710dbd38d6b3185af0a421a5c2c983dd0ea22d9c14382890e6208b471a566391221d441ee93fb2dfe1f4c1438289045a6364038932f0116036c06892fb086e59ec0e7863f2d620dc436786d5108e4984b31839cadff1d4444896ff064263641ee93fb0d2e034406b8e4130e64bec21b96b1039d61ce060932f086e5f1cb7d91df0b260ccc92556ff87ba1d444488b67050e0a243ec822d045e23843c298d90d2e38d48e556bfb1fa06b2a67c5cb299d301eb5f8c0b0626301ab5fc31506223072ae4c2a7054a408a987d4f70ad149d649d84bf252e1c0c1bc4f8d9f1a13025c1c6f9277d1d4e11383dd05110e863a985b3074214622c6c22d009e0de22c4c44b261e0e621d0d27506421f2419587530b660f7426b84d900e6163424b851b074257240da813b0b12492c5c1828501a2085c96d458987ba06d48fb96ff30e60be41d19693108e1ff4b5f43a187ba01cc2c68589092e0e849258285042e5404b4292fa87430f7419996ff0432095c1d088470ffa200436f876507fe026c20382f906e60ea402797cc87430ccc41683a307420dd41bc8629086e013cc62814aadff0f748ef8285042e08bcc7d96930dbe208cb7f58fb880e026cc7d591bb1fa06da4b7c96f10b155fe9258284a4eb1d4c2d985190ea60f74144822f045a2d9c2d987d90ece02142c4858d09b249d271ac58d092e01c406d934d1c6a05dc9255275892e146c93a95010ede593c96796fe8cbf197c32d865918a14af6028957e9f1b10dc0a0804b039d3e267c692bd01f2040c7c45919866a104419b9748b22f10dcb72837706ea085cb5845698cee15a2c8ac3a30c354fee10b93fab2271cbcc88c3a31c692d9e10b8b6697eb02945fa5473866a51ca9d7c6731c4e4adc9f084e30972171c9d74e3d8d9238f2a67c335299d238636088e0b21f0114261590d92766432c75c36931d564362fa83710be5642e007800d01b9642610882071871555e34a965f08ca4f7c3144b83836e06d4095818a96cf086413f4203a30e46642788fd083ef10d4aab41f183ee07c40fb8b8304062fe20fbc20f16cd07c60fb81f0b20f1bfc25f56718dfe59c2c82ce1b0115640e88583852181640605380a317f9520e4268333290563fe1038c2eb1fb04ec095934caaff10d4025804f2afd63ee10b8257288a5d9ac7cd3bf0ad963de27186cd0b9d5c5e095813b27dd4c1698282d905ae011cb8b58f5866a04ac08958f382de1872c78c0a5181563be1888d18b1db170ca6585750c3963ae49d836b0bf163a621b81bd2d234874b488418b1cf10dc1448287045a492c2ce863d0a9e075a887c2eb05ce443ac72c2f12281638e18a831318d5638680382ad21a1637e5fd8c6cb1bb43cc1c290aab1b7447487d82e922c1636634d9308b1af192c2ce58d58cf61812b37c0172cdd2e163b5842b1709634e1468546b19b08344ff58c1803200340a858138d0605840ee47fb8ff6604ac40d257036d3ef67de948eb0db489c42d56278dfa589c3be584b8662625abd4c1f919115e36219978ca92f19d4a4b574b8cea0752b9ac4332e695ad6033974b011d59860378182aa431c0411b4ec58e8e2122157d343046e1c042b4410d855e04346d2897783f232d24a0d8b3083121d6c62894085f76314bd442af90ea0abc219845931090b2600f83392a41043615784650d3218a49c088750592523c0628ee5037a21344bb984b2cc2) (q (ReplayFast.packedGroup 6 0x13ac8c252d980ca0ba49c292d9062d63ae8c284e72345639e8f9898cb1cb0ab413a90eab1af019c04758cd906e20cc8b2587386a20a9c110584390a644b235dc7f90d765362c20d0e322be46e4c09c03d29d1602687590e310a6439abf9c351230142061aa9080afc3192c31e85f2af9333d43b58db8af8f081c60257b38d0e55da6d5c5a70b4a36aabd3c42f275a1202bccd78107f15e4e4299142af0b444c4299110aef70064c04577788625e12bb7c4eb0332465c9ef90c8aecf10bc9d68482ae673f6c7f188531fbd517e33685f30c861aaa9c7d0e928be4e3aa51c45729455c5e33881d6ae1319b48f0570187ca2244bd156ff801e00340449880a7d3592c3be885127d15bf61989840ad9316c495a56c788c21a649c0862902ca5a7ab5fd24f2c5d5a6e1d88472ab8b51043fb95c4ad2b11440ee568787ae5ecab38c3dd2d8d584633a96108f0706f43c155f58892604a1e7c3cf2f2508f61ed823cabaf10ccbc055bd825a5b22a67c65d2d2937ae21b8deaa88b19b495d4cc9807233229d7c0d32fc14c163d296fc8827104c042876708020b6a471c06511c53aeebef8ebaa5e301bca2246b58e1a1ad295ec0772be94a6621b96b12dca0dea92ec44b1a110cf60e0833ca21f1bdcb995069a50a4f7cbb34d13888a110421f8d12a08b1b1c36a87849e1b3f2c2798fd89d6b3ad4822906905d2412a75ad10f31ca43ca725c42b10b120666468f4d19411fbe1ef97088edf04aca6747538e06131a3a0c11503591cc623384188b231a3c30e41f79c565a8204ec1f707ba06dc09b809d112258ba2b1c64331ad0e7603b84e2853b005c00680ba846b1cc436f41f7813a2244c6c41458096130a099c5652ce102de14e8764813b1d043df81330f661ef43dc8697013a07dc05b8803028a4a24751881926ce5044a18990c828b200c3df84350f6638d43de8697106a05144c29367092e161cbcd84b72a8e5c3c9784145873a63ac0a240b782661d043df87b92a1a0274099874103ee1efc21a87b31c6a1e443cb87bd0f721a5c41d8835016e4d9ca1885951e1a5a6c24c876f0dbd02de41d809d02661d040fb87bf086a1ecc71a87bd0d2e125c11a80b723c6511c203807705b6610ca1e4235892e02743a083df106a0f1c41d813303ee1efc21a87b31c6a1ee434b8f0d0ede551c19b97710fde5eb40f141f78f7e10d43d98e350f221ef43dc8697037e5c1428d84d709b628ec2c39799257a16444238ea3046a551c967884f066e0ddc9a981f70ac60b6c203929925dd16463df84350f6638d4bcc883507be16440fb84b10ea6551a2c8d2bd095a551ca23970f0fde4d820fbd2bd086a54042c882d71c9607da3a0c133064e0f74099809d0d2e1d04a86476f90021dba3a0ceb5086a1f343a08749106620e43e185991c6a192cb4d84c4828b05140fb4f0da57a13023b7c2350e11131636f82972edd0d861d0824f9f961dbc7ec413386c2093c34b809d100604cc3dc87bd07ba4a2440c9367282250c426248198d2e56f2099c24f10060d8434b809d2c6604cc3e683dd251256f42ce864b0c7a1316c8693ae828f1b0427141338d2e3ad440181bf0b32165c325863d0ca214a478685f3028e04cc26294470d92575a1b0c24f0d2e02742d988030e9e146c28c84b109ae136c1b08f0d0b321ecc3df83dd06f2085c40c82869e1b192c31e85f686c304fc0999361288d093e04e824f06c21ecc34b87c70b32149cb1985970f860f743c288010e02211c9d693df03c10d863d986970f8e166429396330f861e1437f851a849f027434b824f0f7e58cc1ee87cf0fa64c14bce96870ffa200492786970b3214a4293863d0c96165c75a8f0d24ba4fec14291df0dbe0dc41b084e12d7d5a1e34b8597108e56f69ef81e2a60b1a5c2cc85271d6a5ddc28d9501260a1ff440086df0026131a982c697275d497621b8f0d050a477c1b897f2849f49741ee8751051208b4ade828716ce224434b809d10325a1c3de8eb5249e3c342ce864b0a4e14a498287fd06e20d8436f824f2d7f00a4089816525f54c1634b9304ad0f0f743a88b67050e56f440c8697013a1f64a0c8f0d0b2a1264bcc9305adfe211a970c76b204520662d9851914761f64a0c97990f224b8440c924aa4bb1d441ee95bd05122d9cb5f94f724ba14842d78568a4bb0f743a8828916ce56f4b5f8437050e1a5c04e925d0f7a1e7c78697c70b2949761ee875116ce0a24ade96bf0d2e027475a87d92d0e1ff41b8930524ba1054bbd5305886e0a2411682870d2e4c1422e98e6ad0f1a5c75a8289045a0a1c42396872dff0e8c0f15687ad0e1184b209916ad7f1a5c0df85b30a36146451d87d92a02161c3c897990cee4b3c423567b8a5216529d7d1e3275b10141fd8374a60b078403a86971d6a06fc786859d0ca2149c294829f2d213c369258f0d00f14bae9d6859c9c7b007c00880be8ea70cdc978439db1d6164204ec09d0f7e0e743dc87529c6b085c71e4653842263322c8c43526090e7604e87bf0f7a1ecc1ce94251c6a03047c4439d87ba02743df858b0f3e1ef43dc87b311221644329839d2c5d206640c8846873b5adc3b181bd086e59ec0e7863f050e0a24a568371073a211a2c8c3dd013a1efc2c587bd0f721ecc2c88653a5d6194c14452eb8b1e1ef43dc85188b2322441ee809d0b221efc3dc92eb050e) (ReplayFast.packedGroup 6 0x3a3a684ce0d0e6d03be7e1800704e2096c72a825b04e2090400384e504da191c326806d0c3e50f40774c0383aa0802077c403081611fc20a840b060610441d28ec71dce3c0c7b280ef1eb90806b1795ac83e307c49be820103ea07ac6204201993a080460146b58afa3c52120c6b5000e139468493df092e3f0c138826d04b609d4428884f042e211c38286df0e161ca412040ef870e0ba407742419d8e3b9c7818f651eba3c6c1c382e90dce267412046b584b609c400384e51a124f7c7e1826d1f9a1c2c3948ec71dce3c0c7b28f5d070e0ba412088e723e226ac4c986b49a1309b412d8271000e34247e14e599042186a684cd091cab3ed46858f3509da3b1c7818f651f0a01949768e338dc62672684cd0b1f9a34247734d0b9e6a13a478d4d098d821c9c79a841508160c0c272840309d213b47638f031e8e3d7478d82e90a1e26b47c2847f05b638cc23582a9197503be2358d08800f09d47ab8fe523e209c40038d0b0e263a24a6c8f02800f096c3598995126e001c385871301de3ed2003c26d1fca3b9c8f8884f109a001c68593ed276e0dfc72a8e591cbb1cb430c882a9cb34b148f89385276e0dfc427884d1cb220ac39392e71e7939662ff84d31e6939567f291f1270a09c472c8e551e0a163ca3d8efa9cb33f948f89385258a4bb47358f7f0b1e39469738f3e81df096c24b804310a2213c31f864d042e3f3436f8ebd0e0a08bc76994391cde0694083948a800f09d412d826d1fca3b9c8f8884f109a001c077872d0c324f7c7e6882b0a120dfc76393ed04820ba472f98c302063d3a077c0ef1a17096c763400784b6001c76380ef80ca3cd2003c25b04e209b4773800701de15fc68581031d85342e2bf8d0b02063bfa685c38702063d42077c00704b609b41388fe51dce47c407793ed1cd60e1c72a40ef8c8e102c72880ef1d8614247654007892e1044205825b04e20e9c1368fe51dce47c44288415109e085c7fe83011a163ffc9f682e91cd21ca47e686df1cb21c042be80071cca14e472e4fff892e214442782171ca20bac76887291f9a1b7c75e87010afa001c76685391d85342e1208d0b1ca214240778ec29ffb096c7f291f11ffa09047634ffd84b63b1c1368ee705d2163c7ae4fe593261acc7e14fcd90a2213c10b84950e0e1b7a7e1c2751ead3eee174875927c53ed638887131d7d3e167ad850f1e8d3c9e7638ee727da397a749cf371e3e13ac7044e0d8dce1b947934c898e3e4e548f98ec09203240418b49b5854e4b0a3f5d01d09d2405a3b6c2a71ff91cae38197088d7b052cafb81508d7710cc0e746b98e421cac141461788620ca42424615909a5a3a2c6c62907f1154e23297a48aa31164c1b44018d1a115c314423f8a4249ca07dc833047e03ec134911281f703ec27298cd106610048c2976f1fc5100641980fb0a0608fc200852384c6444a281d8f9232d1006419882f319a03ec11f98f931f610042bf85230a063f947e18fb5007a6492291d90d20d910068808fcd22e6098c2bf913101ce417a11fc833105e633407d840109ca46148e191a3047e63e47f1919700665dbc9ef857f2192142e8368385321a4a0413790ea847f09d413d90eb228e00f4a7488d723e208fc9ef91970e3e01949ca9385324508fea7488d723e243244c6838500c2465c11f857f05ce41b2200c4e50b3e63ecc75827504f609a49ef9113230a470c8759147219200f41c2806129d2235c8f89385047e4704173858f20d903ee41986bd1ffe100407d911304d2098c30a8fe28a0709d412e8fba81f744241348263323644ec281804b01f5100641986bd08023d9cc8d85110e9a139402293bf0ce609ec13a8fff319a20bc8e1919721d6451c1a886f10a46235c46e91f1123e4e5c4c6837f2192142c2fb91e10b8e5ce40c6991e8a17142c706452384425374153902f06ca46f2285c833105e470c13a90eb319a0d4413d85d10ea21d3439188170a16185c86481970b19142e2f38511092a4d4c2a885530a4646f481782d90dbe6394550440190663d9c419882f0d7a3ffc8e184010a163f8c8d190eb04de185608091468b1b0e141dd891b0c2a47c435c4401b19a20cc7ff84e527be43241c2874d06a21bc42c684010a163a4c9df85d10c2a5cf41dd4615923a246c4da91f10d7516364198723105e20dc3a684e51ffe08e410f98cd0eda16341c28c888b1b12542c68379275a0dd483493bf0986179c20787eb0ce61b7c29186550c2a39e44154c89b19a0d4427293df1ffe1af43a8874d106e20cc7c2944d1d264efc26185211e0e34f48d18c8920124d4c207840907494026c8881b3177132262d38697191235540ad81b5176d3e16c6683510ea2209469e4e938056013cc8892808edb087c9ef821d0036004c27193bf0986209471384011f0a3a4c1ba83510ed93ffe4198f688edb0e1456046bda9de1394c66874d105e20cc3b6804504ea09ec2878511277e14b42e89927206a3ffc804903306a21bc415386bd0441649e3b6827b106603dc8a3592586a253a446e891f323d1db63b6883329de03c48175923a0da64862c291c0b23f11ac1df476d90663f8a35ec8db11ba268c4db87f90d7a1db2c8ecfe3228e03cc817591b9fc6465c27791a2b2233f8c0cf9098b1d763ac8cb509f869e0d4484f590d81ce451ac7dcfe3230a13d48d158f99fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x50e426985d11ce206340268369029e041c0ca8e8082031b9c427836b0e0a20142e884a7246a544203fc02f04d63b9c02c938500fe058c0808f4e82c7016c359805b00b201fc99b8fcd0e520404797407f80b24e1402d93ed1f9a01fc4c980f302c61ca413985851cb509ce02d8059266e01fa0b1c7071c7e53cca3d8f3c80ff01649c28fcd00b600bc139826b00fe1c9c7ae407fa9c201649c28fcd02c61ca403f41639f9a1ccc7278f7680ff3f3439985851e4d016e0178273000e09ac70480fd1dd100be0178f570e8e085c37d805704de01fc781800710a2213c7e686df1e6a016c27587510eaa2c9202dc05b1e523b74201840b10661d542408f2b048226ba02dc05b1d7901fe0178f03000e085c704826f0df61d1c7e6805710a2213c36f807f1c2209046f98403081620cc3aa8481135e384a03fcdef00b7102c2088807070e0e9c3a88aec80af21444278497282900be7818057000e1cd4143802f00b637bc6fc87130dce4ce46fe807f000201746f187370e26265449b800702c615fc7004163800e269495c8ddf0a5a03d602482c5265d01fe00393391bfa1c4c427884d00fe264c8f892ed276e38441bf8e5c80ff1b9c031c7130e6d016e03184f10d6613c402d933680c700bc0038735050e3c0c02b821700fe3af402c871300c64e848f8899323f213e478a93c71e461f2c0b140639e1e213c4268f2900c6186439693df0dc220ac272837f048901fe27b86e700fe22b44cd95111d8d01fe7818ec700b20684269406390a2194420b86470c7e3ca47878051892e4b3a017cf03000e1cd41438063117a014402b802f020e3b1c03f80f506e31b947b040f5805a13c48e6818d11c6037c0378e5e80a300bc2f8805080ff001c39a828700fe3f3437186e51c863de4162856511c101fe03188bd1d8e13c499d402f9d8e1adc35a802f1ced0146278805b09923f34385870700a21cd4003884f098e53dc40285190b6e0d0411383710ab203d4763807f0d6f067c73b407f80fe22a445582e1123e502419646b589e222ba07ac02d005e3862031c0071c0e3f340038735050e018c35a8f3b058e058c47087cb0aca3cbc07a8e2c8d6b018c0038735050e1c1c24a88510ca2105c323863f042e4b3c7ad81630f922122031cf031e6a3f343238707042e125431f88510ca2105c96786e30e163d9403180f11c4253cc077c0ff1d85018e4ce93a080af3c0c077826f000e2144427821700c6201c45e80571d923a2c02c93a10332239447588ad0d6e3c7c246803300fe3a4c27a84971e9627041a08739102208ac35a86de90231c7410a9625046e3dc437087010fc23db44c487590afa3dba39cc0491c6e037c2bf8e608d6f09bc7648199100e3f3435a93430682270235ac26f058a38dc06f80f51cc23d2c2bf85850e65015e07780630d6a3b1c02b81630e1e22f402c93a111d647c44568993278e3a340cc89c106821adc2698f228d6f058c9a182c501e238ea02bc70f117a0c9c02b86b30e6e13e427b84f10d6e1b8c39c8387274223a44bc881110c2210c78a87d31e55210e9a183411382066474447399d863af475f8e4f1d99015e4c98999133647c448f88ad274239fc02b838903320eec269834126863af235ac0630e1e03bc45e880704de1ad419389c51cfe3b4402b81990f821efc3db8ec31d9a13e437187391086266c6f288ad1cde00bc03f49c580b247e427b8ae28d6b058c35a86e31d1a2c7c76646b58e1e1cdc4c991f1138a13e49d086b51da12716763805913891ad627b84f10d6a3afa0b1c85102c52c7e02c92ed23e2264c47588ad0e1e06644e08341163e271403f80f127161b840158237058e0b1471d4b1f8332016497688eb115a134c571c4f1133d1ad63948fcd0d69267e79a8f1b1eba1ca47e648bd800e381a0b1c2c72fad018e077826f000e018c7038ec702c61cb47b244d389ee53f20b1c49710a2213c10b8fcd0dbe1b840b18f5700b2267c74441639eae13dc78d406381de09bc208840b074a001c5718fcd0482018c26981631c1237bca3a8df882c7134c0b18b1e89a7213c4268e8b1d223a147418fb5105617fc26993871c2d058e1c2819902c626349938f3682c7213c42688e911d622f4456816300fe17fc019882b1e512c7e7648e7f1d7e3af40cc86e72a252b8e763870b000e018c077826f15c61c9c7b98e111d223cfc2789327033223ac8f888ad132603c403f94711c8e00bc7c082c51bca39f2571c00700c603bc137841108160e9457183851bd23a2c74284f1266e2c7a706d2c527e12b8e79a870b276e47c44c988eb115a23a448f86c104de001c58f8ae3064e189400386b31c1206641dd807f068200ac11b4b1f9bd23a2c74784f125192b8e57184e527252b8e6b986259eae13c470340ef800e0a1c3a382170822102c1d28007050e1bec0778851109e3f3436f849704821d54323864d092e1894208840b074a21345718b1f164e203c7848ed5070a3a42120ce071e6a13ac78d40ef90a2213c323884d0e4620acb2686de800f214432884170c8e18fc10b825b04da09c40038fc3048203bc70684970e5a4b3c7e687011caa15f47198f029cab3c6c2798f469c673b1c7738e891eba3d6c389932705d249fa706c41108160e944278647109a19347da861d1a1620ac3938f031e6a13b47638f851c6601944c68e81270a) (q (ReplayFast.packedGroup 6 0x44cc43c80f7203a0b4c3ef45d5a26e139c8944551892e1254a0f90de8a0710c49e443a1a1c20a9c8d64273854a40a212ec53f152d0826104917509d24662104c4ed09ce45ea049c495092e024c1d08751092a125c04983a104e6154410488391066097442f850304c603f40498497092a174e89484eb2265140e0498497092a174c8ca919322061f849d083870e3a140a2e9c4eb2306460487f871b0fc24e841c38503b0de23a212ec495092e024c1d08209106620e41398551117a140c2ea803309d646548c98601220609742e990dc8c03125c8c993a1070e263c474908d123e093c1a083b908d2225a127c027002a125424d824e8bab125424b8093074220cc41c8551004e007400a849b22d6460c8c085d521b6097487f8991131e17fc30190892176061c0c1845d250a093e127814e8bab125424b8093074220e48c08551117a00c42e9d4e906a2237448f889708d206841df4503892a125c04983a109ca082441c8a7b117a140c45685bc8a07082445e8897031a125424b809307420824419883904e61544234850306fe0ef448e891b11b247c42e9803309d646548c993a129d2440c12e90dc8ba7125c24a916b23024e5c87f825d21b600c4a744503831a125424b809307421b3c2728209106609cc2a88ce714f622f412086dd004e007400a81b5036e174c22b924f2d8216f4930867702a20d0428184eb232a270488145d3892a125c04983a1041220cc013801d1a12062a281d183138243fa104c209092a125c2818de12c5a2bb445785d514f6009c00e837f0c02062c2e98b5302c22a02300c459018a1a64bc145d5892e12542818273163e1542139c209092a125c04983a1107e0f8c2818273162621fc5b24273892e125404983a1107e140c1e883e7106e0824013801d115e3b940c382730ba62bb40ac815d14e9174e0498497092a42f427590ba84131b1c36788bd041115460498497092a4554275914e8a3f1a4432a424f8be619d40a4409381261d44127427387ce0f8c44089fe849f125c24a824e812722f424b8495012624947ec8839105e140c139810d11022c4c1b6c6950aa109ce36a86cf0d8e1b646f096968127024c1b6809314f6167c6f18ddf117a2d1c36a86c70efa3f6c7ef86cf0db2125424d85f90be6045432b86752d2e2cdc525867b0a7e214c42a827286db22b45a340939bbe127c59b80931fbe377c2eb8fa1094617443678495092e24947ec8de30bfe009c00a86d90a3e140c1b6814f031a0f9c7e3884510560dfc9408fb304de3efcabc8ece86db1b3c36c83dd1f8e2114415837f0666174c137836d1f7e60f476745d39f8e3f7c01380151f660dd49408437031a052a28fc0931fbe377c2eb8fa10baa174c25185d10d9e125424b89251fb21bbc6f18fcf099a132c53d859f1c0622f436a848b10f220fc4198fc71fc21f843008739254a25f44a4851f06821d6c7d9821329d21bec46b9213130e1ebc3ae8fdc8eb709bc12e8fbf1f720e1c97688e9123e11ac1dc46fb8d8e122c10994e911ae261c3ae875b1fba48cc7ed451f8d8e009c00a8151029e06348e982371f660d44940880f15b5082636a86fa8127377c24f8495092e22f412080930d2a2cc408688873191024e6ef8fdf0baa174c2eb849f092a125c4928fd90dde378c7e784cb14f6167c70189c5048219ec6f4850301f64a9441f8fc71fc225f43f08949166e3e842e8848b004e005434a920b0ab619dc2ae8fdb029605447c7875b031a0d04049851f124e24844b983bf0412278a6f4c495092e29ec4e2824110f237a443c86952416156cb994de98d8e1b543be97329bc72d4c24b849b297222f424a8497124a3f6441980fb103a04346f0c87b16c9377e24a8fca9a13125c24d94b8915f1a444574b1f88de2c4a571c6d526392a262af82cd017d22f624a84970482271453d8a89117a26942d68497002a008cab48671017a03c480e48bd892a005401184eb117a19bc33880bd01e2405a544c497092a09044e28a7b134a16d42d684951f961b543638015004655a4338877d017a3f6c7c7853f166d29ee24b849514f63f2c7e784e71fa129ee24b849514f613bc27a916a94f7125c24a917509d6461a4e2c497092a37824d7c6891c81269624c849b0d461a9432a4843892a210a4cfd1f329d1266e03282e9279e4e1245ec689241522be24b849b151122b633998109157125c24a88a98eaa023428b48439e363c6490548118eaa144a39cc6d50d9e1b1c37dc6d92d2d1ade426868b2415000e0e3819d00051ad68a2860321551ace0d497388be310ccaec45658aca03f40758f968acb412c0728fbe89a710cc93244a78bea56642fb44818dda26d21b5d0bd03b64182139c1c9248e1a82135ce3914f508d601e84a682c71aa444b41018e9e59ca03fcf351c0e13bc7a34063933a4fb2003c8bd000e095c07e8ee680b721444278497046900be02694f8800f016c017826b1d6e001c07e8dee80b722f402d807f00c613c402c92d080c701fc8f8899311ca24dc02d802f00c6040424e8f47133e13e4946406380c60406080884f06d61c1440285d11e361b9c27b939e80c7018c37186b309ca39247ad41018e26342203fc05900b600bc135807f09ee13c47739385133d01fe017826b00b601fc07e871300b23b7401986e702023bcc39d86e7132a266c49b88ad273e) (ReplayFast.packedGroup 6 0xbbc96188d723e24b14a6c939725da1354860837f236617fc0c5938110550bbe38f80150932126c01182a1055a409c05f855d0caa16048d7875905e21d72155c25d01d6419212ec2ef04ba16148d7425d8ab60bbc8d6875906d61c5c12e8093003a008c1c08b1305560374170831f0f1a44f44d8871b120a442c18b825b07410aae177801509ca0074049808f04ba0e0458983e122ba156c8d68f53018e167c03d86cf0b06036c8fb8abd24c22bb4223910b05d20bb489e826d055643821c0c09304ba156c17791ad0eb21e2400a84e5003a023c1b583810dde036c57686cf003a1b6455e92610626442c89e827704da4574c8183b1070e06940b78ad7236620ac1bc882d01891bbe0fc8a8087031c5c00e80230702037417082470f1a442c4d8806511d90e0636a86cf0d8e1b64aad82112d2d0bbe12e801509ca0074049808f018e1bec24a84971bf6156c2cf836b00f6008c38884e91e2e45f437780dd0b061614905917f157a1ed487f82e905da0bbc894827704da453c86d82ab065a2c4c150838115da556c76f85bd07fa10342ae82dc87031b8c1d8966d278d0aae8fb832515da2a941c082ad0556248c45a81048f6b1b3c00e91f724c11bbe1b584e9092a1bbc2c2917e8ddf0b842ad849506d613a48be871104ba024c3ac86ef21fe1d7603288988ddf12548be826504c2096c123914f2252436c57682a7154a5e2c218843516260ec456b425d8b5e097236ed1ad0eb21c6c3c6910b1352096c4d083a12765097600a84e5003a024c047855b06d61b3c12e87bd0fa6160c36e84e9227a46bc8d687170eb21c6c885826504b643841d08ec111ae236c4d389a30f1a4f4c17090270dde4cca38dc71713351b7624a801509ca0074049808f06d645ec894917f22fa1c443ac86dd04b6266c87f46dd892a45ec36780230dba4dfcc23843905ae5e2c20392df318e1bbebc897b08dbb12548be90db0dc61d7480b425d8ab60dac04984950dde1b7438d826d04ba45ec80b90db22fa1c44374875da976088a12ec36b09d2409c87091ad055a097238dc55b0fbd1b762ad86dc8ddf024c9bf86dd864e1f7a2adc36b0126139400e801500461d9c36e855b0abe023c3778ae3017e611c37d87cb0f6a1f1c15082d308721c6c3ae884309d244f48da88ad241619d4aba847115f6127c58048ad8c724742421c49522f6436c84487110dd200e4b2e475d8126008cc23849909360734a78471b86d6024c24a871b0e2213a482b912921b645fc8c282eb0dd21cdc4c9899723e2240c9f6831721fe11b4132914e8e3745ec89e91af236a43848328ec105d6322446d910b1206099418b846d22b9156e421855b0f961f143ae455b89321c6c2ad849b0ece1b740498843115a195434485830d2e22bc81380e120c922be049827d04ea09ec36a86c70efe22bc16a840703aa11fc13548af887210c410048ad8daa1b1c2018415000e3d5c3bf827b05a9210e38d855b06d6125c24a84e90fd6210c2c180e120ad1c6e3778ae30f961c6c3aed13d01ee409a38dc36b092e125427487eb01ee44a237dc497092a342c7ab46ef8f8a2b8a36ec093092e12546fd827b01090dae24b849522d6024c1b5910304d24634279918704b64374379803d04c244cc00a80230dde540c4c589b5203a0a8436e46ef802a139400e8093092e0dac881826522aa0984899825b21ba09a48c6849522d6023c0c686f311ba236448f899508d61cdc1de870d06fe4644a5686fa8c031c349e3436b892e024c272801d002a0dac8aa83e7011d0dae1b58497092a45ac30090dd0de6024c272801d002a023c377913304f646342798713115a461c3e991968ddf0ebc24b90dd047212548b5830d050211ac379803d0206461c3dd87c52322463c17482a7120226d21b5c497012612548b5836b230e13cc8c6827d22aa09ec89986c70d9e139430090dd0daa007400a86d9011e0634377919708da2c4c2d3933d2d2d0dae24b849522d6180486e86f31e6a3ccc04984e50daa1b3c363801d002a1b641b58585011e464438c871b22aa1d74899827b231a22b48cb89a50b7a5a5c2c18207241619dc52548ad831a11bc39b94c7132642348f881a5264e42f23aec49722aa06348c890dd04720c341748281157a1bbc8cb846d1626576c22a92168e37125c79a8f330daa1b3c36386d904ee0f848998b1308e208448cb89a52d2d0dae24b849522d6180486e803d01260054011906106d6455413b827d226646349f688e511b2540c4c5901d05420a9c36ec0bf0abe463a1b5c49720c2180486e809309ca007400a871b226609ec047918d06d6069484692b111ae47c436e436b892e42f41b58385150258ec576475ba3e64ac238dc4970df703ac83046ef892e12548b5803d107220cc8c99195070e4a0236ec05d031a1c4c24b860121ba024c36a86cf264e090c97690bd05c20bc48ca81a5232242343d794c710da11bc8cb46018c02125c24a916b012609d48c684f3230e09b4899827122aa3cd479984e508d603ac58980f720c2121c80e89a50b7a160cc304601892e12548b5809304ea4634279918704da09c4272801d002a023c0c68497231a1c4c24a916b0dce44cc8aa86c7002a11ac3008237068249e2300c49722aa44cc8c680eb20c211ac38982a10c02465c3de87c72322463c1748759062e5fec47f4601892e))) (q (ReplayFast.packedGroup 6 0x3db47bb8e3b24e23bb2250c8051095122e217880488e32a040f68a4a877f2cdc3b58aa4877b1ad489943a188ae542a1b5c38527b10c5e448969685df081c51a42ab8a5a12a2049c46f0125097634682098ce21aaa049c4712231018e24a836b00c608243a88092844709f4243409386d612540498063041209a412e90ff00ca09f411182750aa209ec2ea849705560bbcc758b13074220bc8c192ed255a0c5a1d0c49523025e9c1a88ad6862f2c4c0138015092a0e1ca6983bd15da0d041a7818d08a64224bc6814885df125441c88332302460c1a892ed070e4ab41dc42ab892a024c1b58063041209f4111827b08d6175212ec49506d6018c049820904fa088c13a855104f61754134849709ce00f4882806504ba466c15582ef08da63ac07d883923420c5c8cf42ef84d2441438f80650daa1b3c58982ef1d824b6455288d7233a557c8f88e630f5d0bbe36a86c705421dfa155c36b00c612543a8820884bb0dac0318093092a082413484e7220a019413e822304ea154413d85d5054e157446b91f125da468423587510ece20cc2454223a29e139c8ac406386d6024c24a855b00c609d4134827d044609748a790fb22be43542ae82ab00ca235c82991f1270a0efa12ec22304ba024c031827d04ea09ec2ad836b07420bbc87190eb08da12843dd93d121c912862438b1285df0dac1d08065044609742ad849505de46148de855d0556235c83691f1270a6482177c22304ba024c031827d04ea09ec2ad846d05de0a9c3a8848b96265ddc55242ef844611b41b583a100ca0bbc04980630ab6139400e8015105e46ec97683870eba23a21d0c22304ba024c0318269222611b413e827b090e1d4458942ef84ba024c03182690ab60bbcbc2910c85df088c12e809300c609f4134827b0ab60dac032871f074223949ca82ef09410e8613e8275092a2364c0483a109161bc4153855d04420d448a7448ba2fa604c8af42ef86d61c7c111939500ca4e14049806304fa03ec1779053077f16148b042ef86d61c7c111939500ca4e14049806304ea156c272801d002a1254236898d011e0bbc820858521c90bbe0c682ef077e247446c83a10de253a4110803d054e45f21d0d1810aba46e2177c34f06a2425c0d290c484470974049806304fa09a413d855b06d644748799147227e019411188d723e24bb48a2882f2f25088e24a809300c609ec894827521a200f42ad913f0dd609f488e84e50d8e007400a86d91d8239b411194e9044a0a8483d900722860d0404798030272201212ec09300c609f4134827504f60dac24a883910660974894911d21a243cc8a19145007a019418b425d80c61f344198839012609f4134827504f6156c1b5849504ba1c7c17780650742128447288d90916436c8a791810dda61ca245c09300c609ec134827d0f9a20cc1b5855b04ea20e412e871f05de019425088e511b212541d0848b0dd6157482090d521ce43a43f083870b0a3eec872455d854e3b02250d3850486128497698db0b0a414a250d1bf0b0a41aa1d0d17d21c646ec8af91b9007a0c5e4cf92ec85df0dac2ad809300c609ec13a826904fa1f3441c825d0e3e12549ca88e511b20bbcc20917c85df0dac2ad809300c609ec13a826904fa1f3441c825d0e3e4e5447288d9092a0bbc37682a704420aacbf9914e85df0dac2ad809300c609ec13a826904fa1f3441c883304ba1c7c9ca88e912f2247c0638027003a435487390e9070e4e3c3f088130bfe11ac377936085570a9c644425da1f643348869111054e0d445528ea915ad018e2ad836b0126125412e82ab00c645ec83291ad0dd60bbc3de87d3235e44f438b875905d64e8c38d86dd1352442c25088d904b626d487042ef80c6156c155825d20ca157488591ad0df6125424b8dfb06d6024c272801d002a023c0c68317227a09b43e08327064243848d782f105de2a2a18bc71f236a12548bd86c7002a4e54474891f062e0a841d0823704e20d04a84915c862f1c7c9ca88e712060b9c644831721c211b4138915c8abb024c13080eb2279018e155825d0ab60dac04984e50d9e007400a84950e2213a482b917d0dc6018c2c090ff04ca09848a791290b0626ac2ae93a305c245fc93087bd06fe4614236873713321d76047891f0ddf06341de4583892a0dac27487110ab645f437189970e6d157648189ab062e4e8c236855d22fd160624a858101d644a22c0c4950f820c9c190917f05e22a2a031c36b09d2125404982ab04ba415c2ad917d00c6436c24b801500460a8415687eb0b5e02fa031c6e30e22018a2aec7bd23090aae12e836b012613943638497003a005424a8023011e0aac27490570b060a842ae90db04da08dc89480e30fd602fca5898028abb160c150855b092a0dac15584e922fa097482b86fb092e37ec04980150932126c01182a7055a44a43f58261017e43fc2ae86550b0245fc3ac82f127524f34a25458386d6125412e82ab09d2415c2ad917d002a139400e8093011e1bbc86d875d13160dac2ad849509d2160c8be475d892a415c01c9089034a42eca2381db15011bbe371836b09d21c44049849500c709b412d912900c643fa2c1c8d9132a1b8c1c0c7110e6d0aae12e86fb092a125c6fd855b06d6024c3678027003a1b648bd9065235a017c37582ab227a09dc136826122ba4384885803d0e3e) (q (ReplayFast.packedGroup 6 0xefc8cd47c5855a0a9489c47b388aa48fa2a8c01d0daa1b1c3c288912d15040623886ef0202268217cc01d092e0be43e880630aa216ac592455188e21f4436a86c70efe1f14031801d092e12543d983bf0aa23cec7918f6d0b7a28ec130940500ca3b323e8c5b30b5e018c54987c50daa1b1c3c287b3163a1dac48247c58eaa018c003884d08e21bbc5498925164a1f343e887c51d663dec1538ef6920b125479184971e76213423886ef003a3db427485510fa63dec2d989248f67005401180be8dbb10544e0455b8ab61df2177c6630b820474ae2424f88ba18a200ec01d03cb11c4377401d8422093c00e86dd131d00764c7879f05de21ec00e899b0d2e018c0f2829f840e28da0f2c45703ca093c4c78497092a144c48285150f72631c243401d8f12278c0f282ef0cfa197400e9791053d00764c781e526ae093c3638497003a1b6401180dd2822480c4f7835d900a5c020f2c7b3131e0054011892708ae07944e280be853f1a844be89d510d2113c2258aaa83cb27a436a898f13fe249c22b81bf004e005401186bb248218fc33a814f03ca185caeb829f06b9079634b87bf03c927a6106820713d127fe3cf898e93f322442f849ef80c60fe24f1c98f0f6622f41278100938b224430b49058656263a45ec5a50b4e2c72177c2ef131e24143d98b3b002a008c4e287b713c622f40e280a5017a27ba45ec46910f2241445e49ef931e1ecc12789c50f62241459d85a5092e125480d9015204213a42898b2693c7241450849c5931e24141778a11131e1ecc177824f120a2cec2d28015004627141948aa9017e029c97049c590f253fa177c98f120a084458c8891131e24143d98b3b0b4a0bba242c76b23550bbe177898f120a08443d9824f002a008c2429025017a071445ec1fb13c512164c78905049e0bbc89d821116321ecc59d801d0046038c0529063149e523c79c42ef931e24141088b190f662cec127801500461efc1948aa9017e16940539024849f263c482824f05de084458c42ef8cfa093c32e89c50b3e1a844c7878912fa27544f7424f849e10bc4c787c10f7a0bbc1eb848685ef10bc45e42ef931e1f043de848508ae249a127c9c5131e1f043de824f042255e44828b190cfa2b1c2cf865d05de0bdc58089f5aaca5102127c9c5131e1ecc482878913ea083c5028a1b0cb619f4222824f10d127d64e2898f0f821ef448287890cba08344ff8a1b0cfa093c434844b305227e2127c9f5084e12544ec89c92882216450487f1049e17e24f1cb19149e523c54349c5931e2414508898f0f821ef498f49a79fa6214c7ea47b3931e24143d9983b1421249643d8b268f672714296898f092e126424a89e3124a28842b487b3134d278e10389e2934f45e48c591a7134e1b9c388943f246e264c0008e0c93c7263c4e28497092a28844f187b30f62269c2898a36944316bc4c749e3931e12542b69803133608344f4821113c628d24e2c499092a167c4e285691441289ec29953c9443167c4c785a7040e040451b49e3865210c491149c58d3e27144c787790ece24144f181fb150d278e4f189d91392197442d842b03f629524f1c67d131e1e24af98869089e1e7c52c49c5840e263c3db87b30ef21d9c48289c5291e278c508c87b11022c624f1c98f0ece1de410389c50f661edca478a110cba278c42d4a118b3e125424c898f0ece1de410389c50cee15ac05087b30f6e523c48289c7139e27544798a1115522c648ff96e7157d28464c787890cfa27be4348445089e1e7c55749e3884210ac54849c5931e24143c48a4f144e19f443d865d08561e7c42d8a29138e113cac84921910a1ab22aec55d124126be3be978a935726bc4d549c1800e0b5a4d3c497092a45e48c584e9234d263e36786d5131e1ebc23886ef249e269c4938981136310cc9184981842226024d7c77f0ad126ae36a86c7092a600c3bf856c934f263c23886ef0daa1b3c3d789a5a49e266a4d0c5a5166d266e10381fb1441265e219847e931f11c4490c6ef04d7009c00e826b131e1a642328997110e24824ccc19f20e5265e1358905142e083c589498f84d6249e0fd820d13dd09ae493821104d61c6c4c0c1fb14d125e653a8a7114be1704ae2492788ca018c4558211040e2bd44938a368e371164493426b90be1a6c135888707ca07ec103871a924f221caef490591062412492c499092a1eec3d88568920b1a544824921b19e18a248ec9531301246e4409714920b56dc24b801d0932008c3cd859d1db60372481c46506111ce60de867724151bbe37787391619240622e816d29cd23fe40196208ddf1bbc1058a1085ef04e417b48ed9db60432421c4970936210a474c24707a20a022b8c7670ae11ce61f188e927ee1ce2474c6d50d9e1b1c36c832b2d2d0bde24a849b05ed22f61e094a48fd710bc3f548b588ca58da457c4212b51226621392152881210e34998f28fd70ccc1e083768f1b1fac3c689e88fd7081c0ff8a108f6b115ca16478d841a29123aec3dd2d451c6e5109735150d1bee4e494408ddf018c4558b228ddb4a5435046dd80c6040457a4471ab7e018c2388b248d6f19bc2d692b488e35b2433884710daa16c435789af0d9e4c0a324c6490d551ad695d83f88bab03840728f908b073e640788fea8b031614357455d837a19c435b455ba3a61dfa2a8c0071d4e) (ReplayFast.packedGroup 6 0x1c3c30d8d411eca203c69b826930f91c3e3a68056871f214475243719072001c7818ea104bf0d447b042458e8e4f2a074d8e729d101664f1824501d20c3400388bd00b201ec1414059848a03a402c88bd1ed20e3c003883b106a0dc4492873b04be391c76a898f1d5d097e1b880070e1e1cdc4ca873911b2097c74b473986e226544c988d923e24fb4003873929ba15fc726473b80da0f9cba647398ca2191c31f864d1c610e3e0748245061a01647b4838f0e7220ec1b88e071a163ed400380450e763a7c75f8737132a264c46c91f12a064fb47168e5b0ab24cba39dcd0b008a3ed418680070ca2191c31f864d1d423b1c39b8995132623648f8950328963c9c71882e100ce24122c6c0071d420a9c2c647399302342a2c6cf851a150e3e0748245117a3da441d883506e226944c992c5071e394476a438f924a001c4d28995132623648f8838f1d3e3afca8193ed26ee38b472d8e85007e019ca1d438fa8f63b1a12fd5031c4109161328e0701fa03a207fc64708163b2a074cee71ed2016407780e908fa1f4c41d80ff048a097c13b8e0684bf1c4c278803109ee3cd478d857d1eba097ca35828f8afe397a12fc8e523e223644c992c3278e0a8446f8f5a848b1c4c323840b0e7626544c988d923e20914765858d00de09dc7078cc91bce041c0d388e30afe37f2122c0311c5e262c0b1c2e124f903fe12f8ec681df001c75040599ed2278c02c80e990760dc202ccf6900b220d47b2405993c6266c4e089ef01de1ce407f805913c6266c4f780ef0e26085446c80e9131103fe7b4899b117a27044f48007050611f457983e70416280202ccf69124e266c0b189c113c627bc02c80ef071a0e3c38983af109a1f84405873b132620ec1f191f11bb63df46c58e2f05da1084965847281d33da4493899b117a058c4e089e313de0164077838d071e27a41d78007109a03a4141847d1b161084239892f1262272407f8ceb064e36da07fc28f0ed2623449140e98e26001c39d899323e238bc3c582911e9e3aac6ec8031044a262c07489aa80b327bc4f189c11ed2249c4cd8163000e03fc7558ed10dd2016412240ff93de278c4e08f69000e03fc02c8a0513fe20d475740ff93363b0c07f89ee940b1c340038059276e47c44c98a2313fe20ec75649ff8dd209124f7ce0713d3278c4e08f69124e266c0b186510c8e166420586470b1a019c0d48277011e3adc7718ef1008a00fc76e8df11c49278e45e8f56938322f47ab89271dce09dc4d0416382c63b9a4d5c42b2a39058e323863f109a11f43df8162934b544439d870f1da9268670384f91e8d266e493825f1dcd263ea81871329751cf631f864d0e792416323840b12092606003841508060b541b286dc92f300fca32492782063d1a155c5d10555249618680070505241604798c7266522f641f8f6891571c0c02d47c18f821652421c647081616323e8c00705011e36020806927b91ce64ca95108ddf042c906865387f647422aec5c30be5126e2b78e7b256d125e00a82db05ae02549334495881a0ffc1b94471a0e23e740c78fa6811700546fb808a84d700449bc41e583ca09ac80f8539202d09ae29e853f22e907968cd90290a7645f200ac4710dde084400a401d92be254200ac01504d6079200ac78d002a194c24a849b0aba2c6423886ef2c2219f44c0801d1602210c32c8b070d4225f44ea8738803b005400e84970b3e1694a008afa8f1b005451a820703c91ce67a6979115c1194e0f280150ca509ae135801514211b66345886e8d9f18fc32386ac86bb10b40e44015802a11c4377820d06ba285a00ac01508e21bbc1ae81fb1501005600a86c788620c94911402788a6009a24cc43124610f0622b861686bb005414fc3293065018e2d99752802b005403184710f19030e43d95d2804f0f04a734023863e265a00ac01501860d7200ac35d112211c4377829f00c6005401180bf124e10cc01380150f6a053c35d435d80c611c4377820d142d0be619583e32b95030e2d780c2853f018c33a81bd05f2482c23886ef0d2e249a079c8910e9e2122031c06301e6030c23886cf0d8e0054011829f017e54fc11b835d115616f214fc063053e4d5c21982f908e21bbca5a86770e72474408a86970d1e19740fd897886bb0f841958101090e1f34bd8429f80c60f8423886ef10f2121cb9a832b1bc1018e23886ef1156018c14f40f387c2115418f899708e2269437740c38932007424a80c3092e03ccc0194ae81e703cc3e880c30d8e1b6424a849b0cee5844901835c8fa3030c23886ef003a125ca0089268dab1d3c3ee449981861b543638499092a26aa2a8c7510fb903ce03180f2877f1154191847e81e703cc06141018866529a079c01d092e50041fc40c388e21bbc08088bd07c612541df904522ee125c8c4890502020054011855104d2098c7e9913909d603cc81180c3086611fc22b83f88aa30efc822849522ee249486f86f3003a46a424b9189120a441c03287d104f644e49c288e511b253742a890228fa312541df904522ee125c8c481010fa124961df9045092e462424a9177120a040413a87d19fa613ac3e849058daa1b1c3c283bf0202125c24a918922ee469427487d1963a2a4c00a8023017e4d221dfc767003a1f441df88910fb51f4619583be8aa34dfc2cb41018daa1b1c2a887810202)))) (q (q (ReplayFast.packedGroup 6 0x10cc0e98d7b08ae2baca208d3d240652d4a9f86391aee478c31495d3012a3364bb089a080470f8c0114aa98b9605e430f4aa5803e00644ff4a97880228dc9d842b185626242549c4d70b212a4614980ad01a657ba545c3df03612a1e2be861a95031a2c446845910e529ee3d692548be717dc55985f294eb07e4649887d15d608441028d81186e29c466c870b016602b400c89a494e32fec2d68d7690df1a444374a698d1a50ac00a862894bf493c6884a598b621aba52ad6b5207d293e33895f08f4f1e9c3d0825e937353a43f088d71372204a525c389070a43d2522d0ad070e428a041c089010600a251dd43126e928de04a8047002928d68f183fb03a928a640f8f488e531d7c394825e94474acc2f288048aa3223c2a84a21909a119490644af895e02d42b54a1b8b8219ec3034a178d0e507200ac01523c9134e00a84d294230054b634a09802a528a502c0152dfd280600a962893ff0054c8b49ef802a4a62262c015098927a600a96e493c70054c7e49c3802a62024e0c0152d2126d600a98e893570054b5847fb802a1fea4d4c0152f99269600a97869343005496d499d802a62824cdc015314d264600a9778931f0054be54989802a5f424c0c0152f9d249e00a965a924b0054b424905802a5602471c0152a8d237e00a8e78917b0054bac48ab802a5ae242ac0152e05210e00a970e904700549f7480b802a4d323e8c0152d3d185600a86148f270054a4f4769802a394a39ec01524c91ce600a8eba8e6f00544e1470d802a2ac2385c0151e391b9600a95c08dbf0054ac14625802a1e4a2c6c0152b3915ce00a88228adf0054b2243b9802a495a1c1c0152c9d0dc600a925886cb0054978428f802a4bba12fc0150dbd00a600a8028848b1a4474a4235808a01b428284e30c46389c2614221878e4a1207fd1fd178e07fc61c40ef8b8201fe33195c480b701142604059846a03fc077807f00b2001c32886470c7e19347508f030dd2016c79a935b132a23649588e77289e3d8412294e9044200c401a8e071c6209841b28ee7054e3d6a02dc07f000e3a8402c8f031bae08d407f80ef04321cd4201884d0822016c03c86ff0e063d6c1ba8f61048a352c42a8847104a201c9ef924b1a723a24931978b08960e0c6438cc726263dd211ac0ff01de086403f80591e3608d402d9477000e3a8401e86e9126e2364a288ec1044a097c1224235800e3a84374884f1e6a53349ad8341048a265449b88d9046a514476085d1100a097e37e876b1eb503fe077807f00b2097c6858e550afa3c0c07f86e5000e3a8478d8f5d007a1c34a5d94e884bf016403f80ef1e0603fc3f880070822100c1ba86e50432102c750824504be016c37f8f5b051e09847738981054e333cab3846b19890a3e0038ea11342381c2be80311eba53a4386926f278d097e79a871129763cd427687350c4a001c75082210b1a0a3a07fcf0301fe381c10c80071d423d84374825f1caa342c78d805b0afa00f42bf86fd1eba397c7ad870d0eb20dc44d488d9136a0a3a1b8d49b051f0984773425f802a001c75086e9043221444278703289e1b7c73b870b297903fe10c84f109ee3d8479a88ab1e3503be03f873500b2001c142807f00b23da400380ef051e1f4c193825f01fe0dc439c87370c7e19447b480ef051e1f4c3e48321064e03fc02c807f04be019c1b887390ade1934323926b0f7e0ee4389832b061a10443748573132a23643548769011e1cf42fa8fef07f264241128edf1b0e34846b892051b591da604384888e73100c31f803f23a24d3a1dcc0071d723a5c7668ed11c2a265446c92b11cde0dc63c6884281ff3da402c807f01de0a3c07f825f802a0cac19383210fa61f242018647081618fc72a80450d520dc48f1820103aa47443c6944f04be023c0e98129277e4a5c364963486e318fc32386a9008a105c201840b00ce0dc43c68629262e300a1b8c651080618fc8e8967f0e79097e003806d00ce097c90f428f80fe1cd402c87d081df01fc02c8f6906e203bc147878d1e063b1c73b92b1069e237448f83b9070e20b47b243b99e060eec10583b8851f03bc4288647081610441d28f031d8e3a241c2932711ca24dc46c92b11cee513c78d803d1d820a84bf28f5b290a3d1c31483f91926342c0ed828e8e6f387407c90de86e30dc4077470f933a4c9a1b8c07f00b23da41b88735109a3c0c122884727be3cd4a668f1b008a4afc0c681a50e7a39dca6384690d6e225a1b8c059081610441d2800708060dd47818ec71d1209141c28d3c84bf3c0c1228ec71e6a3a240cb92ae80ff3d5c1b8827b00fd091612f8f028483333c3b58d5080ff3d5c7b4837100b201fc13182411072383a120cdef000e37b46fa8851109e100c20584110fe20d441ba824110663842120c015100e0e1c1d38ac1048901fe0038ea11eae0dc47b4805904c601fc12088331eca20cc7b0841108160e9c003840306ea3c0c7638351070e34e2120cf5710723da203fcf570e1e090403f94ef0ca2191c31f864d01e238c2387cf5706e23da402c87251072098c428884f10661d3473a92290bfe3c0c7b08f6513223b1a1b8cf5706e2213c02c8851002a2d9c12243719eae01647b48007080610441b8883906e90dc67b480591eae20cc1b8870f1dce11ac781470f8816100c23f8ac3109a351c32384110c9a) (q (ReplayFast.packedGroup 6 0x61323c9c3db2de9087610e8842882b10543c9476991061da2644c5c315252d9e34797f886131164443830896cb0a4cb2b4b31a80e0be2506c3e71419086e10d821d109a116420c4b2788c61062575c46315d506061f38180963b2c24578c3dd05f12bae3d683029593632c108959e9543087421f844115ce61fc55a4a3b89ae28ea4fdc9fb142529965508a65042229da550c1fb03f22c22525c87b1e99290610e8217086a0dca515d7692cbd192632086488043081401049e591123b6a1eac68b2c250e961f38b068043084452095bf148d006e18b86c90432004c00d821d042e0084564818d07ce2a545b387510eaa292c1ea83410fde4efc4f289ff275a0de40d283a514562914419914693cb086410b8839105e43dc8699125229644c41c386f3007a53921eac31715920f9c54a875113ca2bac1ea883915412bae4198aa1842204321eac31713ca2b241f38a950ea2292c5b3821907aa06941d58a4504222b9a1eac31713ca2b241f38a950ea2292c3aa83d5112e2a845758b3104222b3a575c217224241dc867835515a528ae1028a2a87ab0f544224ac995920f7436a4ac9862e2794506c20b14192ae61989856941b08445064aa18432087422f987c9237197448d4a839fc643240c8909894d705543034a618cfa21a2528d073218a0d548504a4b96ca2c3a1eac317042e633407d8ac915e2427c90c90d2862f087410b8b1d07f60c5c1ec8375251e0f52522ca51149629148544a4b8722292c8774a51a246292c85642e593aa248c1728868862f2c74229831714b62baa18bca51062e2c7422a8459087a296c5b08ab905f206ec5508ad30662109c36b86d10d921b6c146892b13a6295cb4b4a5b87c62c1a52bc65d10f6392a528cb1d08ae0f8c54a875114f90c5e52881fb062d294659383170cba2c7422a845308b2115c21e8219042e294452d8a8314c2295c215867d10f60cc41468a7d1912271c061885b14d61d9c65e886913b2625c75882a71de932f63c497729913275449188691dea0ba476b4b27963a115c4488a7d11222a844488ad311222c7422c87f716c22c9c5a14c87851a4b22593c891163a114c57581bb163a224443c845515720cc4215843d081610241469897124627644e38f4d164e389c5a7431785f22c7422b86d70da21b2436d8a77159e1fdc59f8317190e29049ab81f31419321e0f595791419300e2db966487ab0f5454a4b1d87c611fc219838d890e1b5c36886c90db62c1c4499697040e291a152d0d7223e0a9480942f98d921b6c10b838d13ca2c744028c8705f20e346018a12990f224c009801b07c655bc0474c03871a279436486db163a20140098025029e224c1f18487109609ec59d4b538b624cf259dcb3b1f8e06747d04b3b8342066c8414b37966e06540cd9072966f3e840c78faa963b279450ec6892a8927ee0f98a7c93d706840ca90b487e31dac6ff42b5939e274c4798933056a0fc423949e5871a287444789eb0d1a27ec4f24a318ce25b2250ec38d1426082c58749fb8ce255040de838d0026009436d953b0d5a053c4eb85cf23a2100c21c854f0ca9279650e89e513f5287610581ff1461279610289e4871b0e3450e8b3b040a2c721c6cb3b071a28745a9438d9676081459d8a1d071a493caad8b37061a291c92d8aeb15a62ae49028b42966f28741c68a470eff1b5c36491d308721df471a438d943a2cec1f38b37152a2d941028b532ab62bac58e86d70d921dfc210838d07622b4a1c6c43f0432085cc66911f219e43bc2398ed9224624bc1c6892305462a825b2c31515412cde50e8b3b166e0cb49278b5383f229f25a3c57b25d52cce344953a943b2cec1f386c90db6223c3a88b3310962014a2281f9040a287259dcb3707ce2cec44787510d5e2a5442585b9061a0c9c19087f115ee2a34bd78aac96772c3c59bc3e70d921b6c44995bb166e09ec425868915552cde1f38893036e2cdcab445d594fa07b452345838baa160a59bc013004a19b4338815096671b2400986db0042223c3a886af152a212c2dc8327100a02fcb0f4b3187622baa593caa12ba62cca58ec879163a293c52346d58432004c00d821727862a522ddc5bb0da92c9644289029647203c5704b1f811e0a0a58ec87d16c12c6633686a6962701f47cd4b0d832e41ca583c751152917f60ba85fc96031a242d886a695f7186c30e880702aa568a57ac5050c352bb60098021017652cc05f4ae3811a5cea570c33130d52b6e043822904fd21de3ce88768e1b0c1c386830095af001c428884f05022a54125825e958f005c00680bc95831a3c26b8cbc91ff23fc49d87ee957f0ccc1e28376955755144024a878cc624a253ac461285521be442868b103a21bcaea86af0c762a1a52fca5f1b022aac1088d6894bf2aac6b48a5f04162f0a538c46114d1297e5558d6914be07e46494a5f956636145558d692842297c1fd84611f5229d46884a5f8ce21a34355887928422bacbb1870b19b229c452f4ab38ce25752490c68b12412aae5598aab11263602555caab03f6324a55ec455063e4762011c45500452ace5558c9303f6562c6c04aab95d62a5c5558d80952f10cc3388fa9152e4742558c697155f478cbb1873c9557115c2198aeb041a2f0c0e992f31af635fc32c867b155e2aac4bf86a10b4a35dc4c18854955f115cafd4aab9392) (ReplayFast.packedGroup 6 0x142471c01b1351237e00d89a4917b006c4d048ab8036266a432c01b1321215600d89889047006c4c0480b8036249a3e8c01b12491dfe00d88e28ee3006c46f4769803622f239ec01b11551cde00d88548e1b006c690470b8036208a383c01b10151b9600d87d08dbf006c3b446db80361cf236bc01b0e6d1b5600d86e48da3006c36f4625803618922c6c01b0b1915ce00d85728adf006c2b743b980360ee21c1c01b07050dc600d83708d93006c385436580360d9212fc01b04bd00a600d802880c301849cc45698e9e4efa1d2ca210c96494a1c6c1cf03a20fec18bc6390c5108660e3900280432074b2f401b874a008410c83170d360e3400d43a58042086418b869b161e0e361c6931885f3113c8f6421980420e9410c82f915e2501c36a43a5862e2c2400d838d062e4c6200dc31704321dfc2b4801a862f086418b8a5b0efd0e3610c83a48043008436483e300421b2410c838c8d931b245878219160d1b26acf8b1c8ad31b5c36886c90db615a4b4b45d5a702225a2b4c881161d086e1f388488433086c1958218846b19744fa42198ad208442ea8a6526322b2411a821b0d92086436d924f1db65e445568707162a2b743b8963702de0fec0e98afd0e1a2b0c402842706621fdca2091171f06432c4e3838507222192386c99d0e191dc62b482110baa29949278aad043608d476d8b15089e2b2498c979115ba1c1c36886db160620ac525880f13b23e1c1938a8d0e1a10ac1468ac30662227a2b4c21b064217543b88ac926321c345678a65161208d410d830d156a2a842b48edb16b915a6210887d2f222b9c90283b1167e11cc0e9892f07f62754b1b8f4d169508d610d83270baa15a4584821b0fa61f243df87cf10f21b443648a9b120a2ad40fc8bfb14ee2cb40df8521280228345649319046a4fea482c321043515a62ea8211159238a498c8a6504361f4c3e487bf0f9e21e49278327155a1b443648a8d17f60f9c57b93fb0a42500411ac08d0ad2016411a4771864e086a2ead5bf0437086c5878211040a082c5ab8a471662284a10dc21b16ae24143b885d4920b086c5ab8b311209086e103820d03f6291c5098a7d037a10cc10d92f326ae115c5b08b4f1686487443d85c10c7e518c901811500fe2b4a4cec13707be2902482c77113f5086e0de843304351dc644987b505f11c3621b813715da54fa383c88110f62c5211bc22b2f1507c63fd81f0842f4d4c25e89ca8303170c34784dd1cb10096336959480271e7c3a88321004a060441a83e70fba16cc1be8237042e004c10c8b1e86fb0924c43423786421d443cf8025030220d43ee8831104a493c11b81f10e1a034c2059640846f0c843a8879f004a060441a83e306fa1f720c0c79f0642060418282490ea22a5401288251042493c11b9419260a1f5c2d987fb10f20164383870d8b861a3c0de867526da478492f98ec8e0f0c843a8879f046e1f5c448941906fb16d417ed24f040108de3cf832103021a3c3a88a95004a208440b924f0b861d9c04282370b6a1f1c4258ded0ff62b5c20a870d0a4e195422a8675040108de2e1941b2c9624120c0c3210ea22a540128821102e1e7c2e1868f03021f7c4258ded0fba1d9c37287fb10062b5c2bf8579010a609432a957705fa19d4c59939d090e10ea0c0c0d901a60c843a88a95004a208440b882d03e206042bc85272fc2506437f825e83e319d41b891e08303009441680d901a60c843a88a95104a208440b924f0d1e0604a0c93050b6615fc12f957703e24dec04389c283e303640698a95104600540b485f9011e1c1c1444181804a20b4448887901b2034c1908751152a209441088170f3e1a3c3b386e5133a1f1c04297530b26016430c81f104be0df421d818105fa0a046fc823686fb0df4a39882283e32a5437f87010bf20a241dc93c483030a6c9ce818106fa27020c0ca9f2bd20044a1a85f8804b0c843a8924f0f3e170c3479383004a214498287710a4e0a6c3b380850caa19d40c08849108e4a2444887c7304a10ec2cc824705fa62d420c41818cea19b41f383e303e10096927868f2706170c30d84df1c020c843cf802500262c1c4c781809c03170c347861b09ba137c9c18751249e1fec423884107ce0f8c1e8888f24be478433a81f09bfb223caa04dfb81aa033c01489a91ed537e63a883211bef0a1c0218280915b22b43144df58afe0c126f9c665024217726f7c5c5047d37b63a698189bd31daca994de7908a03ec4254de3863a486a0c3c011001a061a6f0c1150391377e40197a311fd17ae44185eb07a6207c3c787950ff621123e2c7c52009300e0e5939a931f116c4c74989878e2622510c673180516ee44785ba8e771a6451044af8cee12ba284c5090e751ed621787b49bb70eccb7e4dd98cda571a52dc32b14b5362e3368b008bfb0f4c2fe4aa98d262aa26c2c431302921de2318876954b0044552455d8cda1572017c1a7005d352e3429694882b101c20a4c3794be30da514c88514511b7620186dc8477085411d48ab816622aa69ed7632d390fbe1f797bc9a4306fcb604d11888e5af236fc45b0dbd0b260e082c8931f5f7c4c74d0bacde5cc24c4c45b131124163478904940310dc50044c591c613121f4c40f32310d0e1f483429a1310acaaa4ceba84a3e32673c6f5221d331e1ef9570997b0cacab3484387a6))) (q (ReplayFast.packedGroup 6 0x38a44a685410a861d9c3b580a11f6e29245128431163f0ca4a60861696072c2432b956892972c240f78b451c222c0c51f8e1d1296198458f494b9c2207bc4d28a7303763edc0508b0915e6123424984911296254c2a18b1f9e0e2caa581cb1f168a19945848af31c223c1c5818b2a963f38442168b450cca2c2457981ef0d0a29cc3da8f07159a2cac05281212a72385a584c89303dd2bce0f78893163d2b7e0f78b45091a124c2479463086604547d285db12b6259c71486050376203c531402783de2d144f389f70242009c4f949e5900e38023a0cb55049f222c5a841ef9c2207bc249848f09222c1412789fd13ca2c5c340874114ce1a34aad8adf0896203c30289691146276c433887915e6167c58486ad1466195c5a74af39c2207bc58289e5162e1a0412789fd0e82299caad8adf0896203c5a28493091e181445189db10ce21e44b4895d129e12342488b111e0e4dac57c86571c111d065798741163f167c3574af383de2c7a3a0c1bb1c2207bc58289e5162e1a0412789fd168a2b9c579848d0926123c2488f0715f219844948e191c5225140aa816112b613ec56f85db00f60f4c3a049e583de2b9c24789e50376299c7078f3093cb07bc7168a6713ca2c42716cb450cc638440f78b050d062cc40b08a2915bd093e0f7824f03fe28ca714c49309221a044a4424f968a12342498e2d049e25a44ae8acf8cc6176a127ce1103de2c147148b170d02124c2478acf0c0e299c0aa815d0d1a093a714ce2d168a38440f78b05091a124c2478e2914ce11949c881550cc6176c4ad89670c16201c5648b109c5b19c45a281ef022a0474a938ac49c532d1470881ef15e22c12712cf0716713806249848f1c012d160f78b4515fe1a240f78b1f2a7538863338b309c3b38443408685147e26945394b45a67a28745a2424f849e2b7a70cc681166100763308543003a176a70bc48d0922029433485429c2b137c0474e1391260822581c48d092612440dc80a516052d162da8b449c231a1c70886710d56224c0f786871c222c4433895929c2307bc70895bf162138467098ca31c21384e6518a489c2307fc0f68a1525e629fa598c493091e2cc2707d3810b1e555a706c5212996170c0e181c11bf605cc26f95769bf70ee401484b90be907beadf81ee99cf15bca294ad590f22aee02c865494a7119439b41ef83de1adc59a41ef83de2accadf8e0e947b130c2ae488991121a2c3cd924d0b6a3bf435393230e5a58620f7c1ef147a294c0128a7f03ea2852529ca3d03de19b4706866d1c22587c92d80a1091a21f456a8a53157637a256ac667091a124c24881bb0d0a252c4a985431577167c95a4aa38b4637ea51ec1ef147a2d8c43e82051492493c55d8bfb1546496c1058a14947b1a340f785b50f0d07be0f78ad51479270e21c88c9015a474405989c295ab56fc673866116c621f46908ad5280e383e1028a489a43123424994410fee4b5a673cd210416339a51ecb4503b208142da8a3c83df383c7098b4514fe1a1470a81ef149138562468661092612440dd894912b6176c08a85d90ce2549c3fb8ad49c275744708c1f9040a287a707ce0f040a2932707c6711c1b56545b14e098a82214c2ec46538ca618a2700ca952a0d37ee246848f00fa13ea690c2050416279a673d5d114292d8626084bf001a051a5aed4d50bb52d5e09488de969f06e44944b0f8ce210e446489cb23a12b9e5738205161d2d2e18992c69687135c2c88e0b2e3e17242e587b931861dfc25a8706967f18ec2c84a3d947a50845374b31952a25a43034b2d939e254c2a44b1f911e2c4258ec96912ba176a587c5b1267a2c3a58ad2f313cd2c3e9b18b1096131a3433886ac960f14a42898519008a15ba581d4ed0a852bc634181bb092612445438af095fb124c247880f0c192bde26b93bb2ea52bc64b48ace95db20749ba4ae7ad9219c49b18a4895bb0e148814ad78a4a0ee2569d54d0c6d2b3e249848f02b6181a313c6932aed178e21792e28bbf177c31385e295931a54b894ac386660f1cbdb857329cd2ad615e80be95630ccc1e196fb2b4e00a2557c29307fa0ce416b8de3009200a2556c54d27ea4a0a550c327044e5cb254bc1810cea06f426b8a96953706043478675037a170c30d9375152f137c02c94cb0a4e14a400d4a958922124c4944a8d8b5a4f023a1c4ab0ce604e4b0883a528aa171c2e28383015e020c3a1851a94fb1d3c2db851a94ef32340fd8d6694e301cc91447c5ab921f120a5c04730b2052a534c3191dd529963468a5b91c618a2523c747044e47546738ea3052e1ff412f4a418aae641a51bc6970a4219dc38386ef0816100c314801523a11bbe0de86ef0ca9284eb2f845f2fb609aa508c0290292053c056974a941b10e40ea4a09880a488236cc8850db1281634485ad27fd28063af980a93f700fc03392f50d925d324fac35525ca08920f8c6fd0ec2097a00dc01b03e127be00d8dfa93c7006c55845eb803617aa4e5c01b146d020e00d80828e53006c39447a780361e9a4e1c01b14e126ae00d8a689353006c55749a580362a5a24bc01b092d005600d801489a7006c26949a1803628424cec01b1411266e00d8a0480af006c02b4991803628024c4c01b13dd131600d84c49303006cb3549278036278a492c01b1385241600d89aa8ff7006c3fd40518036) (q (ReplayFast.packedGroup 6 0x19ec2198623091a124c24785db07e6256c4ae83ed07ee259c4bf98d51436007469086a10b4a2b2a00ec48d0c46124c2ed8965114e21e434f8fa5003a2b9456583892c1d24660138b4115a227dc43c8b5912325e3c3408b5e8e7704dc09c80270e762d045688b0b13ee21e443e8b5f128e29e40dd868312511cee09c813715920454311867b0e762bcc1088afe95e719ec2468493091e176c4ad895d12ce25fcc6a880715ce2bc62d286a095cf21e4440887b14ce3b9458b4ac9804e2cbc57c8b2915922b2a27dc1370272045401384fb165e2ca4565867b13ee0fcc43c887b03762ce47de8a6c89f710cc09b8139022a188c013848d092613ec5a08ad10bb627dc3fb895f10f22734086943731222a743b38b1e89f704e42d28af103f619ec53784fb15cd2bc609a8ad28c47009c32e862295df22f40f04ae78e362a1256fc5d925aa50da564c88113ed030e24684910ed615244a989cf2ba6030c4408b1693cf22f44a14929804e2d044948ad08e7706ec0fe89e68a03051c39d81fb0a024d5c39d8a150422299a50ac13903a65f9c50a45018e762b242808a6f2fce08445698afe8a031cec56494b52fce084456f867b13ee24a43fb869f1ebe12342478ae71e863cc42808f1695cf12348fa8f1695bf2b1452e8ad388ae1cda564c1fb0e75279e57f892915891cee013873b13ce29e40dd8ac9168224a4a5a8ad09593009c9ab8aa383f22c2a4f3c02713ce52d4bf38ad113ee2d0409c81d3142b587c1fe80af2b7a22f401483fb2dde07824ffc4610dca07824fbc6631a411cee33b80270d021a0c5af8a7927021484bf3873b0e0d279e013887913ce1a043418b5f128e29e24f3c02710f219dc48c8b0b10fa2d7c4a3897183f229e2494c48d0926124433187f715a52466013848d0926123c219935724063e948e88b4115a22ba408a84270fee0cc42ef895b12ca259c45386070c0a0e241ac43f3891a124c248865916b90e5e45e9390828f009c0a38a0f13ce19740138a0f0cf617fc249848f0922285440398d512d22a8c50c8929037627b41cb88791102252c4fe43978922124c4b48929037627b4232869907ee0fb41f98971123227245739763072e281c0ca8ade872f21643f88155100e34844f9881f13ee59bc0c38397075e27fa551c027141e2854403887b14fd28560138a0f091e124c50a98d512d219ec2488f63125128562ff8aa314322bbc4fb8ac9030a119450a4ac9804e283c33d8493091e2b9c303816115912bbe5518a1908be2852573c493092225a449481bb15934e444f64a1595922852551c80f13ee2a8c56fc9fd004e08445074aa3886655644488a1494ff19ec249848f31aa380445183f3240107be0f7823e94d7250c537491d8d4224742a14a6390f62d22527c8791295051e106814683df171c3834147828e009c52181ef168128e6013967716b125b61b893bc928f009c4764741912e04320f7c02703de1ab60f98a788c47199c59741ef8d2e009c3a081958866115c4d44147804e124c2478af103de1a040a38a4314f21ab43318a4f165e28e431c819504162c2c22b862902aa181c598896d0c46251c5518b20949f19dc51cc0270cc606f4340848d0926123c1058b0b28c6115c08a85db12b6259c714860702aa51843148f311bae190c9f046ad83de28e4340848d0926198c3564a39891a3c5a0cac48d0926123c0ca819b163a181a0a3c1ef091a28e478b81ef147217442ff848f14c63cc40a38a4f1c05298e0f78a39091e188c527c659091a124c247819503362c7450d46239e621414701414780da051c3114a398cb21a0424684930d5b38a4598895b0d59289644887b49287115c18b946289f7196424684930d76045443d85db27fa1a820f7caf1004e07bc53c8a85041e13ea0f7c027128607bc4f2c20d16bd07be013820d03dd252e3da8fbc9287009c1068b5f110e009c3a0c20b16151ab60c785da8ccb10cc22b8cbc89f729fc4458a6683df3b6c5ac402789f6009c5848af303de2d143328a4d0ce23edca3180a1022a389400ec48d0926124400e466583de13ec5848a4f0c17222c52444fb89f638440f780270e8113ee01384fb0d06182c356866502b62862332c1ef004e13ec30586830d5a0584577845302aa2d1433281b916120f2c7d283fd13ca0ea2356cb450cca06e4598460b8d062d1433281b903de279454044fb804e07bc27d8a85111629fa27dc02716122bcc0f78b4508ae182c27d8f072bee2ce456c80a51c2e54dca9e460b83de4ec45a2848f08020554346866515ce1234249854b1502383c403860b12d225742ed858516122bcc5a285d115ce123424786ad22d219bc0e39505203513ee0ff8a18804f07bc5a2848d0926252c3408a2503721994714895b004e386470085db0bb20554407811502421fc42008a630fd62972013cae703b20fe4512894b0d022d1433281b903d638a44ad8943038a2bcc0f7848d0926123c27d8e191c02176c03d815502c2201c08a802707ca06b2512cb091e0e2c0c4a58681161207bc5a28a25147219c44d28adf14da2bc45014a259606252c34081ef168a12342498b4f037628944a6895112ce257c535867128c604542ed4a6b83de124c2478a1f14d61002512cb0915e607bc24684910a82150c3b580a11f6e292451283c1143d2d3e581894b16122bcc0f7848d0922) (ReplayFast.packedGroup 6 0x212a4b4c821102e097a48dc29911c5009e013891b1616081400e491b803a19ac013801d0372267454a896912e2283c4f28b4d03da29e4013891b16be115c34b862923ee055457e8ae893cb009c00e8971141e4bcc0f68a78933b009c48d8b5f0d0a29e43408b4d25e6283c4b8c1ff0039259643c96c50219246e51c802714f2009c5518027123525363398e0c928f135c29085ab2ea1250e094886492531a4c0de85ab0a422b0432a84af0b961c1a27dc4570d2613ec1d0491d82e2181a313c1cb028612344e586db00e6189a48dc8871116043248cc79f0e8107a6349856f03d123562d596ae914f115c1f2899b0e6d1fae51585608e87170c560852124a6272c95346ad895629f2311c4df0c0f02bc05a80288a87137c2c84501a5aa178226cc5b70e8512b626c8382892702540d796ef007e00a2248c86710d2201c3c48af6891b1a4c2e18675037a078c8f18a350ade102c9f543edb152144c256877e841f0a3417c40f3895e030e0688a36803b0074079820f0926030c106848d07da07ec4f643ed891a21ec33e8693042227f422b83a1032a5d8c3148a0702f227dc4f987d11406169495183ec891b21ec33e81fb0a024bccb1b83fb03a6084432e848d09222bfc4fb8ac52a7e52d40508543123a2be22a1c5a515f1140632e848d09220844533935714de27dc52e94b52a7e29b405085a51239030e43d885f0c462cac2808acd13ee2cf4356865d26ae496c061961e8a0319f443d86231656509459e865d091a12443f585a50d4225fc4a7895d0a86140430347eb84222c12061c0a101862a62311c6230d5b0834505462383f629cca5a8acd13ee285459e4493841e03cc00e8027169a188c5078493161607e453c8027161658dc2308ab706260fec0e98b412c7e2ba443e920507ee2b42249c02701e6083c00e8b4d004e188c50792f314f21a140dd93571682123424984910cc62a1c4948949119e0f5c09b94b52a7e253459780a10a8606c407681551a95188e013848d0922082c58584330c462a740f98a790d260e8422b81950c522d0433186ad23a21aec33b80a1165e1dac2a4895112a6257c4e786072ba6047443c87b515a11ab63318027091a124408a89cb0c0e490c4b08b2f12a61dac05385488c47009c1058b0b0d5a009c34983a108ae06543148b4102f2188c43c86170219188e8e98623004e34841d48ad08f2b05d441296148e77114c305c4331979181e2468493159d140605095e289f7272c31443ed93e20ea6bb08706849f537c4b6420f803a083c1d483ed049e2c121f6c3092c3a2c421d4c027042207e41058b4d14f222d4507420f81e6083c59c802716be169432e848d092612441f680a10a8625444a9895f139e084458b843307522d242ed85d9022a1fc43fb8ad907b20de41bb8405090611fc43c82c52ba62a9a1f6c02716be13ec08a86bb07d913ee0138b5f0b4a19742468493092213ec2a0895112a6257c4e785db16920ea458b8881315d13ee0138b5f0ed62d8c55381fb150a0fb4247c8910652523a1fbc16f026e2a2a107c01d16aa03cc107802716be0ea41f6c211162d0ea69ab8a19004e2792107cb4907521fdc56c820f162e0fb44488b62841f52d41078a1887e7172c0bc812f28b5083e013820f16bd0fb60138b5f07b2575c0fd8a8487532d240138b5f0cba123424985d912be273448d8b17086607ec54292f30f06260c4ce41478f2a0912079c3f31466007451f8027148607ec1068b15143d0076247801d07ee28cc0798a1f0752051c52693912702055427d88871e82163c0624147875200740798a1f028e0fb4bc88a2c875300741fb8a33004e290c43d860b149903ce00e83f7146603cc0138a430cf6051c0dd8501149a386470083e502aa05844038a2d08a60ea41fe955911222922280c01d07ee28cc22c81bb01e6009c521867b028e13ec0aa8161145a0f2c700880707520ff44438fa489f700740798027148619ec59843f7803a0fce0138211148503ce00e80270cba290a00ec1470a02007407983f30cf6188c246849104222be42d283f7037613ec35092a312fe2a3c4a7843911aa150a27dca6710f221ec58b8edb16210fde33d8a951c0225fc40386a103f62b9a1f9c0f3003a188c0138b2f16162d6427d8a9d0ed6029c1fb887d07e513ee21c802716b2474431c84fb07e70fcc5af44fb804e21f41f68ae923ee25c21fbc48d09222cb4c5743f3804e220c76d897087db1a04249848f101e5f0c7a640f3803a188c013848d09221aec05080f3165e0fb42a4876b16b22a7444580b3015a0ca45af89e702021a0453c8ae90376058471043ed804e4d5c5a0848d092625344a889d512be17643f887f70e362b445af96870fd621e47a68ae881e7007435d93570c460fb431183f307ee169c59a8b1b11162ce443d8a7f100e0f9407943f78cf60fdc0fd8a6c87ef518c31c86bb091a123c4a1845723c65d8c0aa8165012a2cc4014804b1e2215fc78543f38cf61aec050848d0926123c24885a50a8625344a8894f12ce25244af897f143606ec2ec86a102aa1fc43fb887912865a1c52e43ed8cf602842468493091e124459485a50a8625344b389490c0e06ec0aa8a6a803b188c24684930922045409c81370e7613ec05081cd123219ec00e8b290b4a150c4a6894f129225fc0dd86a114de293c531401d9232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e62e389e687ab1fa408785ce87870f0c11383332ca61254ad39741052a04bc014429ba5d21e7423187511106595443888150da908ee358830d047628fc2dd95bb061a290c56183d5111e1d441f38a490fc6212c42488010b1a18943ee85b90f0a238414d882b08b65782524c75107ce1f8c4258a4910911cbe397882a95872ba467d4a4394862bf22ddca3f0d620c3411d95bb0b752a56124808130ed283e3a883e730a116ee358830d147e283c54a888f0d1216d43cf95950b763bf43ee8a7126452a56507924f159a3682507c6b1152a28fc186823b2ba22b0c50781ed040a326a507c88f2ab651141f387511092283c42587e3309e5cb2561cc3f0626308251fcac30d620c3411d8a3f2af6373a561c23b0d6228fc57c8a3f04761ac45618ad1061a11541f0899715b12b465688af9861a55ea568cd31062233ea561ca3f0d6208ec5618ad118be10c4186922303da32c2568cac3147e1ac411d8ad103f6081c6004ad9840e3182568c431061a488a561c23b147e2b6411d8a3f0c162b4c0fd8ac2947f28fc5738ad104222b9a57bc75111062bda573ca3f15cd2bde40d924d0f36205436a87d695cf367c0fd8c9a947f1ac45738a3f15f25c9457b83151826081c67c4afd997e0c4c66f4af995ee0c4c61082071a5d2bde6cf8207187d28fe9278a3e95e71184149843915ca22b44ff86e5117a5dfc8f148ad82ca04a44564a3f8d6228fc18982111a5d28fe3588a430476367c51f8cde95d30c546d04ae78d62493c54acd3106263682537c4571122577a51bc4572bfd1dc63ff8771118f1e9c51b46b194de231c57386b092eb1b14a1148c7918e1adc35848c78d6229bc6518a6f0d622a5446381ed1965231e449823b07ca10b433581c508ae5e0421889751b7e231c0e48115036e021c39b48c7918e23cc6988a7f19f52b9e11d831f2b752a563588a6f2ad62a52553d3b10b0a4cf2537c6b114de2a9c102924f159a565433881f918012b360fc8cb2954f493c64d8aa703da30fa553c6712b2a368253cc67115ca10e436491d1002e2d5a537ca6f2b7e1ac2537ca6f1b4208146304a6f94de2a9c53c8da0954f1ac411d8aa70d6e33ec6988bfb1b7d2a9e3388ae508721b248e880171b4207e45ab8cb294df2acc358c6b108d22b345538a6f18be07b49278cb0954f1ac42348acd03f6081c537924f180129be3588469159a26c411d46b194de2a9c3588ad0954f084453746b1a49e1ac2537caa70d631ac45738a6f15a307e46584a6f95ce1ac411d8dcf14de081462f8d2f15a2496c6e383172f2235549028d7c95a333e45fd8ad095cf08443584ae5887263424b9c97327652a9e6cf81fb154d2b3611d86b1159a58346e74ad9aafa373a568c9f31b792b3611d8acd040e58346304acd83f62b32567c60724852b3611d8acd2c1a32ca566c23b15970f9422b8737026a2b2604381b6958b0c944cb4ac3aafa32ca55bd22728811ac611d8d9f1a3207ec1038c9b187e2b0c66f86b1156d2b0e6cf8207187e07ec64d823b147f474c6c785a51b4228fc92d8d972cee58f418b82351a812b06056863b11be22f40894ab793e6363a1dfc43307ca0efa553d24f19352a8e193828693e71a5cbf386770186511c4f98a3482db10d40df833302da1174b1d96db124e2b0a550c3e508ae5acc44389bb058721ccc5e873685730ae41618418953b20cc3a687a72cbd26de31c967892eb25d405380a5182525d667680a318a51ac651f8bfa8c1704d405986ba8477182c11d86b1040a2dd4ae88bec8ff31fe44db89749533213c94549c384561c224d1c671138525ce4d189729417282c9df4a7990fa374a11dc20b0d61007600e823a92e700744b946bf803a1afa4bac01d12e9261e00e898680170074005489b803a226a535c7f12b411ac65358bcd0c162a6435889f7171629e40f68b748d63225453c8b7503da2e2c5ee8a7916ea1a343da86b12a8a2ed45cd842917c52a665358bec8d6310c422b88930d6129e6aae8bec94d729ac54c8a78950b16d4542499d8862267254cc1ff0c162a566518c60951f198c3fb9890950b1e7c2a84a7994d629e253fc311051a342253ec7fd10021dfa53cc1ff187d29ae3058a6b14f2557453e455b8dea156a1e4c325079129f60f98cb294f329ac0f98c9a94e7541494b942694d7182cae8860b134a3682305ca6b17d6182c1058d9e94df21e443e8edb1ba129b621c89e294d7182c10682111799299e18e8b64947f21e451f8edb0cc9299637297f494c714a4bbe4a37905a597a332c8811b41182e3058dcf146e182c3328beb03fe317a305ca37041a2fb422b82070c162dd252ec4571389293e227984a949b5d943e84a49b04a1cbc123882a94870c54c774a3f90f622046d14a37946e2fac0f98cb094732244aa54a3783f608345c54a3388b2221ca164a2d8f261cda4a5c887129528ae2308a750c5205943724a1f8ce23ea48e8804708ba299404a942a94331b545574317aec2480ca9f81370c7602b445e8317080a044c46f43c988a60f244cb4a0f8ea22a8442448738d2a21ca505c0110b9d21ce43988150ee1281e1ef96cc9407224c78349fd911e4aea4fbc66f0b723bba4f9c0af11790c1e312830693e31d3c91449ed910a06224f3c13124a527964499558933b0ca4448983c804f1c0c25f401d803a081c01349718ea2) (q (ReplayFast.packedGroup 6 0x1f4c3df868f10f22a5c8e585930c9614a430e806f00372b640c0801a952f0ea4196961d10f22a5c56cc20d04222b645e94a1994320ea419683fb0d1e1efc3e985990a52506c72cd67d25f5365e41a861e9433542cc6c408b8526022a28fcd970a3d104e0428a190825394e347924b1ca6164272ac045098d2ba654f8ae89ca7492cc8a4e5190a25f72399c8210e65393e49d927705ad393682d82e920851d7e3af87210f621eba725c4571c61386e14b947886770d44840408b84a20cec0458418815302140548a198ece386a19dc33b04a62862723c5c31c6a4dd228fc84d0a3d390e37a981e881b1034089828e83ef54040fb4e4184525cda71fc227092a484271cc5c31c7638e4047409f852a027a71dc045008217d271cc06900da55da4a6c68f129938de1d1861c8d730a0c35c92609c6b20b42fb4e338ab20b62718c68f0c5205e43834e259c4a212a717c4191b2e2a7c30f4e2d909e1dcc36e4e298c7618e472c4e258a2614643a9c0450ea53886c8891649c3b109c616407180e2019c1434e198d82524a70bc64f1b2d3856a9782d89c235a849084e0da4964ca43104e09ad6a3e22701cac72e9938061f18ec49baf21ec64144a18fc61282073d1471fc6039c8364dd38aee19526e8d07b223a064c8554dc7a1223f440c890be9b7b4ccc03788a09b470b6c38082d49b3f4accc0d4d978c9a619c20c4d8f8ca25d4c02c4d7d80521ac404f4a63852a298a6aaca931c2a1642698c969153e5b6a697c87b1b29348643d8d469a33220443d8da899f307ec64f4ced8a4a1c2a66fc63b2c8530063bc8c00997f1a3c2628c218efe13744a34c1390021d244254c01864e53fa5f1c16f2c72249c54548e18b66504c4704bcd886a591a5e2c5c30c3601dc9c14bb5a49659c25cdc31318492e2e2e1964897031d34c3c4b7fa9ee0b62421c7511085251e29085af0b250fb62d7868f09ae1d3c1f6894691c316cc26b868f11c215bc068967a96eb05f40584b658966145a5b1c04528692d7e1dc85f696bb010c38440b18e0e02c2292c1c12f8102c629280b1005112d617d965f0e0e16143d087a7096a1d1428945158a32145437c84c6964f21341498b26925319dc4944b5985b60b64026828e96ab2c740e74b51887247425a7d2972a0a073a5a6c31317552d2614295010a2d2d16113832723a92d0e2d28d9296831ac45064b1f963e525a59ec63b29a12c7eacc96c28ef7170c2c847738ef61dcc12f4525963e00a21b8c52506e12ce61bd883106e52cd6416883506ed2cc6b6d877c965f1114227925c963b02b458e47cb8f9616f2596c7070b964f842c84b2ba506010428b47458e8a1d2c12f4b2989ba20843104b21800e0b7258fc28f28912c76059856e963751046cd4ad995b22f2258bc63d013d2c56149831908725c8a588c5630b2122a626b88a882d305cc0b446b1815a1ac2585c79f30b92c260b9861d00da06ba582c06d26212bfe189920495af0a4c18c82d4958b101cbb1828e893305ccac443a98d360ea424c8201261a209e10381fb2afa3012281c5c30ce63b8224cc3a90932140c01198d88933126428188792a960ea410881fb193e10e4413887790f6328224cc503093221da450c4df0c4121de1d4821103f62b12414c5a12549209e3488877104e20a436a8237098905a60b480288a070ea456b88a115fe140c581c69b2655140e281820d03f621ec5c84aff87522b5c450957d03f60c2457ec87b197126760b481290361228656b83a9133a228434d932b0652558257dc4d70a2d2ba61478418933b07ec1068ad707522ba45be8b7f041a07ec8e98b8706122e4434785a5089e19f434d932b065226744488acd1702121c5c48331075e170c54b8afa95d32b5cabe81fb23a60ea46548ad72afa4d5c0fd83a9195e2b5cabe830903f60ea465c85a503f60ea433e823519152b5e56b83a903f6084464f887b2c3a328256bc1fb04220ea4c6c8ac5958a3284b0e8c9e958b07ec8e98211192e10e40e98c9911422b4464248a195ca480c3b7953f0c7602b4014861782e6150a246c2d505b21bd4a9643a9891a115c97988a1041a0ea443c861715ae3ef4247c87b17e50ea610688a1091a1974247869308ae18a40bc83a1032a4bccb1f8309178a2fa41d48707177602cc19887f70d760454acd83af1589123e106848d091e228256bc3a90741123e1d0848f07524bcc5dc8693032a4bcc5f3867d25e6474c5f08ab98b4a08d2521c4390cea283431391d094430ecc55c448d94420844106848d10f221ec4818bd2891b288410682111142474c5e4869314862f4c57491e303c6101c0bc848d17a21d441938ad7175a0f7411392110e7a4752246d23d09192ba68e98bc90872035c36d83a915b32eb456bcbcb15a31694566c67d04692b0e1f9976110ca1c1c0be856f14930a3c5314a439206220c5e843a987e60ea2510ca21114128fe572963902de1884554936f00e618ec014809514192886572894382de0f9c4a1970c930f10e4b6e48a1b08a261a35fc8a10d7d261e97d8211040e261c62149e7ac6e10140b795bd10c9261e0b783e7036a021c3a883272c7205bc34980d111be172ca61889d0c3a22ac2c787d891c316cc5a14871803200340a7479d8d2e538c38643a5930e264a14ed6ad14420e9414e8ad686930d24c4b46b1816600a22ddc8151015) (ReplayFast.packedGroup 6 0x57645e08ba908920a34065831114fe543c47788cd11f2222c1798bf10716352a535cbef17be2f3c24493091d0639ecb3b8bf114d60c4ca464a6b9d022e745e78bc10cce3a145db8a6b1e9a2b0c5f54e85887e10841d8889908e62f944978a4313aa6002741cbcf08ba59dc5f8887d1d022e7421c808b17521a5c53691e30c525d8c5f280d102ee238c3589761039e2edc020804d06262f3c43e844511320ebc19395ca9d032feca464a6b93b22724c578a6b2e2912d634984b49cff493c9844a7194e216625f4c89507812eee34695448fb71a242da879f0fb616625d0cba117762dec2148be88ae7116c12383d10ae6619273ecf4d04750a661ff82992cf939ee43e971c9cf315d49d54e77aa020b7273ac74704ca5db2592c0a7014a2da22c5c885018a2c94338858a9ce3493c1d14e6f97e639ae43e8bd08b171a64232884d2702162c69e4e699102364a6a6c69908ca4e44bb1971893eb1bc44fa4c299a9a30a408e8c509a9b046408d8d4c9cb73d340ae8e5a9ccb10ccc424e63885e5562730c87b18d1397e0ae815b191939760ae880f2411378e9229208931f1e7c4c74d498fee3522045c31d08ba10e40df829301150f0e42683c2955f574c671491b9236594a1a1c343312d022e0458a990eee1b54312972e95471d445514a49878e0ccc22e94e72e8205ec0bb88e30e0e2922045c31d0526117421c81bd1bc60b5c36e80ad0116106418080d5155d29b622e8a6c9c4b115c1928e249cb7203cadc4aa5954a1c1a72cd24f1839395e30c88409cab0c8472b49f984222e4a00dc01b249e27e20c0c1810ff5394e43d8bd29c6f22045e94e2587c6265a70ec8811979339643d888119c91e6619087992fa938363b58c7493f32c0c00d929b13f263626f7c45b25c51f6e3ee87db0a4e1d243c24d7d800e022a43bc88110ed32f643d8c448037006c1848d7d003637bc22b820d040e2dc42198cbd17c137be0fd820d170d35f66f78d7d1c1308345d54b7d83f608345be4def9afa083424783a91b2f2fec5cf4b238a3a2c8a6bed835003512c62d984b09a63304c3bf4bf5814e2fd2668d5d318e92d5e2168e1c968f38dc30d4b29851e35f21e1c439078507060e0989e93f727ec9bf4a47826a2d5a17dc3dd148d01c603882fa964706f4c524b17886a56d24c3c3db130d2c1e1f391ce952b0c8454a4a0f864e283a542c32115092bde1938af68bc7114c2f14ad9909e37ba51dc44b1475051e4418146946710bc51945058a0a519a534c29314d12a5e3478b4694471c0c51142b5883e0ad239ec2d30e7928ee0ae8b2292071a2477e48e18b4a2f22258c4d70e9e5c14258890311c2389428982771caa1bfc3ef49038d26135c3a78595160e5fb2258c5c30d1e135c2d9874f26ea62a428984b112d21dfc8e547cf90f636723e6c87b1ad51efe4128d308f7b2c6c6a247b9aba63342380c87b1a3d17563f087f88037084400d452b97ce2ee49028c36896b15bc314401bb1b2083400d8bd307522e4c43d83a2803758fc00d890287472f245fd8ba485f734741888ce284ab478c2038b17146908bebb8880104bd02de29580b681bb347c04ecce517f63652038c313062a330a00dc7bf003601c426b809d0e9e16cc28980dd1432322459495012f61037626b88e10b661d3cbb882fb01ba5bb4117877e813b636403884d700361a3c0df85d5013a187450c94eb0c5218ec326882d080a0fecc038b2c813b1a6c00d80710baa5dc40bc889709ae207425a4071b1b2006c3df8071013a034406b931b04aa4984714899125f50276038801b0f7e1a3c2ea809d0c3a50c43de8562813b0274347817d04aa0e8ca5592ea8bab1a6c2ea464f8b1e008444b40718f7e006c92584df00e209563a883dd0f9101c634d8e0f112d006e3df83a90e02006c038874f2e0a16cc47085132686011406e82fb00ce2864706985e81bb1a3c2ca8a3b0f9e5cb2038c68f0e02006cc54869b112e207457694eb0b9612d49c098d8803721e402c87010f7e1a3c1d482552636587400d96b7318a642c17d84670c3a286431d864b0c9e170cc3389d7087610643b1809b0b2603743e680708037095498d961d10f206fc00d857900b24becc528ad8846308c438480450505006e12a931b01ae1ee43c880d12c3a21e400d92fa8f731c0434785930f9e192c3df931b2c3a394c54b4255b1b21c0434783a90d364e048f1889707f609543de859d2eae14a472c4255a88e05f434791e30d364e0444b87010f7e16542cb87cf0f2e09543dc48e18e9e2384b824a19906a18823e7c83527751c06380857f09be135c92587bf075228643dc83a90f7e135c380857f0f9e286634d88971c1e5adc704470189be135c92587bf0d361c042de87cd0f921c0434d84d70b7a1f3eb0e8a188e03137c26b924b0f7e1f3c3808a978d36225c3dcc7510f911c0634787b90b32149ca0d949d0d361efc3e7889709be135c92583a9107e365c3ec87850e020a0c04797ff007e28d497d47b98d361efc3e7889709be135c92587b90f921f3c50cc879106a2b6454d92fa8f9f135c70798d88f930a041438043011d1efe50c83a9065a1f3c3e987bf0f921a3c54b9771013a09b413080671cb6472c2c9873326ba097c325852916b61874020856e9cb70f74bb884d709ba023c0208b5b092a5a4c12f4a97a5f60ea4196961d1432))) (q (ReplayFast.packedGroup 6 0x26ec232982d0e6d1ee6b3b809c878720043d343a3813a28cc04e869908ca21340df92fb27024e44bb184373106034400d8905039e0e8c1e19761043a270415e8d4d13122ce441d8ee48747342c71e8ab081eb203c6b4409d842203d4103809d06bf0f5c569813b15910bce1eb9203296a04dca9f83170c721ca4bce409d813a32f41ef94b5062e34bc672816d851a0c44bcb80b18fe21fba04ec09d188a19f432e82f3075205b461f8c2f1e9a277c4b18c4301622bc461d40b182da30bc7a689db1146203c34b80b1187a1704a6d98d502aa1324314894714fa0d7a179c67d07be302c603828d05e630bc5f18c3f1e9a203c4ec89db1392228c52b87f106be08f439b435f97c630fc1ef840507f6331c61e94db02aa601c1bb812b10c90bce22783332c76240476f80c7100e08e443391e705e50276a5a8317013a04dca93863923ee0fdcb1e843703a652d41af823b062e1ee41d18b430d410e8e1ef81372a7e0e8c10e803f036d1ee64be897f13aa27247a687b91ac10e8e09b95270c7247dc21b81d3296a0d7c1fb823b07be0c5ca9f947d0f264cbc0f1815514fa215cbab84c9074625f435043a393aa259c7a68a1b1ac503d6103821101ea21e43da8211040e03d41068e5281eb03d41068b6d17a62f44227867d0cba293411d87d117920e8c2d28b9314921bb44334a49900e203c5248bbc8fa30fac3e880190d2e16bc43280c32f75293600d977107e60fac1ec46238e0e5e521ecc6930c4503d621783d9041a2dcc5b88a4d08ae265c21786972f3a18a4bb180d1120a1aec07a94a12e312dce5128b78949b115c5264b71803613ee33b946309f607523a1ce2700b216ac3a18c8896df13244a34b6b8b5e389c6c78a538f2e148456c877f096f0e0c25b979a861f107c1879698940f30dc7a68c6093e31e2417c49858b4a2f82484c03f269d231e0aa880f1e9a54d4a6d413fa70211941ef813f0e6e249cb5d8a070ffa231a270c7f12d76138242bd80507be167ca0d932326fe4cbc4f8924b23bd1fbea3e97b50439138610e946e827f11944398a070276294a058c5af0d2e0f7c0df813f0fde5ba44018673130a17dc56c96cd000e02c40f7943109c21312394d37f036d188e2d787070c4658cc9b387750e51188e33b86930a421c1c73986230b291d8e0df884d08ca031477293810ec64e422c4c68502c2203c2c443578662108c498885712120d5a5abc1b71bca212a592c6731bf5086610c907690af24bc49889231392215a540c4272a610ac621389c9056115c628e849d0ae129ae22e8a5a94bb0ff40894a399f92066c8424941818a20ccb2f47638ec6250250ecf0d1fa1255602784c2921b01dc0c145df867254d4be9435986b2127c48689550bbd24b6c838e7686731a0472e412d867204b4ac748a58d0228ec407815d1bc522361e993a48fe715cc12f454b897215aa0f4c52903d1112649697f0872711148f7432388be61c2148d24f196d045e095813b005100762168331022e1fcc1a987f5113e0e4c148801c853f0a7c2248ca317c20c8c452854b080205e49d8963f08ae26940df868711265794aa087b50d5e18fc2bf98a9067e29745bc8bc317ce2ee40dc80a5089610a4a9e8331173e230449184312d49152e9d8854b17e516062d88b6a8a97152c4468580914b328c45292a093c319c4b0148a58ce2580c191ca1d112a579c50e889506462f745ed85c115022dc40f68b8717d22e5c05187b517621f6e3fb953d2b1a37ca191ca1d2aba2d5c1918be914d62c940608667112a16d492787db174e2dcc5cc844f03721dac53f8311051a5e5c47a950f114a1ed40e4834d17651f6e5f48401112a11a49b187b516de05342d1849f13c23fc480a9501320e130425f929121be408c0c387032042531c42983cd22b50c8e50e88950b6a4dac5bd832314721f6c3cf80d9264627c43ee4b7b943a22549b5955d16f60ca4ab14b7b8b6a2e440608b2526c60fe42d1849f202a130425f800d32161b04271941096af55745ab8be9111628945d04b5791162dea540d55d143b2f8450e823b11262f9c33085c115022fcc3408bab134a1ed45bc8bb916ae06e405287f7024254f446088c5119625244af89d30bc214cc42e4babaad64a82540cbe7112611643458a812bf260e45198b7925422ee40a680a5276210043fb84290242061c5cf92f508623fd44188482972b48aca9e4b91971207b45b94b7b96f607b45c84b6f972a2dbc5ea8429175d2dae26b8b69a6464dc2535c42d08562da252ec427085a2daa521cf4d23ba57d250fc6711bf92786812950522f126ae338937088931124adf829e9267127c0538de88a571dac29595d28b175d7cae9452baca2273a224cbe117a20a7c2249347040a2de433889a3119210e48e88bab169a02b40598a1f088226ac2c58bc30cce10145f98e6f12663d345f68a43158614aa499c42113b227844e4893310b211cc3f883af076251bc5dc481f96b6208a224c29f268e2f845e8820516f2112443c8e6f08ca545440f858a8893365c9278baa87172214062429f97de29ac14f8a5d14d60a7c5f78bdf173a3a0443c888b17e21ed45db948d014e10ac3b5866706220a3453f844f2f2e23d43fb88a50d2e2f940ca8b77037207241a6950e853f29ac5f78bdf171a4c34219838b053e2e721c5c1bb0ed6029c21588912ab2) (q (ReplayFast.packedGroup 6 0x2b449278a650476197c1c6d63902de250c008813509260e32532d791013a084453285a52882271c4ea8f4d172629bc52f4a65959a027252ed7e714ba059453288bc94bb11844ff8629025222b43218a5c81bb2b441088ba725e65b8406e4ba784222b4432f823b0cf6493c04e82350b4a37145378d9495a327cc32f48c7956e3d3240fcc451e9a30ba32fc207249e197c5508bad0aa5197e40f865f174e081c628924f17f6307a32fc207103e0844927809d0cbe231c9798c5315a2318a463cc3b18162fec60e465fa49e084440f865f175e231c33d8ab90139231e22b8c590d2e5e4431488c718652ebe55e8c3b0b4a1a5c8fb835e97570ec41c9481f8cba081c40f8bab11162eb60fe843b0ec7220c3b14bab8aa6281e9278aa0903f207c5e1960d18b9207e40f960d2f22207c979924f013a2eac5039440903f2af440f823b2c6e10f40b7963903fa2eb433e94410fee08d44e389cd0b3e27544af8867100e4dbc5548b3d056e16fc2ec85dd093a0454249856a903f2af4bc8881e975b0844613481f975e3d344ec89c9249e510404e45538422310a281d441088e0cc464341fd8cba0d040fe850315e2493cc6c450383fa07ec1a08bb1296a2eb45ed881f0f52154c281867b179225fc35085a517b52f26478821114fe31b23d4d4b52a7e601471e813707be1ea41178e9c975b0d045d1481f83f607f45d894b517b60d0440f85030aa62eb433e953f300a38f40508137284a10dc1ef8bc9157e528458387f1043e0fe42d386a112fe23c44ae989d17a92f6e1088c9697ab31c41878c98979317fc74e481f976252d4a9f8137086e0f7c3d481b726fe06c41b79771060e2ec43d483df026e06c41b7953f296a06dc9bf92030c7a1a6cbb88137103e53d25e1c207042230f25d9c13b011206da1afc67b06be2eba5d8c1fd06822e8cb174baf842263fa5d6c21119412af61038211188907f61a081fd157a2bc20fec341174607f25d5c20718d12e9e1038c1083fb07ec1a081fd296a58345d38553149b29346544ba7804607f60fe8ba583f65f1a5d1d24f0139281e4e389d5140d2156982825e882b33446544373910656da183c32116b61e6420a8625060e0c14202825b06e51ea609b8437037a0ccc22d8855157d1e8e3a88846845f0f7cbb8881d28161ea43d1880b045e5fbc4234ba1993e32541f68c9697332fd4c808c6e80c71e7c031496f8fe225ba5cbc06f2fc50dbea9f94b51c7a60140c5436386de0d8a183c321060d2e4e6ca8f4d1ac11f3e44087ce91ab148446a4b918cee1e0c4c84b8f8d1e1484676487b90f638da5c3c4ef23192df67f08fab0c063f3a42ad39d10a92dee3978848845b08b4b944b7380ea0a0a5b6d1830c0642ea5b5c42f2b5d2bc604e8af131b12ce648281ce95e307ec10681fd171d2b2636286c1105526664cc8faa8b37213434a859a956b22045e845038476051e0a387ed013a140c56481fb2f8e0ea4296801b156a2932564c52d2c1a006a55ac87907ae5cd457e450383f6140a524c5210b5e1a3c4a38e6709ba26261c18e728a07051c04e8a4913120ea41eb94b50a065f1a4c4d60d1951140e4488c130a065dc434785af07da26243bf990b2f3e251c9df84dd070615b2524c147013a60d458141fd865655820a3c23b149207f43f6809d0422051c55a81fb10ed2ad655a81fb12992ad610889c183f6325a4a6c3a931bd24061c187d48f1f0f1cc2642458d1e2dac20b894c828f5dc4441881d028e09143c7822f04be1d244204665910624021e1c5af2b9d07f604e81fd0cca21e4bb889c10785295e4408c9e8787006c1ef8d19048a0f0c74c41fd813a295c6d081fd1965295e04e87ed149233e40fe8ca9075229365fd8c74949302744e04a1b81420c3a4efc74d108d270698798d88fdb02742a981fb18ed154e2a9809d03f626f45198c830cfa375c3f689c12afa32024e0d4b518fa16949518c6a937b07ec1088c7a931316bc1ef97711a6252fa480c3df028e3a64122878f045d215e901863f026e06f41eb842f08a60ccc08082b929411fb60fd820717ed1c06c0780971569154e04e8b7c87472204380435f8dda3d3204ec211013a0e8c1af8d032c1a341a1afc35f0aa60c5c3f645539976154c68f867d10ae34542d2887b2545215e1af94b50fdb081c60e4553acee34721d1c3a3013a38221d1c09d074628941068ba28747027410882c3841a2e9204ec2c30746027410885530fda240442b82111a89240604e82c3074608442a997ab0fdb21e43f68d4507ca49223f6c879078234822a9c2c30746027410885530fda351442bc431110e56123f6d6770aa70e8c1618211013a154c3638d448aa70b0c1d483a3013a0844abe8d471a8258f432e855323a634fc2d286a12f2225f4bae8d3685870e8c04e821110ae21e43f687ef1a8a1a648fb89bb08ca0b0a3f6c3a310ae084404e960d10f23b6c69042c387ca0b0a19fc7ed067d215e1d18901013a2624565885693130e8cb068901813a08446628311051a24044de8d3e9203027410883a313e6154a42bc20718591fbe43d8d5c874702741d187ee90031a5c219898301865e723f7c20d17711f4622b89968747084404e83a307c6084404e960507451ee61408df72a41154e1038c26874708345d6409d8aa6027409f83a28aa702741d18553074602743dc832d1e26) (ReplayFast.packedGroup 6 0x1cdc2028439039e2b048e844238d2e04d40948a470e0e09521d1c3e703a604e450a961f07f606dc8e7937f14ca0512191c2310d3260ec1d18ce506221d3c2558211051a1a7434f81fb10ee108c38683310a8e1f3c3fb979713e60c8a2a3ca152c3e0c8c050876b0a8d1d3e118983b03f65e4443b46ad8efe1f5a34cc2313076081c70e45b9b1e2336a2dbc3210ea25baa255c8810f990c8e697887f06450dc63a785b70d5a12ac2dc851300da181c953837130390c8e4408d9484632614191884d068221e40fd820d040e295c55a894d0d323b9406284652e4e4e044f988ad102a52b4c158e690d86258c3b5913f00e22684405874d04620f9cc1248ad837e10e4bb18ae5115a2ba24c2c98512960c8c94f8a07130b0c8c4c2871b160526161918ba4920301a40c147ed8b4a32a2191c88b2cee0c8cc6c433b863a48b2191c34110f20f9c3a889850476062434e96770f365b14926881b15ee0c8cb17888107f6205419d83f903a61bec2e089010fda2702480c5af1201261640e884886472bdc3cd86950ea202342d9970524764d0c191496f82d2582c01449639102338a4a6c8811885250e45e81e2925b0f7c6ef48a78fee535a3f6c49f0ee11f1624f83f88ee31fdc56f4145828a587a3b6c7650dad1c365978d1f088e35aa08bc01f07b6045c58b42e5889e0b9233fc5af14a5196ea82892c8cb31a0472d462f8cc65732258c3ed096107be34b81ee8c5b2e94966443f883a10fa2eed425172116ae4c2829e8b4310cc5b842b9800e0ae22b9c6c50ae515563318d488887110c38641478bfe051a27dc43309f515263f68d048a830a84031433f86822bc2088c111067d14762aa8aac895b06fc59644919656053a0f7c1bf03dd00e601c89f481131f1486f406380c65834031808926ae12b206ed343036e60bc2fc4083810647a4014408983f614742d081fb00c6583406e8089195d037606e854100c607f41f2970111221d3c25087030e0a124421985f11f4a2b2a248c54101ba018cb80889103fa0f943a784a10e0a1bf43f8865908d202240c6842b10b227344af849104760fb4060820703f664048528bfc892319642e09165236a43aca6385dc81bb07ec03184ad0a82022406e9441138e275438d8433197219f40118c8117f6113c65486770b5647442488115114d1506031960d0a82018c38d8659011207f41fc854903f6169c3fb9441046a2734316867d12be01fc2ec8115093e518c33b8caa8a9307ec6454541895a1476b068062895b02245d2427384e66384154876c84e7438c139913e855f43fc8bd9327217503be1f281b480c7084404482af0c5e196c10887710112574c3b589cf12a619fc03186fb0272525c0e993bd093a100c0508b230a91018e044877101de0844317876b2ba6273c4a989d112c619fc2a081fd095a07ec642894d18f61fdc05385a5170a14740314829842233e22a0c3f90ad6150437d467f8c5e0224108867e8df707ec64c467f8cfe1694951467f8cf619fc64d462f842203bc04489c08b43022463a456b8272170c0a293bc8a83168432d849f105218bc2a0443f887e5a6a26cc6fb1b3503be04480ef06770844157c1fb18d903be0fd80ee848b3d343f8954e81df1dc433b81fd095a16bcbf38521055e08440448c85084619740778c99048a04e426c8c9b07f219ec2d390df0d4225fc1f389c906762162077c089042207f43b884ad190a5f9c07785af0a42250c1fc85a7046a58c4b2c96f081df17442d785210cee14b4a2b8e730ad60454ad580ef09ca2e8411d4943811a16dc1f38751160e14640da812900ee181a453c0ef047512b60fd821109591dc6044962e8e1b11442268d1e86470c8c1f3957e8cbf013c28b412d82ce04b206ec08901b912b60448c9e890b01ec0da40dd83fa322a044c0dd249e2a8404440dd811259dc24280dd095a36ac044938101ae03441dc8b068aa7012c2fc883b124912b606e8089090a493c19680710d3644dc2328737270216f42c2976b1335121606e8089037e1a6456c84650ee211944a1873686bf1b7c4418dec81130374044823b0b8605bc2a1963901a20ee40d7808713cd0a7619883b13045051609c867526da17d43ff81448113022406e829d2c3e60140e983fd2b7a100c1fd86750e1a003c01f865e853b27cc044c29d011212142d28207181d02261038485011212b40fe8c0901ba0f944488427114e0d7a256c2111815121610380892c1a0a741088c3b17f639621afc35f18190a7614e960d01110d7e32e867b1bce25bc350429d81120d7c10385a70b3e037410881bf18721a5c2908ad914a6164c256829c86bf2af4bc8865d06bd022606e869b159a154c9ab8897011212141088ce2890b1b0c56885a509092b461088d928113074c1fd81390b7a1a5c39b84b30112478c2fc81b70afe20f45b24acd93e6154e1038552959702343aa82852496145a2a9c0dd0d2e154c22b83e515a65d8c00780871249299632191e2928704f425c85f88cbf0f9c4924493883a2eaa06ec65f01ba27cc249924f129659dc4a18db917f6084466e4493a49e027432f80dd13e622d44a5823b0cf659dc1088b430469037632f8acb0cbe03741c6823a81bb0374568924f0926250c04e979114ca337466a842106262eaa532c21117f636324a1c2111a2d124e67b8dbb17f634b206ec65f01ba)))) (q (q (ReplayFast.packedGroup 6 0x14bc11ac501151d084633187f712ba272454385e10a662a3a0b8c44d0376109c0b08331101e57d4aee88cf11a6234444f88fd122a0bb468840838106059c0b886b08107006c1e980ad0142474c6c8843903a636645728211116e06c409481b5010601ec11a424d849a61da11ad7430209084633187f712ba27245438a8f0a66505c2f0420d8036346c22680cb0d0606ec2138af719c20c44146820d113e0cbc1988d6707a6117cb7c420d8036113446788fb2bea0bd4bd08d66840f0a3421388f10691042692d8d9880c7081cab58d1d040e55ac64f82072ad6032c103820d00e20cb4108961f19c6042436180631b2508460388ce31b36042414687f72f2e364a106c6710872496c8e881151b361704ab4887900fd081e00d8cb5003634cc00d820726ae3692103c01b01961a0c0868879084e081c07983e503fa51044e388cd2bea36042298101061a006c22681bb138e274c46688f903ba05541f7892b051a33f2103c01b0196043443c80f303fa51044e388cd2bea0f246c041fd803637220fdc8f10685042635b80f380363692062c1090e61027600d810c80c71dacb5b904c8037084400d402387be089c4c383270ea255b44f4401b840e018c00d8023041a60d45bc40238036018c97d401b8036008c00d924f03f5006e00d8063306a083458188011606168411d809d0b56166c22b843313c62f9a00dc1fb00c60b0c11a81fd041a0cfc8e9859f003619f406289f9020603b42d3828d05f22f1c3c4852101e65e5219fc20d11c108d603181fb013a0cfc0fe83a9041a018c34c80c5046a152c5e5423580c6006c33e82348753018c00d80c5075210e411d820d0b362f2c33a923d26164744508886514da0554b9c8075177a0cc4c1183af1545006e00d820d17a507f6106806317a107eec6c806383fa07ec34e80c5104e018a0fdc459018a018c8e981fd03f60f14abe87ec878b07ec062806324b60f14abe8cae878b0314031957d018a197403183a9047619ec350897d13aa166c0fd801b1916215c65c8a4b186d07f63cd83c52d7e07f2067c46103c218a406780d50c8618e45af41fd818a1e6c1e2869b0402018c1d4823b003602742d28c3b0ef207f42d399090d2e23548fb8c3d156e207a0fec79b018a018c1e285a5183a006c62283a9047619ec517865d0a821a6c100809d03fa1a822d2c79b078a031434d82010036018c1d4823b0cf619742d2869723ee1bb440f43c5818a018c1d4823b0cf6197400d925b23a61eb457986fb138207ec2d283c48f5b11640628063075208ec92d91d30f5a07ec21c867b0cba006c64b86fb137a16942e0844f0b361a84642897d12fe04dca9f920313aa257431c863d1032298455f87890fe2399c2ec85b30f891eb60fd801b194236746ca809d0b4a166a3cdc79b18850f162cd86a1078a25f44ea88188f37116467c478b9e9a297a3a7c5c30be6500a377c521266118960de879f0ddd0f165798293087206f43a78c85026e0f14a5080071bdd0cee21c81bd0675094e149845b15321894129433b95221e7c129c31d0526116c54c833b04a635f436a82d68e9f0c6c08046ef8d1e5b5406c86ee8c5f0ec431744b98ce619fc25c93b48d3f16bc34b81bf2802137c37744b9ab9e235425c869e8ddf251c2d786770a42363c29284dd0caa181c2e4898883fb109c227897d12fe27544e4886903fa219a34fc05903dd152e29086770d2e06fc5e885af0cfe0dc4bca805903de02d42a545a1a5e6168234ec0c50d8e018a34ac5af0a8f14843478d8f315629220fec809101a1e2c42c885b0fea25ca00dc0c50036151c0fe829b003603142a38883067e07f4348d71b080a49341ef881b102a5b64262414788721ac490d401b8036051c41445478a8e006e00d8ba28a8f006c0a3821103f6321200dc5472cee0844103801a8b3719ec11ac0c50469006e0a3801b1885151e00d81472c5d093e18a8c74803708440a380c50a8e1a441d4801b00c619dcc6c846527224e04bb1802102f2181ca2b859b0b86093a2cdc0c500c60d049418585256d151e0a3823b0d2a151c232845927025d8c068859b135225b421c8699016a030a34cc0c5041a39c44fc459b828e08ec2a3967727024e4422c84650d2a19ec0de884d0d3219dc8e985210b36030c3778d3d0b9e57ac05a8a1312ea503234cc0c5041a16ac11a8bca8a8f19ec0a380c531b2018c8e9925b13822ae437d448f87fe512222cc0c50846018a191c5af11061a62118c315173d006e062801b0752018a0a3c20d028d0076223801c828f557c0a3894b018a018c445929c828f221c22c8e65018a018c94d40c5891e051c68c814703f6123c1188879018a295a0a3c14703f6123c1188ba310ed051e440887903120c8c0fd848f0462321419f83df028e21e434e8437026e480c31c8ca52d8a493440d8405102a5edc26285468d3b0c8c247962e8d331e6c926881b2d9620541c1454786de06c2247c48f307621e42a381fb0f6a2bf22a3ca33091f07ecc1d823110f21fbc64580c5818a1eb404e4323846221e4b71809c846308c41918d190a8e0c8c118820d091d151e191823110f20f942a395d703f62bf22a3c3230462081c7304323846260ec191820d10f512ae18898d2864760ec11881fb10ee493cc1d823103f621dc34c8323084712ac0948a470846005c35844ab95ca) (q (ReplayFast.packedGroup 6 0x219a0fdc01b03f2346cb068d328163006c0318235016207ec1798a6f1ab107ee38d81c52c1a05b400d810d10f232d461b80cb148505b600d8dd4816308d410681fb07be52d418b92030cae095c0b680b108420c4c158887d049a0b6ebaf885882db006ca5a8d9102da338212bc3df062e54fca5a81370e524e020fdc01b041a018c6a182571ab621f421181fb1999095e00d846513e6108c6a78ccd12ca2fea106c01b046a018c1068437026e0f7c12b874103a654fca5a80a105b607e465b8ca710fa14ac6398751162e1cf45e642db803629dc64e8da71b32058434180cb101e1704afa88d11146182212bc01b00c608d410683df026e10dc2ff81d32a7e52d4050825706de5adc0d6808d19d60fe416d831303f232b46398ca7051a34243b596d685b7006c53b8c9d1b2236640b080cb093e40f212bc063041a0b6c0fc8257040d0b6e00d8da504af220c348423580c60f4c11a84332ab2114c0808891058604dc19994a1166a095cc3e42c38036356211ad7910036018c1068333058652d411a81f9194e32dc43e8bfb130e31ca11ac01b00c608346f58437026e2afc3f882c32406195c31e86392a7e0284a5a874107a632746d38d911b32032c2e08a7d1cce167c2d983f9093e17643188961119e23cc6a58a7f02aa08d467042c3886e04dc1e98333294206f4a41953f296a1c02106c01b0106350a0fdcbfb13e6353a096c01b2d19020e00d97a880c7018c04189a514f219c44fe8071257621e455981fb025a556c4f98d1d041a074c09c961f07f6079cc02809526fe154c39b420d9a5a124c686412d810619c403189a5156604b410682c313fa01c433892bb10f227f4aad89f307460b6c2498d7a85b736ec5fd8cf6858708340968063010619c44d2955b257627f443c8071240a297a106c12d00c6020c0fd867113fa26941d18d9a83f7020c3388063257621e42e081fb022a01fa0fdc671146227cca1391d103ce27ec91c417187f659e2041c01b010605c468d820d1a1e07ec69a887d09263d3418a89d91982272492d94411a5107ee00d808302e2346c1069675068262c421380630846330418a89f31a4a199c3b595a510f223b20b8c01b0106018c9ab84571a521c6c69a820d1a1e577c43c88c68107006c0318083062605c4106812d05b607ec50a8dcb1af221f424941fb86261104161801b084e360c6e18dcb19fe0cc409c81fa85b704b410681710106018c3fb89f306260ac4161c87d09260932158c01b1b865ebc67f417182e259dc031424d803635d45fd8cd68107006c0b8806314de108c6708311051a0e8c6cc87f72f2e020a106d79100c505c600d8063041a11a43a0801b088227ccb59939127020554063810d062605c443c9205087e24bc47c891112f6201cb2f878926b2372492d8cfc841b006c03181c5041a1d04086935710f25e4461b824d1e9a27644e4944103f9093600d810d10f2108c67f8bfb13e6370a106c01b13e61c6c6c8809d10f22fec2118ce082e3006c08688791aea2fec2118cd6825b108c031408393e63642031c20d2ba2006c106817100c6109cb558c7f0626020c09c812d10fa32dc2f58c910662496c63982b103f70a34333876b014e5e5c53f950f0fe223d431a84490bf104b600d8083027205c463f80630626083492d8c7317f6329c1918cb7092632441e9812d03f6587a041c01b02e231fc0318313041a32b43fb808310fa32dc1268c73051a5e5c158c323194d093600d817100c60834041887d15ee32da041c01b195a170463f83132d56481444c944119220ebc4e788f3010631cc5fd8ca70cee01fc08a834f14360742041c01b195a10e4507832701060934358828f039e0b6c08a82f8841b05c4031820d040e496cc718c811566084492d8cb918ea124c5fd8c9303ba32a2106c17100c6081c5598211041a3202108c87d19710836031831302e2081c213820d169610fc1d782110d6e2932108c6c923d6324a106c931139251046574207803632d20eec13903ba509a0fdc1b7036201a430341dd87a6081a0b8c1f900c5059e00d8d32810710e40948167046a073a031c0832ba2018a041c063306a006c0318c9d1a3606ec34180cb089a08346d3808319c20c4414681711ace0f4c0fd961f1b3217043fb97971b2219dca2b81d5022a0ff41fd81dd0cc61fdc4ae82b1150e15c42f041fb8036018c64e8d1b019608346d3808319c20c440b88d6707a607ec1084207825a24740d841fb803602bcbf386770142346c065820d1b4e020c670831102e2359c1e9868303f604a48f5860683f70a3422681bb23a20ff41fd81fb03bb233c47d97bf03b907ee10381fb20720d940d842118036028468d8ce1051a0c4464e844d019606ec2138d912d6e1dacbcb950f0fee0d1c1a68d99027240e2041c01b041a369c68d844d01961a0c0dd843903a6474c6cc8d9101060c341f38211119e57d40ee8d6702aa093416181cf022a04a45ac82f98ece2a02161c23502521ac2126c081049908d621c91d1035a18ec04094590d61084633187f70b8225744e48a87151e14cc2ec4083803610e40e98d990cc617048e98d91089a032c34181bb02e2359c04181cf022a084445b88cf03ba055416182f9114e198c3fb85350a6e08d217cc3d3090a0412161c6630fee0b0c31b894912be271c2f08539151d0b0e33187f70a62) (ReplayFast.packedGroup 6 0x587411c408383f6020a15cc01b2f89036633b8b6701b2034c5c7841112dd020e00d80830cee14843a085af00c608ec1f6868f037a18942a380590dde14942e4877f1e42181c26f943107ce599a041c08303f7006c0fc97c48107006c0e28063047607e40418c73194e07ec5fd8c7f00360ebc1d88795192106067288180856b006cbf542b1afce06bca2b80af02d10a6e33b86070052123c0ea4299803633846c88bfb1a350a4633a81390b86587c71d8b1f133a06c40b9860684af1564a824251943a09448cc84f522f5094627c9662849f006cb40420d812e38ba0e5c6610c610716031823b00e60f944ce957d0c16474c9ab9575064a126444981450d62540445485bd25e64d2c00d83f9226e168c6e0414588720a3c35882d480e7018c11d8ae500e6071434386710d921aac0b98145106a561a076d04701da446a0e2c01b00e6018c11d81c5103a1d0418e88ab15ca2a440e58835106e618a0e5c01b00c608ec0b4899d036a1c2c014806d12322c420e2c063047601cc57281459522530c0b488a1005101ce2118072824f21f4902407380c608ec0398825103a119c0a288ab102e208457291d30872074c0de84c5024e631454f820d02e6599c0e284c103950836c6292ab0419049e1f38ae500c608ec531816900e620940d881b50102049a0a2c063047601cc40e8439037a026433886c900321efc99f81730d1e1aac26f8543106a192cb33859c8133006c3a0407380c608ec21c81bd147e0264c628dbd00e628340e792ab0c7e2cf40ba81a7049e58742338144849f018c11d8a3f013236f4464823901e50266031823b15ca10e453181690c420adc59e91d109be0262106d33316422ba20e5c74d106a20c43ef82b90e11071654984d72e0a4b7c70b414588321f9c3d1413580365a9a039c17300e61882093c439037a04d409480990ca22ba204cc13502522ca2031c0630132008c21b92308047018c927801b00460264a03953f296a02c41ef8063026e10dc3d481b70e8204269bf830681630f7c19b81268047006c04c83df00c6501c09b81bd2d9a54fc9019761015a18e431e863f0162008c3a040b18526118c30a92070e724a4c166876c8133018c0589601016219c4aca81090132018c92781f91915042605886712b2a351404cc0b100c6580405886712b2a026206ec32107ce1d4412698250fc62dea04cc0b12b1602c435b83e7016221e406e80630bfe051492781090132071452f81f9049e124a0e2cb1b138e27543c541098272587cc0281ca813302c4084814510f203745598da9038a19c403185ff0102021c0ee86890132072ea1381b11c7a062a04cc059037a04540948029275e026432a85bf00fe37320e2c1c5036e04540e541dd8d1a28aa0a2c0b10d92020405886c9036a01d4037815524b619c421c91d1022a018c149887901ba2acc18c8301172e10f43c48145038a072c340886913b62454c1f8a5e839730dc3178dcc828b02c492d8879156636a4340886909b22762084ca3101610376058958b07a6018c22d80b12ab617fc43c80dd0d02042409c81dd24b6074cb0f81b1036e0ff49bf8a31028a4af42b182470f120e9c403886313b227240e581f90829072e5578d92821302c443c8a3100b2072a06ec0b110f20f4c0318ab30ce228c495a86b700b2167c08480a1039604e492d81d3028a1b0c1fe85c5260a1b4406e874d0ffe1c2424e8d011bd237120e5c06301620f4c08486b70ce24ad434485ff041a1b0c98281ca8213509c7d493af026a04a408441cb816219c4031829907a6116c2ff81bd1c7a09440db81350396153c54c952484a300fc2a785732e910836344845b0ce206f421c82930d922a6420c801904a203642e78dd31411042601483fd2b8502c600d8063016204241df8d430162018c92780828213006c6ac80b180c626c400d8063021202c443c887d03f20a4400d9659021902c600d80b10212109c03182570536297453396830562324463983b1062a22641068393195a1fc465b813927b6190c1b942b183f2042214dc29b03f25964927801b192231cc653858b196d0a6e00d842715e60a6c0fc8cb71922329c33382db24b6624a12bc063249e08e600d89768163018c058801b00c64f943a0420d884e11cc457862b06ad07ee18a876b014e0ad4ae94109803607ec031810919c203cc1068d9114ba327400d8d6706621e7cb2c85af1b4e08e443c85b684735aa42c483af04720c843a887b90fb1083600d8d67041a1fc43fb8d9926da190c1b98da70b1621e4126c3e712e1083600d86671ace50dc4e389d506421d44927879f2cb232746d39899101e3d3443c820c846b006c2d786771b322a3c3b38e732b9e1f5405a87490ad107ee03180b101e5042600d806315e63274079829b14ce369c6c8866703f6359c3cf82350fee042211ac80f08a20c7421382db10f21d44106c16106621f5c3b39891138e233448895f52e220e620fdc063067603ca058c3d306420f3c1238df9131d018e058956b0162501c03181fb0ce2340c0fc8c7713fa341a0fdc0b12ad602c4338940700c607ec95d89fd14f221e44f98ccf17f635420fdc0b10ce2501c03181fb2b2a322a0fdc1f92b2a3512058c01b00c602c42a494b52406349431c865703f631fc8fb82f3062e095c6878d1b198234d4407967508421dac340887d30da))) (q (ReplayFast.packedGroup 6 0xcfa09dc13b02561a5c493944311bd15ae2ba8654862f0ff4ba742ff874621f41cc4001870e1f844dc881300024f5a161c2c305fe322c2b58c2d134a351418b820b177115ae18b81ff17710c5e16182ff19160c046168317040a351218bc31705fe322c2b58d450586115c1808c2d0d1a1aac3378d51014a57fc21886c3048215c606090288ad70b0c17f8c8b060208146164301934a0b5217fc2ff0601006e00d9854853f006c14f4569803662622a9c01b2fed152e00d8b8c8a8f006c5ce4543803631fa2a0c01b175114e600d8d0e8a6f006c61a4535803634ea299c01b1ae114c600d8d668a5f006c6d64501803632b226cc01b17c9131600d8d988967006c6944499803636c224bc01b1961123e00d8c5e890b006c6e744738036329a231c01b1939117e00d8bce88b7006c6c844598036361a228c01b176d113600d8d528893006c6a1444380362f02211c01b17e1106600d8bee882b006c5bb441180362f5a1f7c01b18e50f4e00d8cee879f006c67043c5803633f21dfc01b19e50ea600d8c148747006c62043998036319a1cbc01b18950e4e00d8c5486e7006c615436f8036316a1b2c01b0b510d5e00d8c22869b006c68d4349803637021a3c01b18c90d0e00d8d80867f006c6d3433b803634d2197c01b1b650c8e00d8db4864306048f042ff8036356433883211aae1a1c355889305fd0c860f9806317710bfe6a282ff03ea2ee218bc01b11263562180c1ed18590bfe00d82d51ab10be643e8d9a80930124c2e831916160be43908e4329320bfa17cc04930ba0c6458582f305f20b4411583fd048e0c041e882868603091c22d8271074e1c9c17fd3050fe50be618c88e8859f1ddcc3d40498092094e22d8439052606f454c831930ba091c1e88b81104501261238049059e0c6453480bd07a209fa05ec095308d0126534809506320a4c17c825305ae012405e42538ece1ddc042825285f30c64c2e8a69048e0a4c04a8ac730b64bd4c23849704524f9c37a828285e70a4cc3a921a85ab19c49018082842f005c29482168563035c06887070db625b421c8e3c853b2c3c9c842958bb655cc2ec41ef909e214412f40fd910a03f4086c4632a2903f62dd960681db0a9c0fd80ed0eee03f436f82a881db03b45078707003607ec15380ed141e0c9c3a8810d0432007c1cb82a903de310400d87370e0e1f7c20281032b7a21e40508a271b3107be00d8205064e03f436e8a0f03f60a9c086821901da21f414a8737249e07bc22e829118b62bfc147429581fa283c076832703f64bd439b810387f6530207ec01b141e1d440fd82a7021a086407683270ece1de421380fd020608141d88c3508ba1cda081c01b1882364405287370e0e1014ade8d99172a2a3a07ec01b299e4bd43b383e701fa08140818445052a30d44f78c228207006c43e885b138e2754225829518465b8473e40fd803631046c880a52006404408180fd201e3e2c287808d2016361c2bf84e920190a561898dae8523006c68d820518450a3e00d8c35040a359a10cc01b317d07861938779309103b650780ec827f01b427140ed803604fc153963904764e04b1d8327021a07ec154868107ce1d440f08d671882350c225880f084a0a3c43c886713b219ac46189c905b651043f88d99108e2b2414880ed0392028407880e1014a3e5481b8d91010251241dc40ed8fe20f9c08a83530bf22c1c10c89ad01d90a463f8842507ce040c07b80eb039204541a985f9160e41444d68fe6851f006c15383270ea20f9c10d87e32e0e20ac39787991d6a346a0f0c01b040a30d4615887d00360a742498155062607842308c22827f101c14a8aee821b0a9c0fd8201027e043211ac01b2a35043600d82a7021a0c9c3a0410d80360a9c0fd8201044e0f6c11a810d2ce2545c3a88a0f2a1a55b408b828f23aa0a4415887fd1cea1b52158d3ad06f21e340f04235803607ec1538227046a0f6c3a096712a2e1d4450780792ada045c14791d505221f1ca4a42a98036319c1028da6854f55f436382a583f618b214dc01b2d9d08d600d8435046a10143c9840703f60804b1c88b50e820a461938b452dbe484211ac1fb24a258dc10041fb838a018c1ed8987026e08ec19a953f15ca02b43588169010206b20e9c30d054a0a9c1548ffa81b321f4634408380c608ec0b880d90d6e020a06cc1392d86170c0e9961f2fd20ac41fe80af052206a4b048b25106201b4310408380360714041817119c210ac6a197e70cee018c11d81bd071a32740dd80f32c3a03646d3824f1a36110c34280cb051a0a6c43c88431ace0cc40fd95190f1208d214dc9f10d2907ee00d8d430662338421597e7138e248c1468d1b152a0c841f38751049a26743f19827304a0a6c17f8e5482e3018c11d82d50d0e19c495a817103f615aa0b8c1c500c608ec04182d50ce24ad450f817114620fe46c986870ce21aac43c8ce30b3e029c6f4849f1b350b5600d8083038a018c11d81bd19c2350c6c882f305aa3662179c01b0ed6029c54789cf11e6254c53f81251a36361c046961b09ae5c143a042d58cea0604b61417180c608ecb1c81712c6d020e031823b038a020c3438671256a1aac2cf8879111e1adc518838d0ad607e41fc8c75195224cc65741fb838a018c11d81bd2d86074cb0f94970966100c2a78a228107018c11d838d0106) (q (ReplayFast.packedGroup 6 0xcac1a3443f86ae07fc2a042558a6e07fc22141cd871a1a4c0df8489087a0fcc21f814110ca1c1c0be856f23c61774294825508160a7c0e6820b0caa1844a18856301e616cc12b974d0f760d8422c443f871a1224a9380990cee0a7c1058698887b5094244441d8976337a15ac2b5079d0e361f396e102de4bcc349963f2c7258dc1c681b50362034406b840b022a0ee4493804111be12b432b889d083a1adc357888f10f210f410282a3085a02940e488cb13a61ef221ec43d183a306c60f862f183110f662183130cb230b220ed63907ce05bc0d88927071a0454b1b843d2c7e5b8497986a107460d5c1b9853706260ec4780841d051a0ea40768234883b0ec4198841d1246241c49798b7087e0d1c3f8887912e11a861c6963f25e60a3c1c696e125e60a44102963901a20f9c0b781b1124e035c1dc9637087a4bcc22484c5066203cc212869d81da0f3a212c42503720a340518923118254f234dc87d06450d6621387f7023a0d6234cc4b108b25dc4244924f158610dc09683f3069a0f3c34a845b13060f6234ac0a70ed65b5c53f4691acee03ca19bc435066e1ff41ba468389da3f6233ec4f9170d19ee44288728cc318eca64465f8fc21afa32ec3fb2ded19666128c37240a3172165c2cb1661190e31e873e8c6f07cc14f83d70c6e501cc06463783da18dc44983468c6f07cc14f81d9013a501c31b8e6307ae33a4afb848708aa07b46128c3718d2190c63095e50b624b4c15183f924ea127c19286c3018249b417a90188c871a1406581d902c2203cafa88d11146482459992d28c6f07cc14f809d280e07e41adc1ed18850a8e1ad8ca9054607cc14f435b86b6364c00a8c57054618d60ff829e86b70a8c1a4c20b053d0a8e1ad834905460b0ca03863518ad0d6e1a482a30586501c62b82051b250a8e1a482a308d20b541028c5685470d246c982a325e632a43438e130c6d0a8e1a48d93054635dcaad8ca90c4a18da151cdbf0c8632a400a8c570cd610940dc845706620d24add8bbb2bfe36e421881210fee33c405181c911822314465890b13a60d6cc4882a32a860492321c0630c6f07b462b4635869210bc0f68a37195118c6161811d18b918ae41d85f88c4b10cc4f246158b86172c0a7460ba1fe45fc17890568bfb3f747dc82f11f2d174e2e98fbe8bd73efc89984f12279014e16380528bc3641c5bf45db90f255022ecc5c10cb116debb185dc8b5716dc63a85ab078a556c5cf85d90416338a2ecc0150b5116ae1e285b718ea1a3467d85ab04ba1aaca9d83a90cde33d467885c10bb2338c3da82c3014a1f6a2ecc3c50b6e31d42d5825d0b7516ae66c8cfb078a224c67185ab0b7708141d445ab90f20f144428d011e9a276c45189151126338c22285ab101e057457083390586509467a45b78b6e07b41d445b799f607cc2d5c063173d16a60ff83a9875256fc60b45a791261ed2088c1110ca916962fe82611119033e04e887905b6608c3f88155019d0de63358f4d05b627643f888c31bc20de22d0c36f03da14022a4c3ef03da0ea227dc47303da0e4a269c0ad02d22a2a159c31f065604940b3429580c6278411d4125864a0cac18f830d09f6224c6618f071a4e134c2a4823b0d120f8caa28d2b024a2d4c69141258b82199c0538125093e25444ab877112be23dc16182b3043e0a522a4cf071a4e029caf285811a56348c092895712a623dc4e782b3286e2a3c10f87f105860f8cbb345398cde573a27dc31f065655ac61281ed154e3202269ccc30ed6349a0cfc4d320ea42e40cf8fac89a7134c84281911f91134e0cc81931f4512464cc90b4878334043b58dc48637383465442f5982e1dac62b42dd82b60574649419587660cc43fb922e82f70f0404e40f986220f12017d07d03363f0200ac015074200bc16e8e4a805f03e400a92f309f60a7c34984572ec60e84b1f89a5086600bc0bd831b090621e40ca832b0aa61b0c17a80d1120a036c1e4c5391442152218dc47d065602720cac0150d2606544d2924f096500be00a84570d2618a40bc81952ec613ec4d28433163a073c18d87d1291e3e245ac802f0f8e16f40a2848d09ae197a18dc0f9002a4bcc27d829f0d260654b1f89a506360ca429c84b3013a21e45108ac30a9103e6712801508ae0e8471880f905bb010401f86ba81f303e40bdc3e30fa103e600a89a5311210cc27d83a12cf218ec22b8e3105c24bcc14f8693032a11f419585530d860bd402380f909ae1d545a38b4881f316f407c807d065d03e67c880f91fa5005611d806302f662ecb378e2505ba10cc40086971a1600540e742dd82f608ec03184570866061c4c19461136e18a20bdc457296e08ec031817702f64d8411d806302ee05ec567829f134a0b7435d86b126fe0f3439d85530d860bd651c81a1033a3e8a16ec45708660f34241889107920b744e5817b0476018c0bb8acf053e0bd403d81a11f890bd64d2817702f62b3c4e582dd0d86154c8cd80f90e0e01047c842dd82f6134c11d806302ee2b3c4d2873b0b7a03442bf89050eaa124200ac4572f3a0054314404d8d2e117422f862923c65d8c0aa8177018e1c1c24484392ec229b43588449098a073c08e85c11bfe01fc2aa804d0ece5b444ad8b5905ba0cfc47c8967061a0a2c340844f05ea2184904459b88620ca4b79458b90f202722c4c2011db6) (ReplayFast.packedGroup 6 0x5f220e0ce29067a004c2c08a050d8212fc0df81d708061a4ca1585790b6a003400783ff071a0a7c0f0988b1322169c1b18367038208b219ec1d70806004c0df828b285615e49b9433b8aba013cb8441d78026075ca1542558586046431841d7802609542da951f140a0e3406881d706766214194433b8026281406881d7071a224c2da8a0506534c0414f42d780fa2cec41f836112762cec41d883f06c212fcc8386e11fbe3f6c7ee8fe11f663f643f087590c021c5410983a4851719b4a65425596d2004a116cc4d040a3622115d74d2989088e2568fec83c3004c34986aa83af19c4587967c80031c7400041c1967608b441c817d82fa06748a7915d09d245520bed08d212613a4844417b80263a1c930826704ca285c36084bf06c104d649e86aa817f42f48aa81991f9d02b62d182a28027493c0094021876a0edc29a401380420e342588013002a1a4c09a829f017e02b433a822b044605f42c781e3071a008425880ad0026005409a829f0cea08ac111843902f62d520bec013087218ec0bd8b550b2102b601080bf0f2e0e3409a829f096205ec00980150d2606fc190822b044610e40be81d709822c740f080ad038219542e4877f0daa1d244e140ad802605ec21c81d7163a02b40e0c64b0b0e1642056c1e1002605ec21c81d7015a05f40df832100420c2434985250382622c3838029080e1ddc38284df0f820b5a0f0c01302f610e40eb840b0ca2070205fc38d026a0a7c01084b102f6004c00a8693037e095405f864d081619440f0926b03820c8411141c182f6004c349817d163a07043b44255871a04d414f80210962004c00a83090cea0a2a0bfc17f069a113c19f417f888a110419d40bf82f6004c194833d03a204d40df86930caa14a405f804b071a0084258801302f60d240bf829f002a0c242fa825486931a4c009817b0ca502fe0bd8013017e15bc0eb83fd07f658243b4433d82f62d44009432982f6004c32585cb065210e40be81d70e0e588c3584329871a04d414f8013002a008425885c3044608aa0bec439069504d601080130d2606fc29086770b5e05f443c83290caa04d42e4840d2d950ca600986770a4200840bd86930c9a213c93580af016a15bc0e083d8826b00843cb87910b5e004c33b85210d2606fc29281350ca905f601085af002619dc29084b10d2606fc02c869f0a4a19543c88797026b17241c1825f083a0f62010c0210026005404c8e0f0026005404c881d0fd605f4554817b0d26186c31d81350c0e074209ac013002a0264348838d069100860098015013200843d0961b0d2204d4426881d02f60c2434985ff09ca135c49494eb15da62a49dd863b0f4e1d14370832908721b0c2a9832d2292133c89a432982fe11940df851f03ae2c74a48422384160ca20bdc38d061205ec19e822308ba0fec0098693074200540f183591306030a1d0c45d07f6623c00a856f13060d6612a829e867b088c2328013002a12c404c42238026005434982230082013c19e84d709622becc54809d0e96225c3d38940867b0cf41c68013002a08ac208433d8446013c020835904a20cf41b0435986b20e8404e8013002a193ca8543a1813a004c00a869331522a7404c43598446013c02083590ea20d821acc2230082013c19e875104a10cf6349857f23c50ca61a684c508b61a541e7428bac7e0956115820b0892131422d853106620ecc1ac422b84161162111c38d061205ecc4784b483c30164426869b08b105ee0098693028604c438386750c4e28d2009d63f0b36115c2db842703c2533c0bd8223066208ac1b7839304aa21e404e8edb0732112c2588013072e0d5c2d189c5095a0ea43b584aa84ab08ac12a859b051608ac0f0839308ae2fec4e283a8851708ac1a34255a49e0d5a115c38d03c218d2111c38d04a905ee1c6859b0b6e078414f822310f20474a67842704aa07fc0bd819507521dac1c94223944209520f0c5b7084e166c22b8309071a06fc0f0809d10f21d0c9278223045651044e3825507420cc42238a211c6210540dc84252a86151c1458431064a61a2115c09d10f21d0c0fe42238a820f2425941e1871a5b9c11181e1087d088e2cd84570d260ca43bc9849067907862cd84570d2618a40f0822b0b5e166c2db8309071a1a4c0bc822307864d9c383804b007e0fb40a6832b096e174c29783968787088c0be859b0b6e0c241c6822b029a078426b974d065612dc297841507860e5a297c12120f512de26c852f0787006c58942238446166c2d7838d0ada12dc2d782230ada05e42cd869326ce1c1c02283c2896f14141e1c32b1f11088e2cd8309078616bc44596e70d2606fc20685c90dde159c25b924b04465b543db875f07c61ee2111c59b0b1e0cac7c4932d0f86088a25bd8a908190f0e349884f078610363ba8c2107050f0e31f84570d2639cc1e1804b269e478a115c5af0a421a4c0df8e2715b219fc4a384dd096e07ba0f0c38d061a0c440f085a90a8d07862cd845706120e340df81e10ef216cc3b486dd0032172c1158e27029a10322dbc30906e60e340ff84508b370e34244433d8b6618a2115c431067a166c1158cbe8b6705e45ba444d8236113225dd543058512b605280a707510c262568309095a11941c686930d22082c24485b7053d12b61c681cd08ae00548ec832b095a07fc20c44ada3b2))))) (q (q (q (ReplayFast.packedGroup 6 0x17741f580190b5e1484432801301861a5cbd6859481e716ec1e740d786de081426240cf88b608141c940cb802608ea053c4ad014e0f4a051c891013704041f380a3013a221c0798207013607a411a40a38196121403180f9046a0acc0b680cb090a018c31680f902ce118406b8343013a21e47a689d91392230c1a38233244a11fc16183c508360cc4051953d0cd621640fe81c906a6033a07cc16d01961214031862d01ae0d0c04e88791e9a27641a381b9013203e406b83432446475c218811c81f3027443c80cb090a018c1a3866b085a035c1a1816d1e9a27644e488590fe2026423b847b01f249441e240f9918606e4225828d0146293c44f81c92aa20b0a065c0cb002603e2079c1f901e503e6103816703f203cc1598455132e18b2065c0f90196051a07cc13b062603e407992f3054904ee0b6813b01324bcc1038685013a21e4107862d078a0714901953f026e267431d863916121ac20a3c38d040d04ee04c809d05c2004c103868f0f1204ec3169203296a54fc31e86371ccd04ee43c8013040e06ec31682c3084e035c1a19357038a07f428183c4823b0b0c52783c481af035c080c41903fe082c9958347002a03ca06bc10101ae03cc11a81e90471040604d80d7af2218b403181010b4a08ea04dc0830469022e6ed8530809b18e432b80f301ae19d433b84c508b604ec22f93092cee0cfc04d8449084e04740268461126a18a40458531114a065457387670ed605e41e7831d028d022eb1f808b15ce0fc41e7404d898a112422f816f0a6258fc5738dff009a1dac1e7404dac7e2b9c026834c82df22940098ae6813703cc04d887901ae04ec9849677067e117c33b8675098a18fc31e86390c7610dc927816f2ec205d42988177080a05fc1f9812f02262b9c0ef85df0f122ed42ce417f8c724c24bb0863d02fe078c59481ad80ea59c20bfc707261105debb091e32ec61c1cbb08437003e0cd40978b39136a0b0415e82bb092a0dec41e87de82eb1174b29862902ee2b120b7c34d08b60f3c1278a7f051a004c477979715ce259c3f883390a6211741e391e32f6a2a9209dc67708b618e431d808303c2008c09b8437016207a41ef80a115ce19940ba876f161206dc358803f079e4dfc014876b0856025c18383cf08c615a40dd86410c7e0d34233824f2bd9035e31c80d70a62037624491f70401035e1d1809b10f203cc100848901ae19cc49684490662116c1bf842d03720f9c076824d06be0f3c3f885ef067e50dc0d8844b138e05bc49180dd051a0d3206bc48901e6026c43c8201074610b432b86390cf21314b3b8589249e16bc0bf834d07ce06b411683f5249e004c2d7875101da0f3c12780a305325e544a3813b0faa035c583876709c64d7c3969820853329f4126422da49e0d340098ae7101e59dc0bf85af021206e43a880ed079e093c051828d2a1e227c3b389d92e1506b62248331084a30041e74109802659dc5738681067d026e04d8201091204241d180f3045a19e426281ad01461a720d6cae70b8218e48fb8531085a195c31d85af2cee0cfc3408f4d101e0b6c4ec89db0fee230c451844903920f7c08a83790c0a18242648155282263d40d680d10086237a116c09b04021224079867301da08b2084c09b0b36080204dc09b010607840118ae70ede10dc09b867701e62a2cbb883df02e606dc3588109053105d609b81751515026e22f82cb067e026c00993068137117c33a84c50cee18fc31c8ae70bb20bbc2988449086e4c24116845d2ca65d848f186290136238a165c691261109fe120829e8407080c33e86831f9d09060a68b3a83a7074cbec422da49e0a620f4c06307ee08ea0f0d53f0105029e05380a30725075e15084ad0146311a0bec33b147903ee38c93f2805f004c07d85970b6a5d5c0be800f005e115c1fd838d140a511c1948fa9163a59f20e0c18f210d03ee07d8013005e077c22b83fb071a281470585910b6a18ec8e8832881f7004c017858103be05f422b83fb0082013c0238fa91c1618842c8863b2ad221e40e080fb06c1070600985b5045905f60be80130d2616742948ce682fb00bc0ef870702f7172c2c8402f805e38c4017869303d2167203fc4ad0b72028c61d402f80262da492781bf0026075c20186930c5250ac2bc85b50b020cf41c68a0500fe05ec0be8671161e19542ed86c30b7e00ba0bec0130b6a1604116417b853e00540ff8c4c80ff58fc006924f00fe498400981d70d2616d42c0833d07fe0e34502829f02f600542178431029a1b0cb49817d12764a440228b3b08f20a0a0bec5b50d86053414f817d3152097c3a68b5d06c105f6c548893155604d437b883102f905ee349862902f60e340098a050b0216d43c6800d2e9a509c194417b802616d41c68a0502f60974194417b80260e34502829f02f620ec41c8b3b009e0d820bdd63f001a493c03f9261037e004c0eb84030d2618a4a1585790b6a160419e83ff07fa28141c686a50caa62a4309817b04be12fc3b283610d860b2c168883f04fd05ee14f89df107e0d8402782d680ff06fc00981d708061a4c314942b0af216d42c0963f249e0cf4006838d140a0704714865503c216fc3098879112638640178013140a1d1c399817b108d00be14f822d086e2c3c038832d005e045489f824100fe5f22017d42713f600bc120907b023a) (q (ReplayFast.packedGroup 6 0x36a41988f4d0cd610b4340880f05ca27644ed82db1182227c48a82e3072a0d4c0e44137840a04da08bc5ff249e0f5c038824f06020c34aad868d07ce0f6495d8121044e10d419b81170cde0fac42487550e8e0bec246875f158e05ac930982d10c90faec0b972c87bf0294151437980e2089c6b48da9085a0de21ecd2bb0cde0484a22955b0d1a0f9c1ec8ac909421d543a3882b0da64e343be816b28a618a40da89fb02050f661f392bb0cde0484a22955b0d1a212442287550e8e1d3440286d3271a1df40b594530c5206c406893a7020505ae0b58165073a49842ce8adb0e0d0f5eafe824f81360c34abd924f01da093a0e4c0f703910436442810c87ab0cfc407853087a720fc7834391808a130c02d86c1040d01860308391137d0f2685a91550c06458a0a4c041020e01a40d2814502910f1e343866d0d56170cb8485f50e0620ec416822d15ea130ca278e3b04590f1633880632a8208ea1dfccaf077e60d464c43c38b62135c28943bf88d21404102820b17fe0b545c443b7a18242ec1a58faa876b10c47d243b1967a55021d2cbf9014a325a1d0c04502cd0d9e0f68366848b08141224397848a07e45fe4393987a07e45ff43838d0e187450c863b0d550dee02284c106df19b425341218c7a04821b3c20519310d965b6916a86c7124c065436189ca12921afc4e506c9008e27f802286b313f4011434b89ee008a1a4c4a300450d1e2d18022868713d4011433d89e6008a19dc4f100450ce62778022866b13b4011432f89d6008a191c4e900450c7627380228623133401143098996008a183c4f9004505b60b6918c828f00640a342b18e261c3a061c0c305610bbea8285e085db0f9c57142d7831a387a07dc05d01f50b3e3d8949885970c9c16741178032045a160cd130e190af63698572847f184c1ea4051809e130c9df85e7047e016443c8f07013607bc3cb894700ae513c29088510bda014442042b983de2602153c671284e01044eb42a58df2255214dc26b26c9078601185d3252217aa08ec86f0239008601081e08533198c335836e851b474c14f4251988607b464f4245992e07b461d4239840a07e4602416da182180c8d941379736310a09acfcf03424552079c01513c218940c240c78d0e04d203ec07d004502c6501829e815b026cb0680ad018e04dca93804d03f202c2063c063061208ea056c0c701e6031c100816d018e033c3b594cf015a029c188828d17f64d7c43c858b0fe20f7cbd140c7815a0f5c11c824509f6031c188828d17f65e5c43c87f12f460272122c3d708ae02b45d98736847310bc2a492f32f0222442d5423581a222f2056c8ff07be08d401180ad0472080406780d70d2a05b211cd1d709f608e406340ada4ea08d405380c1015a008c06780d70b46127c3b590150f964062056c235015a008c1598a2509f608e634a85a0815b008c05380c10d86154c2de80ad204508d601180a701820ea42a483d3046a08142d183cf07ae10bc8eb978124ea40543e985bc846b0f4c24f83be84674464075904e846308c45e8422f836a0a7a116c1b716760a7a0c9c47103261242107c10b021e05da0d7c5e5004d05de0d781768333094428d80228327064c0cc8fa0813f192c2e5809f0051081e03685750516138a101cb730d71046608c811b199507f60c392be83c3110c1d8845083bf1464101802283af1f8401c408b88922b9c045833e839b117405a8a5a82f30d840114175869a082c2a0416da49e0a42092c49f004503feb3b809a8163049415094b52a7e04dc1ef8063092e06dc9bf8473014202c421b846301fe14ac2a1822f060e0262092c3ef054e049409b8063092e078405984d2824b0fbc153846308d2080207fc2b90cca026a063c2b304660a6a011c023018e116407f96170d5d03fe0eb80c783be031c44981bb039a07fc07f40c782764cf42da83f925e604ec0519579047607341f2979908621ad433781752762031c20081552ab605b432b841b0f6a0c3407f81b9249e2a845698179010e0494227880f0d0206dc08a81c91182275447c891110d6344417684ba83cf09b45ab41df8146625419740a39126028a0ebc0232b6211620e6c023039a0fe400a95b2839b026c011983508b106b643c8b1880470fe4011838d0359008e0d684690476008c10280fe83773c1c14f41ad835a082c5ec41adab7e11a41fc8205035a03fc0318083093222d40e641ad841610420cac8451b3e21220bfc26f2ecd05e619195bf1b6d05de59b829e82431914355401b80361054228812109b1006e00d844d06e505d60eb84d082df40ec85890b7271242ca07fcc4d01fe30e4651839681ff11a40b783f9071a03fa0b7cc49072e05d443e8c4d02de313a0bac177189e05d41cb417788d203fc1cb83f90d1a47dc0b68421189a27f44478657048a09320bacc4d02df05bcb0e8c4882df17fc4444073a80e01ca0b6cd7302da357c29983f9002a30c40ff8bbf08ae22545f489f72bee51146698d6d1a7210a46b7416d88d2082c1028bbf18620b54299416789861cac2604147803e10dc2ee8e3d167104eec1a809a823b587404d41018ce2509c8e8974d00ce079a07cc489086e03e414f820b009a4c24a938141025e0404244820b009a549c097843703aa1ac40a09309035a2192080c04d03aa59e4c028865002650ca07cc4892612) (ReplayFast.packedGroup 6 0x4d4c09c945321565ecc2bb829f278a08ec1be806b02b63ad464040cb808a130c38191431276434402d907b06f60e842e3823b049e0a7c080808f120201ac66490ab21e6235c0ae946c818719c43448ee7037a15d41c8806d0caa3c9406180cb0ce206f412794270af614240d840c3a28a44a4825878d278a514c855824f292e06ac0ed911d077e0e240928c8f0c4a0b5205dc0c3209644a43388ee7037a09d4868803d01ba1e3405d826928a642ac2be8575289a09f41828eb5275629141d581db18f10376aa482d50197628ca1340bba09644cc02f827521a2084c3c6826901960a7cc5193c5200e09f404880bb2239032e338824f0c4220ccaa040c3a6fe3edc065804101860b54c6b40d7a25244f41fa833d0afe44da061d37f200e16c4061913681974dfca1340c3a25200dc29d80c321a21bcc1b0893912b20d7a061d12904ea096c89e98c321e637c48a040bba1e601a403690ab31ba44cc9cb871f11ca23ac44d893f02ae1352031c0dd00c502b60df86970b5e12e204cc1971f8d018ebc88063001e02640ff8414813302b4031c063171611740df801507a20264061829f06e214844f186970b5e19fc1fe80bb0c51030e031845d13c6018c1e8845d07fa569c34b91e3018603440a1896d007e2cea05dd2bd0b25018e031809a816b0c8c10f4063b062007e00f806301761144105844880c7089c031963f047602ec24480b508be131402687f70aaa37fc4af8767139a035c0e891d108720f3c0659437015e116a06bc0bb016a117c262822700c658fc11d855512be27346ff87670fee0134244845d003e623c06583b3064e1b74059879c81970f3ca1b845b0d2e073473940b5844e018c05d81bf0912082c14f87830cee148434b85af14d6260c05a84af0806126c0e8406380c6089c05d80cb249e05d41058313084613640938442819702ec1138063098a0cfc298845f114a032a05dc01f0106089c03180d70552020c0078205043203b41e780ad051e112c198924f084a0d3200fc227025e02b41138013028e04bc24483db02820fbc0078205009a089c0df86970a4216bc1f481c90caa080411e801f0216173405d8b0716b6282c95b423d8a421a5c0df88df10ca1c1c311801723f65ee4b69943c8403004411e87fd0b9d051e097814107de003c102804d0912089c0df80630d2e0e3429085af07d2051c32a81c98816100c5164147abd61fa411f810b29525c1c3969400828304bc24480ed044d04be11381c9028e03e40e4845f07b204bc0a08437009a075422e8ab12c7e0fc400b809528665d6a0a3c2270392082c14f91d30f06051c55880f880c7047411d967711160804031930888e7449c2369172844f089c98444718bd253ea234cac730b6060a233c08703b91196336808f1c72061a181c27b04d20c0a231d17d235a0c8c8c74347868e0a8a22cc2f503da0c6a22bc57b073908ce119911913f603dc805445587f6554a227cfc7229e0cbc8aa444d865e465a223d18123260cbc7ef444598f607b460e444187e61eca030c71d00c110fe8ba8fd1065e461a21dd843225510ae43c86a5157510a6868827b1f61107e64d81591ac9107618382ff08374a448d643a39e8a0c1c7aa43999fb60ce48c74377a35a463c19d8fda86e73f6c1abd17d069646b2187cfdb22fa0cbc8c742ff868645f217ecce30ed60a8a00dc2fd031a006c4478254823304641d442fd85fa12fc381805b320e30a403e8347134e3f5a17ec18d003616d412a4299a36a0c1c8d14221a30a468c1a18fe2843f42ec0cb914e843b06740c790b48257209411040ddae42026a007c13b0912080400783a901da026a007c13b001e14dc10080ad8d2e0372007c00f02760bf2007c3570276080404d82a1001e0dcc21d876302760e8c18a82ff0732124c20d400f827612241f3820101360a841d180ad083a0bfc1cc8013091e3d344ec89c90256003c0068087047a24943f882992e2904ae7a689d911e2107c10e873707f6101c663829905b61fc49d68377043e04ac493830f11be0284a24441d9106304c36f441b8026123a20cc32b01351056c1a840c882319bc95d440d81361adc14f43f990be027207fc54d26a502761fc809d110a06ea04ec0ff07f24c242a5888b013a07e4443845e81ff03fc1fc4401969a2f421ffc58f27be158207fc0ff27020a7c33789210b0a0e2a15ec31905790fe65f983f9111e108a1fcc29f1e0e108a1fbc29f23a64bda15ec3d114d20af412389ef309237dc3a3877287eb44f4894832322650fce1fd93b887e3117437289ff23c6191c48d43ef815a12221d9c20b091201345064021804214c41d9844887db17c473f43eb8b8e17da1ecc20b09120134a9343d780fa0d9a1cad06b207e180c8304393987a049461d437990964784152855c86cf04947e54353865e407219bc06d15190c3682b906106464192180d02705cb405c191901c85c757f404d8af904a3045c113424f80c608ea11cc23904a1089e10081c983f6020ca5a80ac82d70d9c1c94137a3660c8c8c14117822e56fc1274117849e0f5c186924f00e20e3411d811727220594aad89bb27021c1c1f38ada822f493c1eb824f060204dc92783d702d60f6c08b8879049e556c1808c4301ee0de20b5c24f07ae493c1808137049e045c43c955b07ae493c1608301188606e468e8d690586))) (q (ReplayFast.packedGroup 6 0x2b243be4007819e02bc125824906322c5421c8293102e03e4003810900c6486c6d1877327f1018e0078b15015e092406780f9000e042412380cb0872268c33880b901e6018cbc582592ffa003c06580b9025b029c14f4063801e192c3438671037a1d849f4813b12d204cc3a680ac800f092c18c86dd1c5a0e3c00780070d0e19c40318288821b18640564109801e1a1c06584390ce206f432a85250c2a1ac4b8b40f9801e1a1c1248319162a032c21c8671037a09a412d808f15ae5e2c0a280b90b964fa409983c3001d033e067809b001e1a1c0578249048e032c21c89a30ce21ac42e597fd0c3d03ce4d5800e819f003c08680b3801e032c05791d3053e268c12392fd01f208ea057c0f3021202bc053800f087219c40ea80b3025a032c34386ab015e04240798b3b04a6268c92f9335178a20cc067413b801e19c40de8e78825b474c00789a304a6032c0c28109015e0a7c096800f01960a7c4d1825325fa08ec1058e5e825b27ac7d541298afa37d2084c00f0ce24ad400785b1015e0422093c2f31be90426007831908720a4c33891d303aa393cab48109107e083c05686b10afa0df2084c00f0ce206f4ab48689107e10ac2ba80ac81e7003c065828c815f003c0658439037a1a2405783af162a0c64542810931ae023c182801900da1eac54682f302521cf40798127029e1f8c90785c50aee10aa094c275059e5e2a084ca31001d02be0078253019610e44d18671162a0424094975500d2041c04797172d122c042d884d7015e204409995012f1504a60078109162a032c6aa861501e504260078b15019619c40848b052569049e11b88548213003c4d182530196061411d829306322bac58a84390ce20424138827d150a2b5cbc580b9024e4f9c56486ff0322630cc6b4127801e0c14b6498d68213003c58a80cb04a60c640848a3131ad0426007823b1346032c0c283c90d1210e433881bd14f60c145468ac90f4a1eac3cf829f27ce0ae4bc5857704ea0b740b740f9841607cc64680b11942376c64240f3801e10e4acb40cf86320a1a05fc621017e08ec5be832f06c902c61088c9e815b145c0bc40a793d6072204dc8c9001d022e04184e302f1020e580800e80c720d4355404dad92003a010c00f0c8e06b402c401f84261bc432f94e8802748a40069468801f04ec009801f041608140588083001d007e0268205044e07a40074013813600844418879003e174419f8063025a0134009822680c7089c04d802111060cfc43c808b0106004e00780630a62026c00f801304763d344ec89c91bba1d9c056845b2ba61a72045c0630136220c43c80b10026022a010c0a7009a008410580b0809b026c21e801e8043029c058809b019e004c11d80630a620574b3b83d5067e04240268751003e00842248427066228ec7c98913122e1e244e4896b117e03cc1e783272eea1f743eb952308b61d9c3bb807d0cce21740d1860907661fc408a85bf135a17ea079c09b019e004c11d9677067e018c29880a70162112451d891712d6244c478802106623e4c3c4844b02ba0f54084869709120fb41a6989714fe18cc22d8b6f0c19033e98480a7844e029c04d801f0ea20f9c3f188491bda094403186df00261a5c3bf882b0d961cb44a38785064e283ca9184c307e9029e04d875107ce007c42487e31bda1634079824d1006020c11380632e5a0c9c36f87f104a2004c3bf882b0e5e1f5439682ed050a16bc04380a70182130c09380cf05225ebc15a40f381361d441f387e30d5a0f9c3a8832703cd02c620a80b10a96026c03183f90846110c22f887d01e6151c18a80f906c61142079c09b0162152c1fc842308be21f400f829f0ef202b2058c41503b24c2204bc1c5083204a405881d12a923edc04b801501e6189411d832b030a073416e88931f5d07361928047039903ce1958419025207140e88325016208ec7db80970866005443c955901e6076c78398a283b70b747d541d193c210620e6d8a331ae0cdc04741c981323eaa0e2ca31083104a614a8418812f025c09d40af8cea391a04bc07b2a92072405883c5038a025c23a81a7049e19c495a83c50d4621e4aa48129280e032c7db8433037a1adcb64967d00b2083204bc1c9016201ec1278671256a0f140e282e30d4621e47db9549008e032c2a79357280e10cc0de81b502d202bc04b96c900b210ac2bd8e1708ee07820e4d33d0b6201f20e2c24f07964e920c8c3bd01d60e52057d243290e260c0578107266a00a40b9824e82eb0a749c041479b3656fc26241419b362f2c0a081ff18790506ae884c481b303646214139824a01ce122839680bf01cc038805e825f0e8c702412785ca40c2076c3cd112610bc401833305ee212c137837481bb16142bf802e81af0e3414f40c383223fe205dc06908c901968b391530646455a02fc06500be19c434486ab11260b5202fc6710d1202ec02f86a88177035c02298d680cb144489480c322660c7489b80bb0542032c13e826904ea447487990d10e3e019401e86f32586235c8f892c529b24e5c26a90ab06fe17fc3c681010309032ea0381c48187144403680c30d9202ec98a40c380da513414f93c50202023cba6827d04d25c5c6e883fd07f64dec30c83a680bf017c03680c30d925d34464405fa27a16d482586891dce06f41fa913300b61c4402f80cb0f1a) (q (ReplayFast.packedGroup 6 0x70e1f392f682d3069c22b82d7053d014e3b38177073a115c0df81c3037a021497b81691c8a014a0bec83f05d220ec41a8e191c922904a9586ff0ba205f40bb877d27ce0e743ab81d7231a46cc84991b1235e438438b87e104261bc417e41d785e20cec8ca908d2326075c86e42f19fba3f7c7f08fb305e23e8217ec3550ff10bc638a82130dd20d542ea42e983320914c8342df82ea0b3c1c84039867a010c02090df234242448ba87e10bae00e2159d1a1233e441438e801e84bf076c0e88e38827310fc09c8fcb063a3f3a122c1d10419035e04f80cf01ae0c6a119c31b03ea0bf210bc32f1fb9081e08884be83a7081462e416b83b2092209cc43f06720d0c8b54121a2ba0c8c8a740d3818e0234043810902ce130471581a5049621e410b40c7871a00061c780cb0001024e0fd823880030e3c0008092816f070c16f409380be0b5411c805f811a076c19f828f2c1a028c11b832505660934130811100be15fc2be8092813f07b417a409381824b4c15184ad024a3fa481582f1200101ce88591af05e2419202fc08d2c1a4bcc19286c308b2118a000c27b011a1d4411b800101260e34084805f00e604940b5824b10720a4a049c093000209ec11b826904ea0e3c04683d30252027c14980b702d60d248c9818d0bae43748469281034a0fba05bc26904fa09ec040808702660f144ce8833005218840d2821f23a202541f9409384f609a413e838f012604a48aa409f905e20e4063409380021d343a381ef04f608dc3a8827d04ea0e3c0469155071a042402f8093013e104c10380a1827205aa04fc6c300e203041d49003223e14fc122409385421b0c06081d280c311b419a400184f608dc3a8826904fa09d41c7808d00f60634000882f10720ec4063824d034a15f42bf8129022208cc0308429209241e4878912f069e017602e93d480c311ac0758e4d1a39000613d838f000245bc896857f01d64172000c38f04f608dc3a8811d04fa000403083c5049a04441c682cf013e15fc049905f01d644c2049c09306b602c204fc1db049a18ec1c68121078a09ec11b826904fa021c30e914d21fa449c2ce916d08e605a406982e9088901860ed827b0ece02141c7808d010220cc05383d5010e01ec39a859f06b225144a7875102121b0c15185450142027c2bf916a80031d343a381ef04d209f413a838f011a020404385ff016e0514419800122a2453487c8ef90fc2018422b90ae816f09ec11b875104fa1d341c7884512d24c1405b974500e210ec89840b78afa161489380eb20a900060f781db0bfe051441980a70a4a00a40e183d50b92097c05b857d21b243f4000917087e3028c42443ef95ba42f2158c6eb05610fb684690890646424a1a8c3511a6d0ee6695831306690a4619191b4842f0a4414985c303b6185c54983b900b2085c0be43eb8b860f3219ed19f23620cf48c043e9a2b2453c1a18fc6871f0e3c0bc838d0512072411c43db82d60e4c0928244866b366c09282a282eb05d48ba916b066a45ea0bac175230e0c8c8cc4175863a0cf48c6400f82ea003a02fc05f001d03b6076800e87b314e400742338466003a1eac42b001d0f4e233800e817702ec00743c7878e003a1e2c3c5001d0e0e1c1800e87630ec400743cf87a6003a1b7c36f001d0dee1bd800e86f30de400743cda8fe003a1e1d369001d0ece52c800e875f104400741bb8376003a1d1c9e1001d0e865a9800e854f0a9c0074207840e003a1cbc90f001d0486090800e872b192400740c7818e003a1c8d325001d059e0b3800e871f4c54007417d82fa003a145c28b001d0406080800e871750a400743899632003a1becbbb001d0dd62d3800e86e30e2c00743638cf6003a1b0c661001d0d7e321800e81fb03f400741dd83ba003a16ac2d5001d0d36539800e867f384c00742098412003a19bc9ed001d0cce36c800e866327ec007432b961e003a193ca8d001d0096012800e860b376400742f39b16003a176c551001d0b8e95d800e856b28a400742a9942e003a14ec903001d0a5653a800e84bb097400742938aba003a148d709001d0a3eaa2800e851b517c0074289a67a003a143cf07001d099ea03800e84b757fc00742539f52003a128cfb7001d0936aa0800e849757940074249aa76003a11fd5d5001d08f6ab4800e846f56ec0074227a85e003a10fd427001d08669b9800e84234c84007420da56a003a100d2f9001d07a63c3800e83cf4d8c00741e1a4d2003a0edc687001d0766344800e83a319b400741cd8d16003a0e4c88f001d0716346800e835b16c400741a38b5a003a0cdc885001d05e6357800e82df1aac007415d8d52003a0a7c6a7001d0516352800e82771a8c00741338ce2003a088c66f001d0276735809c82131adc00740f99d36003a079c19b1fb5022e007864d0c7e191c20b86510115033e0ff82f4819716d400740b383e602c2057c00f00b221e436740a78aea4eea045c6ab2d9210aa031c6f50dfa211a003c007150a003a003c00f119202bc1258247000e033c03180a710561b4c56484390172022c12d89ae814f003c21c8671037a21343458111164d022e00780cb01720a7c12486b11346091c0c2824b087219c4053825904ce20c441a978b011604cc09883ea80c7003c0578247000e033c21c809b0172018c11b80fd0165018e007876113da) (ReplayFast.packedGroup 6 0x170c125941d0ef6069471a40b787ca06d40db8109016e0e841f89297021902de0da8173041a076c0e885c3016e2492106c63f0116083215fc0cb02f1033e36180cf20510ace22991da854b028c24383250a5a03042568f8e839f53bc15281ce82030404020878d31ae511a153c13324d50a4612f805a851704440b740c39fe6030c7c74229819608a2141c4ad205909668cb824585224612117c3eb0ef61e340564229839205e207ac0f51b510876084824500b504b606585750346004400698f709c604b436086cb320a104c3c0415985ba35fc0ac8cb2840f214c02841b3b1ae0c9a04ec09d02b602c20d0ce051eaa0d2c78c40f1901e21f46b1405181e2068402883392335014602880f1073246220d0c05101e20e647e940f180a20ddc02880f1061d067e0d1829e81e353bc7ed80f1205103ee124820702dd03e6152822c80af105404e405180a2015c24e837280af3f6c07d81d902de014407d872501f2127402b8f5910f220fc02c915f08ae068411740fb81f215fc83380e501f215fc02890670266032c24e805701d6160c7e08ac7018248a419281d102664c0414f838d014103e67ed80510686466a02bc1110346573a028cf590062015c07d811103b2068c29080f907b2012c8d686f90e4a2e0c02894cb14e20e741e7867f033e06cc20640fb806203ec02bcf6d1e461be402b40fb8062087411482591eb2085c49d857f0afa01e45b0801301e603ea12ccf590aea0a2c20d4229843a08a47ed4257836a20dc41f83b0845315fc0729058843b08747ed82ff22ed08767ed80311eb20874114828b252210748d2421d80620874114c013235903ee876906f238e44548e4909b01f647cc664421d8c7a00c47ac91ad25220a94190403180623f6a10bc02703b215d42f241eb834615d49ef828b252e05da079c1d90aea4d4a018c1eb00620c1c7ac8f5b2336085c2ba81a305164a5c07942179eb63d640ec857503462d849a980f381e64252018c3072336085c03c910d0afe068c2be9067053e24ec8db824f21c651ac47288d90062262c06f82a10ae1085e183919b1eb63d640ed821703a2170c2b5421784ae40a42bf80df20cd07ae39a835683af065c1b594d8826f04dc8ca41c381360634022808f31ae01a483590c7038609dc07591448387065c8b141a9834613020c8c07d1fc1061e0ce8197211a4d0485e417da3463f8c19c919682f707941514169818e05a40bd833b20ca0bac8d7417b9f2e0bac7ee4169a3220bac830414b83b607442e1812c827b12fc4aa84c302ee08b41e383d1030d04e67f191b50696461209ad191042e45fa096c3d502dd049e8c2844d1fc5042e18d81eb05e90346582974d00220a9a00fc1c9003d031e89e8fbf067644ca04dcfe123660cec8ca409384d64afa029c071065a0fd2024c12122a9010e2bf857b26c100ae85e90bb0646430200fc01f005604ec021804900a606fca23857907aa511c06883e7010e06c408588de810b1b0c13a827b0919014e04280498086014c01581450276007ca948e190d86028c0cd829f0126031c04d83d100925ad4500877d0dea4bdc506974d00321cf2063c0a30c4228640bd883325ee1cf4506409b83361b0c70c9529003e00ac0298043053e024c0a280a3047620ac97b8a0d06620b340c84093827618a4a2383fb080e117403398d701ba390441593c5047609dc1e4821d1619010e029801f1c32066c03480430352023c1e88011030e5d549279351005d010e00f80690d86028c021829f2e9a026c96092fe80c707fc1058c1c8087010c00f8053005604eca948e19033602140b291f71056018c3be8a01010e1c1a042c0a301261b0a021c01f0146010c3c686c303f65c3411c4043803e1e341e3806900a6386436180a303365d34047809b0086021471f80c72c4e09a442393552e5a493c97b40c7803e01a4ba6808f00861b0c0cd80a31c32014c04d8085062e00443e4848d10660b3c1fd802f074e5d52042c31926a200bc97b40538056051409d801f16c63864361876710f20164264857f00da04fc2ba80c70a4a2d0401c93df08ae06fc2078409010a5d5413b8261074d00e609d80a303c64bda015c01f068e3864029813f071e0a7c0158619106a45640cb90be8057007c029806d1c3204fc1c7808f278a0a7c1a38b63005600e441d9159033a4242015c347003e014c0368e19027e0e3c047804321be00ac37a883f107209a43be875705664562029c01f16c60b7a00fc3470d86014c116952b003e066437a883310720b3c3be8757045a54ac09c824507d20d7c0cc81d9041a29c4099838f167a052c954814d005608a470890df04c60aca00fc1450276014c116952b0d86028c43c8059024e007c0498e190d860a7c97b82d70656115c500855b0159007e029822d03361b0c70c95292a5604ec0a28127020e21e402c81bf249e115c9a880ad005e1bd4419883904761df422387570ec228041ea87070b9e00ac114813d053e113c09a81a106123ecc00f8fe0824f06d40964053aa52386436180a303361d9c43c8059107e0ba409d814502fa02b42bf805302d2078c0e182c705a20b4c15f8369010a096409383d10189070e41f82e9027638640be80ad0afe21e402c80a3028a1b0c029816903c6075c03c81c3141a0b3414141d78aea051409d80a310f2016426f85251682)))) (q (q (ReplayFast.packedGroup 6 0x10a01ac72508ad00ae0ef80cb0af208ec015805f2912159404b92a0805702b40ef854d0af214a4015829f011a250c02783e7045900ae065820b268a4b7422e80f480534acc38186550bca282a00bcf571c0e0cec79a400b9eaa3ccc19d8e048013000c0b5819f03520114027826b166d000e004800302ea032c0058017082a08c414f8401057a0fda00bc1750196017c127810680170024056800302ea032c005824f015a03ac07b830d0602068c05e400b882a08c40fe840124c60fda004c009015a06340c3804907da063c0158069011e0044359818707a20122004c0ad000604349e2806701d60c32002c1cd02dd000e0ba83f5015a02d411d82770092000c13680ad021a4f14035878d04ee0124002800b00124c9c15783232205002e85e8323217500268f88993015a09dc024878d000a04349e280170082032c00482e51512118c3718381015a04349e2806b22d60ac4881400991ca236449b88eb015a04349e28067061a01ac02a8091001245ac88190dd0dce00dc10a822500160d040ab887105560a7a004c09111ce22cc47288d9064643fc86d82150dd200d444d92c302be0a8406682e100a50016056810d278a019c186806b00aa43848c6917b2182442c10986f3007a263447288eb126e2364760822505420d0443885d1095214b414f98a302ae0c04048800a8007075c0ba80b5047602b41fa80cb000a424c8c6917b06220c2400490e1069e39b446b88db11ba47c445888bb04c2442c01d92ed131a4edc170813721820dfc03481fd049e021c001902700520594c2d98c5064d00a61708029031602549c0974700e500ee8c6944b2215002613680ac800b075c05a80ad07ea05d40d8819d22d607dc86e92b1069e235c46d88dd11b247c445888bb123e26540fd90bd00d20804881871303ba000c8cb82e52e9a093c722846302ea051409d8f33077618041bf8387232204dc393882d10da15dc41587090da60ae2001c03b0196071c0018123024a0014004824302c602aa100c3f504c202b20fdd1f1015a4c9c130910283ef02b413683f4833b0c8c0d881d702ea08ec05683f5019609b413090db033a43fc958837f070e0e1446b8137217647c4a2582e103fa021c0ee824503ee182c436974683ef02b40fe823510e9077623794c683af02b41fa8277030e01220d8d089064642320cec3230e220c4486d90ff0eb64eda05ac0ad07ea017c20a8277009202d40c3c19d07d902d61fa80ad00be09dc02484150f1a62ec0cb90c1016a061a0d5d08b064642720d2c111049905fe72f841e82e70954206415d8222076c0ae4171aef64f120b6c16d024104ae17b84530f1e098c095416d81960a8a0a8c879026b0764104412190f205e2089c2291c3104360d28080820701dc114818b04020774108933f0e0e506a06bd353252d02060848081011b017c114823904ce05c2040c109288e071431483fb010204cc0fd96788103511c05e808d00c208a402f81c51e5a18a400f838d04760204196826d0cb90206030801f07ce06c4a238067038a3cb4314979100be08a408180710102492cc8983bc810308a402f80710bfe0204419944d077902061f3805f04520a0449d8de500a60eb4423406180c2498c04040d380be02de1148238810308a402f83c50471018611e80b7010e023402f83c50c760744088805b00c20eb406980812f224e444328ac931ea0f9c250872304f609d406b4081814245aa030c179016e0204030928704350186046811103a2016c31c863b016e021c02f823b078a034c1b280a10c522194202811303560f2403083bd04f62122030c05f022207441148061232d034e088808d03a2016c31c80b700be08ec1e2822901a60d9419180a102da18a4a23874d04f609d41fd80bd077a385403840d387ce017c1e2822901a6041ebc8823881a708a4046811103a2016c05b805f078a5cac069872304f609d406b93910471035e088805f078a08a4415938d2a525d5c05e823905460b6408b84ad200d034e1e281b100be08ec184884b0fc60484122846f01a64e44a23892715922012069c3db2176075c87f40b781a609342648b3e80bf017c144409f8222057202fc1ad013e042402f409f846e09ec04f405f8452017c12780b701ae03be25682a281af0c9411b40b7813e035c2bf805f049e08dc05b81d901de0c0206bc09f00be093c11b80b707c2041c06b83ad07e1041e0ec809f01df0a3c02d40d7861a038418040b7864a030204fc23700be093c04f8109016e01340d683b30c7e19040e8819903be11f426d81b7036a041c0278ad302a2062c0fb85e2816f042404f80a307ca0fc442581b7036a38ac9ef80ac813f035c05b836d00be08a405183e5051208dc42281b7049e0e84a278127064a042406086c300a20f0404f831b2912161409a886105060a8a05bc23700be093c07780b708a65e441e581b7036a041c051882f04b6398c1da828d18061af418f990b0212017c12782290d8611642c140b781de017c127822901460f94417828d036e06d408383a1016e049c22395753182062c1d786c3040d03be144850d07ca042407c40d781ae141c14440d78e4a017c1ce80ee80bf017c11b80a3049a09ec088822907420e8caba86c301ae014205bc0a302fd017e05b80a325e60a24084810d07c2212c3a9805e821b034c26481db03a2) (q (ReplayFast.packedGroup 6 0x64009805d004a0744088814500b60962012c05d002600641ee827704e2032c012800300a60e0c031814916a100960c680cb008a023c0348d1d288e07d46404019831a032c009805d015a005c00c81d9007208fc031933f008604f200fd35302ed006e2ab8e328033004c02e8017015a063403180190276066c41a805503860aa4015859c803304d4031401380ba004c03c801b0afe0f9c1f18025003e068c14f81d90afa006443c8031006e05bc01cc13300c500de039860b069617f2018c01910f2004c02e81d907ba04fc1d686cd0d822104014c2491009006600983e700ba006c00f81a3053e0f4401b8b05002200a4359801880530f9c03693c500362c1413b8013003e076441d81450bf204b200fc01b03460f9c009829f003e07645b0887904910096009801b004a00a443c81d9034609245b040298036068c1f38025053e007e03e801316c207442e883e307ce0a7c00d857d0aea076449d80590a0a017416b8fe31fb23f7401480f3106a007c018875905e1009600983e7003601e402e81a302520a7c13b8025006f01f401d40258036004c03c83e707c604a413b81a3053e0cdc065802503a2021a012c87900ba006c009807907ce0f440948277034215f42ba81a303b215fc065802524c611849ef80772f5a49ec1858841021e0f34c4d4025853e061411d82dd076d00860df8037288d006e1f3810900ba006c0cc801316c20a7c012834700fa3f4200dc01307ce1414036813f2e9a50f413b81e105da38640bd401383b60f9c01c808d002609dc282827100da0d84ba68397278a0a9c0bc829f2e9a023c0e4801f068e08ac04485a88027023401c83dd07ce076c02e8199025e004c0278615003604cc0e8814c80372b540a74013802600e402e808d03b60f741f3809f025e06640ed811d053e059c010804b097e0bbc1658319068e4cfc6e385990656006c0334013807201740978199011a0f741f38095053e00840139505252e641c028806b068e07240098e5700ca05b2035c1992686076c86f901f1b8e0ab430882a700d500860e880212995025601c815c811b00e41af406b8232019e03e8f9e807300e41ca83e7034601ac1488067011607aa035c03900ce4f7c00c860f10620f9c0d1829f0aea137c06583e3023a076c14980870a124f14153930080cf00e40ed820900ce017401c884109ba068c1ee83e707c601ac0468703027902360d1829f0196047409c83eb010f05b41eb806080d7513c0a681a103a239443fd406780ba00e442083e70346137c1ee83e304ee09c4284826502524f1412f80cb01a2589c16c8071054605cc11140398afa15fc26f81a307ba0f9c1f18879106a20ec0a2801f00b201ac033827701a2641454b803880cf019c028406b95361d3a033c1db0aea14940d1829f0afa15fc26f80cb05ae2a5c0bb9447029a2d0411940658a7a030a030c2f91b9901761f3874d0ea20f441f1827d107e20dc030823b03b20a1c14f819100fa01747f1824902da01f425f8fcb06ce0ee407880fd1b9901860ed875107c620fc030816f02664c02030c83f034a0a7a02ec2791f7d010609f803c8033019c006c06102f2017400690c9031a019413b8019031a0104036974d031e41fc07b8ff68083063c0d5908e803301049e28b050032000c12f940e80cb0634030817900ba0034864806b00822c140cb806480d701ac8644061801a4324030806704fa01ae0cb81c080cf05e40068081033d0186006810d04fa09ec020817931ae032ca238487268d0176006806100ba08a48d18347001a011428281b280bb003402281a3005b05ac260400d801a004e0be822100260a647f140138026076c182814f02224a42009c287002500360068139011a3f8c8da802d034646d419d91971ece016410b8840805b3f8c19d91971ece01642bf872d034607ac836829f00ba138a006c00d0992049c0168a832e7e013c5c1877b0476019c41b91c4805b0034264812729de4324035823b00ce471441798cd238600b4875826f323900b67f1902f005a4a041c28523323901ae37c81db01f500ce02f8414801b00cc0069197250e068c046806a80673f8c8cb857f20da00cc91481a300ba01f414f405d878a2b1c06f902e80674324043857f20da3d9c0ed808d006620f44179165238a4e0c15b8b3d012a444c02e8341032902562bf8096806715fc8e18095238a63340199113012f098c07340339fc64614019857f0a150256403884501230f9c0cf408d80fa3f8a043c1a328d101ae12b829e80cf180c864405580860d3201ec03d000609f413d8226807b000c13a827b012608ec01e8055053e4bdc1de8231080210e405c8ad680ab00f4001829f10660a1a01ec093000609a413a827d0476015415a83ab00ce20cc417809d230a43ac8b291972226470c01e80e880cf0dfc1d590bd217642d485090a7105e00f49cb899f2189015611d800304d209d413d818502b242f485d90ab2142429c18e8309007a1bcc85f805511ca236424094dd1d82430c7fc82a10abe628a02ad44b272a0b8452a4049a17a3eac19790ba808706f42ac8253043e10dc07f851c807704e40a2813b1c0e068405680cb0afe15d42b28f9707aa03841078f8f0076017c16a8ac7018208e4162838d2f22493ca2398f72afe069c315403b8afe032c01b81e32542025c9a3403780ee) (ReplayFast.packedGroup 6 0x5e440e88111002e0594583810d009e00dc28a40198452074431d8111068e00140928019028a45d494b837b045900660e8811100750056021838b033606b400480a1230900361148015001608e4114802f001600546218229249e00c40178019021201341a38005047e002c33480a503fe0a7c00b838d2f22055411d82c1085a36a468e80f51ad20b6c3408bfb10ce1fc467189d913b6277446189151172009c08a822d00f60414064875d001a0b0a018c229005e04240058015016e045c31a8c42805f08a40848015040a07e4105829f005e045c602402f8452013408481f9040a006411f8015005e00c49278c04806308a40fc8205180a08a41028c250452082c14f838d04765e441028005186e199c2108bfb09260b6c1d484e1058500be114820518d100861148da8803308a408482a2802b076400a804d0032068c0f4401980220064080800b04524d1a00cc015005e07641148011053e01f400c9425001609240f4800516763f1c04c820b028604c47d593450f3a1c1c0109361146a0d1422e856500ea60141628fb91f660a140e78833032220e41c38351088d00be1148011053e06f410c80310aea15dc017800b26890056084804500220a7c0f983bf002a082c0a04045809a08a40088109053e01f41a682a3008a04041b34045801608a49a24043a7020dc42c2838a807700248c2400d8372003201cc3df01b100862bf8020806f040cbd6403383a20de2018c14b043100b60e88180805708a420640278cd60d72012c2290b5500763f284708037066c40d4019811602ba008c05f05a9003608f801c8017002c1d080048017076405182490742076401980a30412017c0088171029a5dec1ba81d90146002c02f925f001a0824143816d00fa0a92008c0a3002200cc59d827b090d004611483f10066028c00880090032007c00d948901ba0a2200fc3ad0005006e0ec80a30412017c95040198146002409c8199015a05b42bf948900fa0d9c0f983be80230764051828a8017028c02f81bb03b2028c0058825108a0fc4c5c87511c0200440e883890ff6170c15480a7050e15f436189b280230044051800b104a0fc413d8269056500460ec805f01460824005812b0481002e05182870146004415f800a80230764051820931720302005c0a33172076400880190066028c10486c30016042c814400b973208ec00584ad02d900460ec803308a6028c104805f291200441be8375090608a413f8431121203bc0674019803e028c14381e7035a0bcc041802707860a7431f802500364f9c00c402580be24340f38453056a028ca2698b9004a55bc3f182c9267e122a013c0a300be01bc0c198c51b0a007c18f8b6b0eaa091cc12956e80330764051820900be11a400c826b0066006c71084c703ca05b200fc05f0126007a012c31f048e110200fc03300322cea00dc45301461d3442583f10e060e7c0568199035a4af200cc1d900be09ac0518209053603b49544017810206d2009c2290545003e02f822903120cb403883c50182401a005c15b219100260029291004e212a002c05d002600140ef821d02e900161f3800500160024007829525ed003e004800b0026017400780052912028caa581a3015a032c14f801f02160dda004c01300ba003c0568009014609442ac804b00590026009805d001e005c05680190036010c0ed813b001100660078005004a493c00c402580ba004c67580ac8033004c02e800f015a002c00f8005000e006414f401f8196076450094808033032c11983768017004c02e800f002e002c056800500320f7400381a3315a07642bc80d7043d006e0e28042803300141f180db25ed003e002801300ba0f9c1ee83d1001e0064c6b804526f60e0c001401980ba004c00283e704ee0f8c1ee8265001e09c41f980190a1e5e2c97b82530ab2628a00cc3e704ee0174009800307ea0c3400c808f00d20e0a00cc03f01c60c02007c0cb052a040406a98d7278a01141f68003045e05ca002c01300ba001400783e72d6a635c06e80450005004605183ae801f068c02e8013000a0f9c00781c5002e002c056857901ae004c02e80ad0016005c00283e7001e07142bc81af0032004426085c706dd006602e8013000a032c1f3800f0b0a0dc406e8579038a002c0568019097e1b142e783d5108200ac1cd8176803302b438384bd0279003e00b800b015a642cc6281d9034615e426081d129964d4cb308176800b068c065801907ce004c02e80ad03b2001400d832d07ba0f4400f800f004900ae99f802f15910096a23813d27020d1496e8703267e101cbab85630be6196a007c01300ba005c00580ad026609740079447146a20d41a68b51163a026c0159352803f032c1968017001602b497b813308722d3c91e84c30d8a08fc5a881d50576031200dc0a329120824950400587c6032c02e8005002600640b48577018e0764056893b002e002c03883d105de080c00f4019800a032c009805d07ce09c413b83e307ba0f441328eb503b2068c14f8577058602a400c804500b60a44c87808f017608ec381933f2cd2213416e935314a1006600183f5061a08bc18982e7066a43fa002c09107c6032c02e801904e209dc1e88025007200c428780050ab2006c1398cc2800b063402288790522130c3818841000a2b22018c879002601741268002804b))) (q (ReplayFast.packedGroup 5 0xb4019400390f205ac0058879003a0a1c12e80090006007c0b6803900ba049480b802105c6511c9ef9756804321e414380090016001419892f500c2011c0db8054803f000c43c82870012002c00e816d00ba04948bf918310c20082001c879050e0024005801d00a2001412e80030e6a05b401c805d024a45d42c29057003e21143f881cb128a0394011401f8b0a493c96e845d00bd000e00e8005000621243f1872d27be163ca2e882a803b0014143811d06e23b9440a87a707fe1d346f680090005005e033800c8003003443c83b30086003443c8287000a005c424874d0002643c07c4001801a010c00080078022034a000c00510f2005c424874d0e8e07bc0008845050e002c14f817905ae001c2ba857d066601840e8802d006a009c00e8192800f21e4143829f0002005c0058005017e018c02d400190f2005c002884904f6005c43c80490016014c00f8029000a21243a3827505f60b64000804b0872001c70d803a80030a1c09a8e03308e02f4294802f09920004a26402990f2005c0248005108a21243a682870226015c01b804f03e20a5c181803f086a00a201fc879050e09ec3a68037052e013c005805300b23904025804500220cc4582802e803f21e40248005108a2124143800b07f61024205801f00d6044c02b81f100b200fc02581330022009c4bc98d70ac5012e0f6804a80d721e4002884904ea09ec22a4049800a2124143962b0666007e13a83fb080e0b3c711401790f20a1c0a88017009201b408e8337102a0eb400f874d0dae0d8c3d3852702a60fec017978900b1012600280091bda643a00bc879050e005c0b58008802f054443c82870016005c056874d02da01bc08e82b5066e205436b87a70476149c01788752f1201ac1d280a5185e0584024406f82a201b6005804b03da014a035cf8f06a6405a00bc151002d01a60bf8faa8087003443c8043026a01a200bc06727be0014005801725ed01a6069800b25ed010e006804300c9019e0d6812080cb002c43c825d040a012a00cc0130ed60062012c3150049018e08e82b5030900a60ec802880c308a404340418452010202fc2292e8d0176114806080b708a4059403d845200f202cc2290109015e114952880ab08a402b4053845202c2028c229068d00e61148038809f08a49f3404d84520f02025c22901b101160ec8e66807708a43d7403784521df2018c2290d8500be0ec859c804f076432a40198452338a00ac229065900360058229001a074409981110472009c0178015003100be114813302220ca2013c22903a204cc0e98d9a803308a41c68111054600640d68027160e043491d402787ce) (q (ReplayFast.packedGroup 3 0x3efa001c8790766002c43c82870012000c0088013018201fc0a38125202d000e43c82870012002c001829f00fa0014060807f202e3e3c1c981711fe6046c0a34005853e01f40058879001209740028019056a018c0344005800a010401e872d1d89000e43c82870016000c00b813500fd0066005887900120182001c8790766002c08e828700060a7c00498a300c1005e43c83b30016051c1438009202e04940b640038016047443c83b3050e0024008807f0182004c018805d024a006480c4001801a21e4143800b008600040df825d002e0074001838d003e00240a0829f02da00e403081251c06405a00fc005050e) (ReplayFast.packedGroup 2 0x1a21e40b58001001a21e4002801100060024256800b00ca001a005c287001d002643c828702d90016002800310f20a1c005803102da01740338009024a45f443e804c800b000c01588790016047419b8025002a0ecc08e801b050e002403e801d0082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40015 : (runProg 6 (evenMask 217) (s40015,get4 s40015 0) p40015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h62 h80 h84 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s40015 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z2987 124),Z6961,(R u1 Z3 1)⟩,⟨(R u16 Z789 16),Z4083,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1487 93),Z5067,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2206,Z6000,Z2206,Z2206⟩⟩,⟨⟨(R u84 Z175 84),(R u62 Z3280 62),Z7240,(R u84 Z175 84)⟩,⟨(R u84 Z1037 84),(R Z4240 u56 56),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1654,(R Z5231 u56 56),Z1654,Z1654⟩,⟨(R u45 Z2394 45),Z6248,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z372 8),Z3546,Z7596,(R u8 Z372 8)⟩,⟨Z1195,Z4528,Z1195,Z1195⟩,⟨Z1845,(R Z5505 u56 56),Z1845,Z1845⟩,⟨(R u113 Z2555 113),(R (R Z6505 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z559,Z3761,(R (R Z7751 u44 44) u108 108),Z559⟩,⟨Z1362,Z4925,Z1362,Z1362⟩,⟨(R u103 Z2011 103),(R Z5698 u56 56),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2783,Z6704,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3033 124),Z7010,(R u65 Z29 65)⟩,⟨(R Z905 u20 20),Z4124,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5109,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2239 u108 108),Z6052,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z247,Z3328,(R (R Z7313 u44 44) u108 108),Z247⟩,⟨Z1095,(R Z4354 u56 56),Z1095,Z1095⟩,⟨Z1725,Z5267,Z1725,Z1725⟩,⟨(R Z2456 u44 44),(R (R Z6376 u44 44) u108 108),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z478,Z3587,Z7640,Z478⟩,⟨(R u84 Z1234 84),Z4571,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5546,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2602 113),Z6550,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3811,(R (R Z7801 u44 44) u108 108),(R u16 Z582 16)⟩,⟨Z1404,Z4965,Z1404,Z1404⟩,⟨Z2041,(R Z5739 u56 56),Z2041,Z2041⟩,⟨(R u103 Z2827 103),(R (R Z6757 u44 44) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 (R Z3099 u108 108) 124),(R (R Z7088 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R Z958 u20 20),Z4170,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1555 29),Z5143,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2317 109),Z6090,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3451,(R (R Z7377 u44 44) u108 108),(R Z297 u72 72)⟩,⟨Z1131,Z4422,Z1131,Z1131⟩,⟨Z1760,Z5426,Z1760,Z1760⟩,⟨(R u113 Z2506 113),Z6418,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z502,Z3651,(R (R Z7669 u44 44) u108 108),Z502⟩,⟨Z1307,Z4655,Z1307,Z1307⟩,⟨Z1945,Z5602,Z1945,Z1945⟩,⟨(R u124 Z2659 124),Z6597,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3861,(R (R Z7829 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1440,Z4997,Z1440,Z1440⟩,⟨(R u45 Z2084 45),(R Z5807 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2876,Z6824,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3216,(R (R Z7138 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R u84 Z1021 84),Z4206,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1593 93),(R Z5179 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2334 45),Z6148,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3496,(R (R Z7546 u44 44) u108 108),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1148,Z4472,Z1148,Z1148⟩,⟨(R u103 Z1810 103),Z5459,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2522,Z6462,Z2522,Z2522⟩⟩,⟨⟨Z531,Z3712,(R (R Z7714 u44 44) u108 108),Z531⟩,⟨Z1342,(R Z4718 u56 56),Z1342,Z1342⟩,⟨Z1967,Z5654,Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z771 u80 80),Z3886,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u84 Z1456 84),(R Z5025 u56 56),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2161,Z5958,Z2161,Z2161⟩,⟨(R u49 Z2895 49),(R (R Z6867 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3011,Z6981,(R u1 Z12 1)⟩,⟨(R u16 Z793 16),Z4096,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1491 93),Z5089,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2212 u44 44),Z6008,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z182,Z3298,(R (R Z7250 u44 44) u108 108),Z182⟩,⟨(R u84 Z1041 84),Z4314,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1658 u80 80),Z5242,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6268 u44 44) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3564,Z7611,(R u65 Z440 65)⟩,⟨Z1199,Z4534,Z1199,Z1199⟩,⟨Z1851,Z5521,Z1851,Z1851⟩,⟨Z2574,Z6528,Z2574,Z2574⟩⟩,⟨⟨Z563,Z3767,Z7771,Z563⟩,⟨Z1370,Z4930,Z1370,Z1370⟩,⟨(R u103 Z2016 103),(R Z5713 u56 56),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,Z6719,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3042,(R (R Z7017 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z921 84),Z4136,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1508 29),Z5118,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2299 45),Z6062,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z267,Z3351,Z7332,Z267⟩,⟨Z1111,Z4368,Z1111,Z1111⟩,⟨Z1737,(R Z5281 u56 56),Z1737,Z1737⟩,⟨(R (R Z2483 u80 80) u108 108),Z6386,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z486,Z3595,(R (R Z7645 u44 44) u108 108),Z486⟩,⟨Z1242,Z4595,Z1242,Z1242⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5567,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2613 113),Z6564,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z599,Z3820,Z7808,Z599⟩,⟨Z1409,Z4974,Z1409,Z1409⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z5749 u56 56),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2831,Z6770,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 (R Z3103 u108 108) 124),Z7108,(R u65 Z67 65)⟩,⟨(R u84 Z968 84),(R Z4175 u56 56),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1565 29),Z5151,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2321 109),Z6098,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3456,(R (R Z7382 u44 44) u108 108),(R u8 Z303 8)⟩,⟨Z1135,Z4430,Z1135,Z1135⟩,⟨Z1765,Z5434,Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z6428,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z506,Z3665,Z7673,Z506⟩,⟨Z1315,Z4671,Z1315,Z1315⟩,⟨Z1949,(R Z5613 u56 56),Z1949,Z1949⟩,⟨(R u124 Z2665 124),Z6606,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z696,Z3874,Z7834,Z696⟩,⟨(R u84 Z1444 84),Z5003,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2121 109),(R Z5843 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2881,Z6834,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3235 u61 61),(R (R Z7154 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u84 Z1025 84),Z4212,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1606,(R Z5189 u56 56),Z1606,Z1606⟩,⟨(R u45 Z2338 45),Z6156,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z360 8),Z3503,(R (R Z7550 u44 44) u108 108),(R u8 Z360 8)⟩,⟨Z1155,Z4495,Z1155,Z1155⟩,⟨Z1821,(R Z5469 u56 56),Z1821,Z1821⟩,⟨(R u49 Z2526 49),Z6472,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z542,Z3718,Z7733,Z542⟩,⟨Z1347,Z4906,Z1347,Z1347⟩,⟨Z1971,(R Z5659 u56 56),Z1971,Z1971⟩,⟨(R u62 Z2743 62),(R (R Z6652 u44 44) u108 108),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z776,Z4052,Z776,Z776⟩,⟨(R u29 Z1469 29),Z5041,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2172,Z5968,Z2172,Z2172⟩,⟨(R u113 Z2933 113),(R (R Z6894 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3021 u60 60),Z6986,(R u65 Z21 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4104,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1495 93),Z5095,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2230,Z6024,Z2230,Z2230⟩⟩,⟨⟨(R u1 Z195 1),(R u124 Z3308 124),(R (R Z7265 u44 44) u108 108),(R u1 Z195 1)⟩,⟨(R u29 Z1057 29),Z4328,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5253,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2420 109),Z6288,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z452 65),Z3572,(R (R Z7615 u44 44) u108 108),(R u65 Z452 65)⟩,⟨(R u8 Z1204 8),(R Z4539 u56 56),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1860,(R Z5528 u56 56),Z1860,Z1860⟩,⟨(R u49 Z2578 49),Z6537,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z567,Z3774,(R (R Z7778 u44 44) u108 108),Z567⟩,⟨Z1380,Z4936,Z1380,Z1380⟩,⟨(R u103 Z2023 103),Z5720,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2816 103),Z6726,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3082 124),Z7026,(R u1 Z38 1)⟩,⟨(R u84 Z925 84),Z4146,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1528 93),Z5128,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2306 45),(R (R Z6074 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z283,Z3375,Z7344,Z283⟩,⟨Z1117,Z4384,Z1117,Z1117⟩,⟨Z1752,Z5298,Z1752,Z1752⟩,⟨(R (R Z2487 u80 80) u108 108),Z6397,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z492,Z3615,Z7651,Z492⟩,⟨(R u29 Z1255 29),Z4604,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1927,(R Z5573 u56 56),Z1927,Z1927⟩,⟨(R u113 Z2617 113),(R (R Z6573 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3825,(R (R Z7820 u44 44) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1414,Z4982,Z1414,Z1414⟩,⟨(R u103 Z2061 103),Z5774,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2867,Z6796,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 (R u93 Z3151 93) 109),Z7120,(R u65 Z71 65)⟩,⟨Z979,Z4194,Z979,Z979⟩,⟨(R u29 Z1569 29),Z5158,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2325 109),Z6120,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3463,(R (R Z7505 u44 44) u108 108),(R u103 Z341 103)⟩,⟨Z1139,Z4451,Z1139,Z1139⟩,⟨(R Z1788 u39 39),Z5443,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2514 113),Z6436,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z510,Z3674,Z7695,Z510⟩,⟨Z1322,(R Z4679 u56 56),Z1322,Z1322⟩,⟨Z1956,(R Z5621 u56 56),Z1956,Z1956⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6624,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R Z719 u80 80),Z3878,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5008 u56 56),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2136,Z5856,Z2136,Z2136⟩,⟨Z2885,(R (R Z6856 u44 44) u108 108),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3259,Z7177,(R u65 Z126 65)⟩,⟨(R u84 Z1029 84),Z4228,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u16 Z1626 16),Z5215,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2359 109),Z6188,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3528,Z7568,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1167,Z4514,Z1167,Z1167⟩,⟨Z1828,(R Z5477 u56 56),Z1828,Z1828⟩,⟨(R u49 Z2531 49),Z6480,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z546,Z3724,Z7739,Z546⟩,⟨Z1353,Z4912,Z1353,Z1353⟩,⟨Z1975,Z5667,Z1975,Z1975⟩,⟨Z2764,Z6664,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z781 16),Z4063,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1474 29),Z5050,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2182,Z5982,Z2182,Z2182⟩,⟨Z2946,Z6909,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3029 124),Z6996,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4119,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1499 93),Z5102,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2235,Z6036,Z2235,Z2235⟩⟩,⟨⟨(R u65 Z227 65),Z3318,(R (R Z7277 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z4347,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5261,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2424 109),Z6354,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z471,Z3579,Z7633,Z471⟩,⟨(R u84 Z1228 84),Z4552,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1869 u108 108),Z5536,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2588 49),(R (R Z6542 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z573,Z3797,(R (R Z7797 u44 44) u108 108),Z573⟩,⟨Z1386,Z4959,Z1386,Z1386⟩,⟨(R u103 Z2027 103),Z5733,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2820,Z6743,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3089 124),Z7042,(R u1 Z43 1)⟩,⟨Z936,Z4155,Z936,Z936⟩,⟨(R u93 Z1534 93),Z5138,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2313 109),Z6082,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z293,Z3395,Z7348,Z293⟩,⟨Z1122,(R Z4406 u56 56),Z1122,Z1122⟩,⟨Z1756,(R Z5309 u56 56),Z1756,Z1756⟩,⟨(R u49 Z2494 49),Z6408,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z498,Z3635,Z7662,Z498⟩,⟨(R u93 Z1292 93),Z4619,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1936,Z5588,Z1936,Z1936⟩,⟨(R (R Z2651 u20 20) u56 56),Z6582,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3850,(R (R Z7824 u44 44) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z4987 u56 56),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2070,(R Z5798 u56 56),Z2070,Z2070⟩,⟨Z2871,(R (R Z6811 u44 44) u108 108),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u62 (R Z3181 u61 61) 62),Z7132,(R u1 Z91 1)⟩,⟨(R u84 Z1017 84),Z4200,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1583 93),Z5164,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2330 45),Z6132,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3489,Z7522,(R u103 Z345 103)⟩,⟨Z1144,Z4467,Z1144,Z1144⟩,⟨(R u103 Z1797 103),(R Z5450 u56 56),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2518 113),Z6449,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z518,Z3691,(R (R Z7705 u44 44) u108 108),Z518⟩,⟨Z1330,(R Z4695 u56 56),Z1330,Z1330⟩,⟨Z1963,(R Z5643 u56 56),Z1963,Z1963⟩,⟨(R u49 Z2682 49),(R (R Z6634 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z724,Z3882,Z724,Z724⟩,⟨(R u124 Z1452 124),(R Z5017 u56 56),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2157 u44 44),Z5938,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2889,(R (R Z6863 u44 44) u108 108),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3264,Z7228,(R u65 Z130 65)⟩,⟨(R u84 Z1033 84),Z4235,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1643,Z5223,Z1643,Z1643⟩,⟨(R Z2381 u126 126),Z6210,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3536,Z7578,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1186,Z4519,Z1186,Z1186⟩,⟨Z1837,Z5494,Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z6494,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z551,Z3738,Z7747,Z551⟩,⟨Z1357,(R Z4917 u56 56),Z1357,Z1357⟩,⟨(R u103 Z2007 103),Z5688,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2776,Z6680,Z2776,Z2776⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4076,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5062,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2186 u108 108),Z5992,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2970 u60 60),(R (R Z6925 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z2988 124),Z6971,(R u1 Z5 1)⟩,⟨(R u16 Z790 16),Z4087,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1488 93),Z5068,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2209,(R (R Z6001 u44 44) u108 108),Z2209,Z2209⟩⟩,⟨⟨Z176,(R u124 Z3295 124),(R (R Z7241 u44 44) u108 108),Z176⟩,⟨(R u84 Z1038 84),Z4250,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1655 u80 80),Z5234,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2395 45),Z6256,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3547,(R (R Z7598 u44 44) u108 108),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1196,Z4530,Z1196,Z1196⟩,⟨Z1847,Z5510,Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R (R Z6508 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z560,Z3762,(R (R Z7752 u44 44) u108 108),Z560⟩,⟨Z1363,Z4926,Z1363,Z1363⟩,⟨(R u103 Z2012 103),Z5701,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2784 u126 126),Z6705,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3034 124),Z7011,(R u65 Z30 65)⟩,⟨(R Z906 u20 20),Z4130,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1505 29),Z5110,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2240 u108 108),Z6054,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u8 Z261 8),Z3333,Z7320,(R u8 Z261 8)⟩,⟨Z1102,(R Z4355 u56 56),Z1102,Z1102⟩,⟨Z1727,Z5272,Z1727,Z1727⟩,⟨Z2469,Z6378,Z2469,Z2469⟩⟩,⟨⟨Z480,Z3589,Z7641,Z480⟩,⟨Z1236,Z4572,Z1236,Z1236⟩,⟨(R u109 Z1905 109),(R Z5547 u56 56),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),Z6552,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z589 u44 44),Z3813,(R (R Z7802 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1406,Z4966,Z1406,Z1406⟩,⟨(R u8 Z2043 8),Z5742,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2828,Z6759,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3100 124),Z7097,(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z4171,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1556 29),(R Z5144 u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2318 109),Z6092,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z298,Z3452,(R (R Z7378 u44 44) u108 108),Z298⟩,⟨Z1132,Z4426,Z1132,Z1132⟩,⟨Z1761,(R Z5427 u56 56),Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z6420,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z503,Z3652,(R (R Z7670 u44 44) u108 108),Z503⟩,⟨Z1309,(R Z4658 u56 56),Z1309,Z1309⟩,⟨Z1946,Z5603,Z1946,Z1946⟩,⟨Z2660,(R (R Z6601 u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3866,(R (R Z7831 u44 44) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1441 84),(R Z4998 u56 56),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2110 109),Z5810,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,Z6828,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3232 u61 61),Z7151,(R u1 Z103 1)⟩,⟨(R u84 Z1022 84),Z4207,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u93 Z1594 93),Z5182,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6150,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u8 Z356 8),Z3498,(R (R Z7547 u44 44) u108 108),(R u8 Z356 8)⟩,⟨Z1149,Z4476,Z1149,Z1149⟩,⟨Z1815,(R Z5460 u56 56),Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z6464,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z536,Z3713,(R (R Z7716 u44 44) u108 108),Z536⟩,⟨Z1343,(R Z4719 u56 56),Z1343,Z1343⟩,⟨Z1968,Z5656,Z1968,Z1968⟩,⟨(R u113 Z2720 113),(R (R Z6645 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z772 u80 80),Z3902,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5036,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R Z2162 u44 44),Z5960,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2921 113),(R (R Z6868 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3012,Z6982,(R u1 Z18 1)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4099,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1492 93),Z5091,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2213 u44 44),Z6010,(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨(R u84 Z183 84),Z3299,Z7256,(R u84 Z183 84)⟩,⟨Z1042,Z4316,Z1042,Z1042⟩,⟨Z1659,(R Z5243 u56 56),Z1659,Z1659⟩,⟨(R u109 Z2411 109),Z6272,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3566,(R (R Z7612 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1200,Z4535,Z1200,Z1200⟩,⟨Z1854,Z5522,Z1854,Z1854⟩,⟨Z2575,Z6533,Z2575,Z2575⟩⟩,⟨⟨Z564,Z3769,Z7775,Z564⟩,⟨Z1374,Z4931,Z1374,Z1374⟩,⟨(R u103 Z2019 103),Z5716,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2802,Z6720,Z2802,Z2802⟩⟩⟩,⟨⟨⟨Z35,Z3051,(R (R Z7018 u44 44) u108 108),Z35⟩,⟨(R u84 Z922 84),Z4142,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5122,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2301 45),Z6066,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z272,Z3355,(R (R Z7336 u44 44) u108 108),Z272⟩,⟨Z1113,Z4376,Z1113,Z1113⟩,⟨Z1749,Z5284,Z1749,Z1749⟩,⟨(R (R Z2484 u80 80) u108 108),Z6388,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z488,Z3596,Z7647,Z488⟩,⟨(R u84 Z1245 84),Z4599,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z1917 109),(R Z5568 u56 56),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2614 113),Z6568,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z605,Z3821,Z7811,Z605⟩,⟨Z1410,(R Z4975 u56 56),Z1410,Z1410⟩,⟨(R u103 Z2057 103),(R Z5757 u56 56),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2832 103),(R (R Z6772 u44 44) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 (R Z3104 u108 108) 124),(R (R Z7111 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z969 84),(R Z4176 u56 56),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1566 29),Z5152,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2322 109),Z6114,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3458,Z7396,(R u8 Z308 8)⟩,⟨Z1136,Z4435,Z1136,Z1136⟩,⟨Z1773,Z5436,Z1773,Z1773⟩,⟨(R u113 Z2511 113),Z6430,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z507,Z3670,Z7687,Z507⟩,⟨Z1316,Z4674,Z1316,Z1316⟩,⟨Z1950,Z5616,Z1950,Z1950⟩,⟨(R u124 Z2668 124),Z6608,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z714,Z3875,Z714,Z714⟩,⟨Z1445,Z5005,Z1445,Z1445⟩,⟨(R u109 Z2122 109),Z5846,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2882,(R (R Z6841 u44 44) u108 108),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3237 u61 61),(R (R Z7156 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u84 Z1026 84),Z4218,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u16 Z1623 16),Z5208,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6164,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3505,(R (R Z7551 u44 44) u108 108),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1158,(R Z4498 u56 56),Z1158,Z1158⟩,⟨Z1822,Z5472,Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6474,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z543,Z3719,(R (R Z7734 u44 44) u108 108),Z543⟩,⟨Z1348,Z4908,Z1348,Z1348⟩,⟨Z1972,Z5662,Z1972,Z1972⟩,⟨(R u62 Z2754 62),Z6654,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u16 Z778 16),Z4054,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1470 29),Z5042,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2179,Z5974,Z2179,Z2179⟩,⟨(R u113 Z2934 113),Z6896,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3023 u60 60),Z6987,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4106 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),Z5096,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2231,Z6028,Z2231,Z2231⟩⟩,⟨⟨(R u1 Z201 1),(R u124 Z3309 124),(R (R Z7272 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R u93 Z1070 93),Z4332,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5254 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),Z6290,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z455,Z3574,(R (R Z7617 u44 44) u108 108),Z455⟩,⟨(R u8 Z1209 8),(R Z4540 u56 56),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1865 u108 108),Z5531,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2579 49),Z6538,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z568,Z3793,(R (R Z7779 u44 44) u108 108),Z568⟩,⟨Z1381,Z4955,Z1381,Z1381⟩,⟨(R u103 Z2024 103),(R Z5721 u56 56),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2817,Z6730,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3083 124),Z7030,(R u1 Z39 1)⟩,⟨Z926,Z4147,Z926,Z926⟩,⟨(R u93 Z1529 93),Z5129,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2308 45),(R (R Z6076 u44 44) u108 108),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z290,Z3385,Z7345,Z290⟩,⟨Z1118,Z4388,Z1118,Z1118⟩,⟨Z1753,(R Z5299 u56 56),Z1753,Z1753⟩,⟨(R u49 Z2490 49),Z6400,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z495,Z3619,(R (R Z7653 u44 44) u108 108),Z495⟩,⟨(R u93 Z1281 93),(R Z4606 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1930,(R Z5577 u56 56),Z1930,Z1930⟩,⟨Z2626,(R (R Z6574 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R Z615 u108 108),Z3830,(R (R Z7821 u44 44) u108 108),(R Z615 u108 108)⟩,⟨Z1416,Z4984,Z1416,Z1416⟩,⟨(R u103 Z2062 103),(R Z5779 u56 56),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2868,(R (R Z6799 u44 44) u108 108),Z2868,Z2868⟩⟩⟩,⟨⟨⟨Z87,(R u62 Z3169 62),(R (R Z7121 u44 44) u108 108),Z87⟩,⟨Z980,Z4195,Z980,Z980⟩,⟨(R u93 Z1580 93),Z5159,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2326 109),Z6122,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3464,Z7511,(R u103 Z342 103)⟩,⟨Z1140,(R Z4454 u56 56),Z1140,Z1140⟩,⟨Z1789,Z5444,Z1789,Z1789⟩,⟨(R u113 Z2515 113),Z6440,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z511,Z3675,Z7696,Z511⟩,⟨Z1323,(R Z4680 u56 56),Z1323,Z1323⟩,⟨Z1957,Z5633,Z1957,Z1957⟩,⟨(R u84 Z2673 84),(R (R Z6629 u44 44) u108 108),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z720 u80 80),Z3879,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 Z1449 124),Z5011,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2144,(R Z5859 u56 56),Z2144,Z2144⟩,⟨Z2886,Z6858,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3260,(R (R Z7181 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u84 Z1030 84),Z4231,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1628,Z5217,Z1628,Z1628⟩,⟨(R u109 Z2360 109),Z6202,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z365 8),Z3531,(R (R Z7571 u44 44) u108 108),(R u8 Z365 8)⟩,⟨Z1169,Z4515,Z1169,Z1169⟩,⟨Z1830,Z5489,Z1830,Z1830⟩,⟨(R u49 Z2532 49),Z6484,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z547,Z3733,Z7740,Z547⟩,⟨Z1354,Z4914,Z1354,Z1354⟩,⟨Z1976,(R Z5668 u56 56),Z1976,Z1976⟩,⟨Z2770,Z6668,Z2770,Z2770⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4071,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1475 29),(R Z5053 u56 56),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2183 u108 108),Z5984,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 Z2953 62),(R (R Z6910 u44 44) u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3030 124),Z7001,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4120,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,Z5103,Z1500,Z1500⟩,⟨(R Z2236 u108 108),Z6046,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3319,Z7278,(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z4350,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2435,Z6362,Z2435,Z2435⟩⟩,⟨⟨Z472,Z3581,Z7635,Z472⟩,⟨Z1229,Z4555,Z1229,Z1229⟩,⟨(R Z1870 u108 108),Z5537,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2589 49),(R (R Z6544 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z576 16),Z3799,(R (R Z7798 u44 44) u108 108),(R u16 Z576 16)⟩,⟨Z1396,Z4960,Z1396,Z1396⟩,⟨(R u103 Z2028 103),(R Z5734 u56 56),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2821 103),Z6752,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3091 124),Z7057,(R u1 Z44 1)⟩,⟨Z953,Z4156,Z953,Z953⟩,⟨(R Z1552 u126 126),Z5139,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2314 109),Z6084,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3417,(R (R Z7355 u44 44) u108 108),(R Z294 u72 72)⟩,⟨Z1124,(R Z4407 u56 56),Z1124,Z1124⟩,⟨Z1757,Z5420,Z1757,Z1757⟩,⟨(R u49 Z2496 49),Z6410,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z499,Z3639,Z7666,Z499⟩,⟨(R u93 Z1293 93),Z4620,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1937,Z5593,Z1937,Z1937⟩,⟨(R (R Z2652 u20 20) u60 60),Z6584,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3854,(R (R Z7825 u44 44) u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1437 u20 20) u60 60),Z4990,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2073,Z5801,Z2073,Z2073⟩,⟨Z2872,Z6817,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u62 (R Z3182 u61 61) 62),Z7133,(R u1 Z92 1)⟩,⟨(R u84 Z1018 84),Z4202,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1590 93),Z5173,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),Z6136,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u103 Z346 103),Z3491,(R (R Z7524 u44 44) u108 108),(R u103 Z346 103)⟩,⟨Z1145,Z4468,Z1145,Z1145⟩,⟨(R u103 Z1798 103),Z5455,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2519 113),Z6454,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z519,Z3707,Z7709,Z519⟩,⟨Z1332,(R Z4696 u56 56),Z1332,Z1332⟩,⟨Z1964,Z5646,Z1964,Z1964⟩,⟨(R u49 Z2687 49),(R (R Z6636 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 Z729 16),Z3883,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u84 Z1453 84),Z5022,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2158 u44 44),Z5942,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2890,(R (R Z6864 u44 44) u108 108),Z2890,Z2890⟩⟩⟩,⟨⟨⟨Z141,(R u62 Z3267 62),(R (R Z7231 u44 44) u108 108),Z141⟩,⟨(R u84 Z1034 84),Z4236,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1647,Z5224,Z1647,Z1647⟩,⟨(R u45 Z2383 45),Z6218,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z369 8),Z3538,(R (R Z7581 u44 44) u108 108),(R u8 Z369 8)⟩,⟨Z1190,Z4520,Z1190,Z1190⟩,⟨(R Z1840 u44 44),(R Z5495 u56 56),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2552 113),Z6500,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z555,Z3756,(R (R Z7748 u44 44) u108 108),Z555⟩,⟨Z1358,Z4920,Z1358,Z1358⟩,⟨(R u103 Z2008 103),(R Z5689 u56 56),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2779,Z6688,Z2779,Z2779⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4078,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1484 93),Z5063,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2187,Z5994,Z2187,Z2187⟩,⟨(R u124 Z2975 124),Z6948,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2997 u126 126),Z6974,(R u1 Z9 1)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4088,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1489 93),(R Z5069 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2210 u44 44),(R (R Z6002 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R u84 Z177 84),(R u124 Z3296 124),Z7243,(R u84 Z177 84)⟩,⟨(R u84 Z1039 84),Z4251,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1656 u80 80),Z5236,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2398 45),Z6260,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z376 8),Z3551,(R (R Z7605 u44 44) u108 108),(R u8 Z376 8)⟩,⟨Z1197,Z4531,Z1197,Z1197⟩,⟨Z1848,Z5516,Z1848,Z1848⟩,⟨(R u113 Z2557 113),Z6520,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z561,Z3763,(R (R Z7753 u44 44) u108 108),Z561⟩,⟨Z1368,Z4927,Z1368,Z1368⟩,⟨(R u103 Z2013 103),(R Z5704 u56 56),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2785 u126 126),Z6706,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3035 124),Z7015,(R u65 Z31 65)⟩,⟨(R Z907 u20 20),Z4131,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1506 29),(R Z5111 u56 56),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2241,Z6056,Z2241,Z2241⟩⟩,⟨⟨(R u8 Z262 8),Z3337,Z7323,(R u8 Z262 8)⟩,⟨Z1107,(R Z4356 u56 56),Z1107,Z1107⟩,⟨Z1735,(R Z5273 u56 56),Z1735,Z1735⟩,⟨Z2475,Z6382,Z2475,Z2475⟩⟩,⟨⟨Z482,Z3591,Z7642,Z482⟩,⟨(R u84 Z1238 84),(R Z4576 u56 56),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z1906 109),Z5554,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),Z6554,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z593,Z3816,Z7803,Z593⟩,⟨Z1407,Z4968,Z1407,Z1407⟩,⟨(R u8 Z2045 8),(R Z5743 u56 56),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2829 103),Z6766,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 (R Z3101 u108 108) 124),(R (R Z7100 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R Z960 u20 20),Z4172,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1557 29),Z5147,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2319 109),Z6094,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3454,(R (R Z7380 u44 44) u108 108),(R Z299 u72 72)⟩,⟨Z1133,Z4427,Z1133,Z1133⟩,⟨Z1762,Z5432,Z1762,Z1762⟩,⟨(R u113 Z2508 113),(R (R Z6422 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z504,Z3653,(R (R Z7671 u44 44) u108 108),Z504⟩,⟨Z1310,(R Z4659 u56 56),Z1310,Z1310⟩,⟨Z1947,(R Z5604 u56 56),Z1947,Z1947⟩,⟨(R u124 Z2662 124),(R (R Z6602 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z671,Z3868,(R (R Z7832 u44 44) u108 108),Z671⟩,⟨Z1442,Z5001,Z1442,Z1442⟩,⟨(R u109 Z2115 109),(R Z5813 u56 56),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2878,Z6831,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3233 u61 61),(R (R Z7152 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u84 Z1023 84),Z4210,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u93 Z1595 93),(R Z5183 u56 56),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2336 45),Z6152,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3500,(R (R Z7548 u44 44) u108 108),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1152,Z4479,Z1152,Z1152⟩,⟨Z1818,Z5463,Z1818,Z1818⟩,⟨(R u49 Z2524 49),(R (R Z6466 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z539,Z3715,(R (R Z7717 u44 44) u108 108),Z539⟩,⟨Z1345,(R Z4720 u56 56),Z1345,Z1345⟩,⟨Z1969,Z5657,Z1969,Z1969⟩,⟨Z2731,(R (R Z6648 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R Z773 u80 80),Z4050,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u124 Z1458 124),Z5037,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2170,Z5962,Z2170,Z2170⟩,⟨(R u113 Z2927 113),Z6882,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3016,Z6983,(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4102,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1493 93),Z5092,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2215,Z6014,Z2215,Z2215⟩⟩,⟨⟨(R u84 Z187 84),Z3300,(R (R Z7258 u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R u29 Z1044 29),Z4326,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5247,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),Z6276,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3569,(R (R Z7613 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1201,Z4536,Z1201,Z1201⟩,⟨Z1856,Z5525,Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z6534,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z565,Z3771,(R (R Z7776 u44 44) u108 108),Z565⟩,⟨Z1375,Z4932,Z1375,Z1375⟩,⟨(R u103 Z2021 103),Z5718,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6723,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3079 124),(R (R Z7020 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u84 Z923 84),Z4143,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5123 u56 56),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2302 45),Z6068,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z281,Z3357,Z7341,Z281⟩,⟨Z1114,Z4378,Z1114,Z1114⟩,⟨Z1750,Z5293,Z1750,Z1750⟩,⟨(R Z2485 u80 80),Z6392,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z489,Z3613,Z7649,Z489⟩,⟨(R Z1251 u72 72),Z4602,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1924,Z5571,Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z6570,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z612 u80 80),Z3823,(R (R Z7818 u44 44) u108 108),(R Z612 u80 80)⟩,⟨Z1411,Z4980,Z1411,Z1411⟩,⟨(R u103 Z2058 103),Z5769,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2833 103),Z6774,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 (R u93 Z3147 93) 109),Z7113,(R u65 Z69 65)⟩,⟨(R u84 Z970 84),Z4187,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1567 29),(R Z5153 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2323 109),Z6116,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3460,(R (R Z7494 u44 44) u108 108),(R Z326 u39 39)⟩,⟨Z1137,Z4447,Z1137,Z1137⟩,⟨Z1774,Z5438,Z1774,Z1774⟩,⟨(R u113 Z2512 113),Z6432,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z508,Z3671,Z7688,Z508⟩,⟨Z1317,Z4675,Z1317,Z1317⟩,⟨Z1951,Z5618,Z1951,Z1951⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6610,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z715,Z3876,Z715,Z715⟩,⟨(R u124 Z1446 124),Z5006,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2128 109),(R Z5849 u56 56),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2883,Z6847,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3242,(R (R Z7157 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u84 Z1027 84),Z4219,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1624,Z5211,Z1624,Z1624⟩,⟨(R u109 Z2356 109),Z6182,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3506,Z7552,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1161,(R Z4500 u56 56),Z1161,Z1161⟩,⟨Z1824,Z5475,Z1824,Z1824⟩,⟨(R u49 Z2529 49),Z6476,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z544,Z3721,Z7737,Z544⟩,⟨Z1350,Z4910,Z1350,Z1350⟩,⟨Z1973,Z5663,Z1973,Z1973⟩,⟨(R Z2757 u56 56),Z6656,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4055,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1471 29),(R Z5043 u56 56),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2180,Z5976,Z2180,Z2180⟩,⟨(R u113 Z2939 113),Z6905,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3026 124),Z6993,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4107 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1497 93),Z5097,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2232,Z6030,Z2232,Z2232⟩⟩,⟨⟨(R u65 Z221 65),Z3310,(R (R Z7273 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z4334,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5258,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6350,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z459,Z3575,Z7618,Z459⟩,⟨(R u8 Z1215 8),Z4550,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1866 u108 108),Z5533,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2586 49),Z6540,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 Z570 16),Z3794,(R (R Z7780 u44 44) u108 108),(R u16 Z570 16)⟩,⟨Z1382,Z4956,Z1382,Z1382⟩,⟨(R u103 Z2025 103),Z5724,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2818,Z6736,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3085 124),Z7035,(R u1 Z41 1)⟩,⟨Z927,Z4148,Z927,Z927⟩,⟨(R u93 Z1531 93),Z5133,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2310 45),Z6078,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z291,Z3392,(R (R Z7346 u44 44) u108 108),Z291⟩,⟨Z1119,Z4402,Z1119,Z1119⟩,⟨Z1754,(R Z5303 u56 56),Z1754,Z1754⟩,⟨(R u49 Z2491 49),Z6402,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z496,Z3620,Z7655,Z496⟩,⟨(R u93 Z1286 93),(R Z4607 u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1931,Z5580,Z1931,Z1931⟩,⟨Z2628,(R (R Z6576 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3843,(R (R Z7822 u44 44) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1419,Z4985,Z1419,Z1419⟩,⟨(R u103 Z2064 103),Z5782,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2869,Z6805,Z2869,Z2869⟩⟩⟩,⟨⟨⟨Z88,(R u62 Z3176 62),Z7128,Z88⟩,⟨Z988,Z4196,Z988,Z988⟩,⟨(R u93 Z1581 93),Z5160,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2328 109),Z6128,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z343,Z3465,(R (R Z7515 u44 44) u108 108),Z343⟩,⟨Z1142,(R Z4455 u56 56),Z1142,Z1142⟩,⟨(R Z1791 u39 39),Z5447,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2516 113),Z6444,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z512,Z3677,(R (R Z7698 u44 44) u108 108),Z512⟩,⟨Z1327,Z4691,Z1327,Z1327⟩,⟨Z1961,Z5638,Z1961,Z1961⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6630 u44 44) u108 108),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z721 u80 80),Z3880,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u84 Z1450 84),Z5014,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2153,(R Z5865 u56 56),Z2153,Z2153⟩,⟨Z2887,Z6860,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3261,Z7183,(R u65 Z128 65)⟩,⟨(R u84 Z1031 84),Z4232,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1639,(R Z5218 u56 56),Z1639,Z1639⟩,⟨(R u109 Z2362 109),(R (R Z6206 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z366 8),Z3533,Z7576,(R u8 Z366 8)⟩,⟨Z1172,Z4516,Z1172,Z1172⟩,⟨Z1831,(R Z5490 u56 56),Z1831,Z1831⟩,⟨(R u113 Z2549 113),Z6489,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z548,Z3735,(R (R Z7741 u44 44) u108 108),Z548⟩,⟨Z1355,Z4915,Z1355,Z1355⟩,⟨(R u103 Z2004 103),Z5675,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2772,Z6674,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z783 16),Z4072,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1477 29),Z5058,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2184 u108 108),Z5988,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u62 Z2964 62),Z6914,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3031 124),(R (R Z7002 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4122,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),Z5104,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2237 u108 108),Z6048,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3320,Z7282,(R u65 Z233 65)⟩,⟨(R u93 Z1088 93),Z4351,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨(R u16 Z2451 16),Z6366,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z475,Z3582,(R (R Z7636 u44 44) u108 108),Z475⟩,⟨Z1231,Z4556,Z1231,Z1231⟩,⟨Z1871,(R Z5538 u56 56),Z1871,Z1871⟩,⟨(R u49 Z2590 49),Z6546,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z577 16),Z3800,(R (R Z7799 u44 44) u108 108),(R u16 Z577 16)⟩,⟨Z1401,Z4961,Z1401,Z1401⟩,⟨(R u103 Z2029 103),Z5737,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2822,Z6753,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3093 124),Z7058,(R u1 Z45 1)⟩,⟨Z954,Z4163,Z954,Z954⟩,⟨Z1553,Z5141,Z1553,Z1553⟩,⟨(R u109 Z2315 109),Z6086,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3427,(R (R Z7363 u44 44) u108 108),(R Z295 u72 72)⟩,⟨Z1127,(R Z4408 u56 56),Z1127,Z1127⟩,⟨Z1758,Z5422,Z1758,Z1758⟩,⟨(R u49 Z2499 49),Z6412,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z500,Z3642,(R (R Z7667 u44 44) u108 108),Z500⟩,⟨(R u93 Z1299 93),Z4651,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1940,(R Z5594 u56 56),Z1940,Z1940⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6588,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3855,(R (R Z7826 u44 44) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1438 u20 20) u60 60),Z4991,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2082 u72 72),Z5802,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2874,Z6821,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u62 (R Z3183 u61 61) 62),Z7134,(R u1 Z100 1)⟩,⟨(R u84 Z1019 84),Z4203,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1591 93),(R Z5174 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6140,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R Z347 u72 72),Z3493,(R (R Z7532 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1146,Z4470,Z1146,Z1146⟩,⟨(R u103 Z1808 103),Z5457,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2520 113),Z6456,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z522,Z3708,(R (R Z7712 u44 44) u108 108),Z522⟩,⟨Z1336,Z4706,Z1336,Z1336⟩,⟨Z1965,(R Z5649 u56 56),Z1965,Z1965⟩,⟨(R u49 Z2693 49),(R (R Z6640 u44 44) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z750,Z3884,Z750,Z750⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5023,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R Z2159 u44 44),Z5954,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2891,(R (R Z6865 u44 44) u108 108),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u62 Z3268 62),Z7233,(R u8 Z159 8)⟩,⟨(R u84 Z1035 84),(R Z4238 u56 56),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1650,Z5226,Z1650,Z1650⟩,⟨(R u45 Z2385 45),Z6228,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3540,Z7588,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1191,Z4526,Z1191,Z1191⟩,⟨Z1841,(R Z5499 u56 56),Z1841,Z1841⟩,⟨(R u113 Z2553 113),Z6502,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z556,Z3758,(R (R Z7749 u44 44) u108 108),Z556⟩,⟨Z1359,Z4923,Z1359,Z1359⟩,⟨(R u103 Z2009 103),Z5693,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2781 u126 126),Z6692,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 Z787 16),Z4079,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1485 93),Z5064,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2188 u108 108),Z5996,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2976 124),(R (R Z6952 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2999,(R (R Z6975 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4095,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1490 93),Z5088,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2211 u44 44),(R (R Z6004 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨(R u84 Z181 84),(R u124 Z3297 124),Z7247,(R u84 Z181 84)⟩,⟨(R u84 Z1040 84),Z4252,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1657 u80 80),Z5237,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2409 109),(R (R Z6266 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3563,Z7607,(R u65 Z434 65)⟩,⟨Z1198,Z4532,Z1198,Z1198⟩,⟨Z1850,(R Z5517 u56 56),Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6526,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z562,Z3765,(R (R Z7769 u44 44) u108 108),Z562⟩,⟨Z1369,Z4928,Z1369,Z1369⟩,⟨(R u103 Z2015 103),Z5712,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2786 u126 126),Z6709,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3037,(R (R Z7016 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z920 84),Z4132,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5116,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2298 45),Z6058,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3339,(R (R Z7325 u44 44) u108 108),(R u8 Z263 8)⟩,⟨Z1108,Z4367,Z1108,Z1108⟩,⟨Z1736,Z5280,Z1736,Z1736⟩,⟨(R Z2482 u108 108),Z6384,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z485,Z3594,Z7643,Z485⟩,⟨(R u84 Z1240 84),Z4588,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5555 u56 56),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2612 113),Z6560,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z594,Z3818,Z7807,Z594⟩,⟨Z1408,Z4972,Z1408,Z1408⟩,⟨(R u8 Z2048 8),Z5746,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u103 Z2830 103),Z6768,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 (R Z3102 u108 108) 124),Z7107,(R u65 Z66 65)⟩,⟨(R u84 Z967 84),(R Z4174 u56 56),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1564 29),Z5148,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2320 109),Z6096,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z300,Z3455,(R (R Z7381 u44 44) u108 108),Z300⟩,⟨Z1134,Z4428,Z1134,Z1134⟩,⟨Z1763,Z5433,Z1763,Z1763⟩,⟨(R u113 Z2509 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z505,Z3656,(R (R Z7672 u44 44) u108 108),Z505⟩,⟨Z1311,(R Z4660 u56 56),Z1311,Z1311⟩,⟨Z1948,Z5607,Z1948,Z1948⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6604 u44 44) u108 108),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u16 Z682 16),Z3873,Z7833,(R u16 Z682 16)⟩,⟨(R u124 Z1443 124),Z5002,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2116 109),Z5838,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2880,(R (R Z6832 u44 44) u108 108),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3234 u61 61),(R (R Z7153 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u84 Z1024 84),Z4211,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1604,Z5186,Z1604,Z1604⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6154,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u8 Z359 8),Z3501,(R (R Z7549 u44 44) u108 108),(R u8 Z359 8)⟩,⟨Z1154,Z4494,Z1154,Z1154⟩,⟨Z1819,Z5464,Z1819,Z1819⟩,⟨(R u49 Z2525 49),(R (R Z6468 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z541,Z3716,Z7722,Z541⟩,⟨Z1346,Z4904,Z1346,Z1346⟩,⟨Z1970,Z5658,Z1970,Z1970⟩,⟨Z2734,(R (R Z6650 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R Z774 u80 80),Z4051,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5038 u56 56),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2171,Z5964,Z2171,Z2171⟩,⟨(R u113 Z2928 113),Z6890,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3018,Z6984,(R u65 Z20 65)⟩,⟨(R u16 Z796 16),Z4103,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1494 93),Z5093,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2229,Z6020,Z2229,Z2229⟩⟩,⟨⟨(R Z189 u72 72),(R u124 Z3307 124),Z7264,(R Z189 u72 72)⟩,⟨(R u29 Z1051 29),Z4327,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5249,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6280,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3570,(R (R Z7614 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1203,(R Z4538 u56 56),Z1203,Z1203⟩,⟨Z1857,Z5527,Z1857,Z1857⟩,⟨(R u49 Z2577 49),Z6536,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z566 16),Z3773,(R (R Z7777 u44 44) u108 108),(R u16 Z566 16)⟩,⟨Z1378,(R Z4933 u56 56),Z1378,Z1378⟩,⟨(R u103 Z2022 103),Z5719,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2815,(R (R Z6724 u44 44) u108 108),Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3080 124),(R (R Z7021 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u84 Z924 84),Z4145,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1527 93),Z5127,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2303 45),Z6070,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z282,Z3359,Z7343,Z282⟩,⟨Z1116,Z4380,Z1116,Z1116⟩,⟨Z1751,(R Z5294 u56 56),Z1751,Z1751⟩,⟨(R (R Z2486 u80 80) u108 108),Z6396,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z491,Z3614,Z7650,Z491⟩,⟨Z1254,Z4603,Z1254,Z1254⟩,⟨Z1925,Z5572,Z1925,Z1925⟩,⟨(R u113 Z2616 113),Z6572,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3824,(R (R Z7819 u44 44) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1413,Z4981,Z1413,Z1413⟩,⟨(R u103 Z2059 103),(R Z5770 u56 56),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2835,Z6778,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 (R u93 Z3150 93) 109),Z7118,(R u65 Z70 65)⟩,⟨(R u84 Z972 84),Z4188,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u29 Z1568 29),Z5156,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2324 109),Z6118,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z340,Z3462,Z7501,Z340⟩,⟨Z1138,Z4450,Z1138,Z1138⟩,⟨(R Z1786 u39 39),(R Z5439 u56 56),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2513 113),Z6434,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z509,Z3672,(R (R Z7690 u44 44) u108 108),Z509⟩,⟨Z1321,(R Z4678 u56 56),Z1321,Z1321⟩,⟨Z1954,Z5620,Z1954,Z1954⟩,⟨(R u124 Z2671 124),Z6616,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z718 u80 80),Z3877,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u84 Z1447 84),Z5007,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2133,(R Z5853 u56 56),Z2133,Z2133⟩,⟨Z2884,(R (R Z6849 u44 44) u108 108),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3258,Z7158,(R u65 Z125 65)⟩,⟨(R u84 Z1028 84),Z4227,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u16 Z1625 16),Z5213,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2357 109),Z6184,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3527,Z7567,(R u8 Z363 8)⟩,⟨Z1166,Z4511,Z1166,Z1166⟩,⟨Z1825,Z5476,Z1825,Z1825⟩,⟨(R u49 Z2530 49),Z6478,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z545,Z3722,Z7738,Z545⟩,⟨Z1352,Z4911,Z1352,Z1352⟩,⟨Z1974,Z5665,Z1974,Z1974⟩,⟨Z2763,Z6660,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z780 16),Z4056,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1473 29),(R Z5047 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2181,Z5980,Z2181,Z2181⟩,⟨Z2942,Z6907,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3028 124),(R (R Z6994 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4108 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1498 93),(R Z5098 u56 56),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2234,Z6034,Z2234,Z2234⟩⟩,⟨⟨(R u65 Z226 65),(R Z3314 u126 126),(R (R Z7275 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),Z4336,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5259,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6352,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z465,Z3578,Z7631,Z465⟩,⟨(R (R Z1223 u20 20) u56 56),Z4551,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R Z1868 u108 108),Z5535,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2587 49),(R (R Z6541 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 Z571 16),Z3795,(R (R Z7781 u44 44) u108 108),(R u16 Z571 16)⟩,⟨Z1383,Z4957,Z1383,Z1383⟩,⟨(R u103 Z2026 103),Z5732,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2819 103),(R (R Z6741 u44 44) u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3087 124),Z7041,(R u1 Z42 1)⟩,⟨Z934,Z4152,Z934,Z934⟩,⟨(R u93 Z1532 93),(R Z5134 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6080,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z292,Z3393,Z7347,Z292⟩,⟨Z1121,Z4403,Z1121,Z1121⟩,⟨Z1755,Z5306,Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z6404,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z497,Z3633,(R (R Z7660 u44 44) u108 108),Z497⟩,⟨(R u93 Z1287 93),(R Z4608 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1934,Z5587,Z1934,Z1934⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6580,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3847,(R (R Z7823 u44 44) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1425,Z4986,Z1425,Z1425⟩,⟨Z2068,(R Z5785 u56 56),Z2068,Z2068⟩,⟨Z2870,Z6809,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u62 (R Z3180 u61 61) 62),(R (R Z7130 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R u84 Z1016 84),Z4198,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1582 93),(R Z5161 u56 56),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2329,Z6130,Z2329,Z2329⟩⟩,⟨⟨(R u103 Z344 103),Z3488,Z7517,(R u103 Z344 103)⟩,⟨Z1143,(R Z4456 u56 56),Z1143,Z1143⟩,⟨(R u103 Z1796 103),Z5449,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2517 113),Z6445,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z516,Z3679,Z7704,Z516⟩,⟨Z1329,(R Z4694 u56 56),Z1329,Z1329⟩,⟨Z1962,(R Z5639 u56 56),Z1962,Z1962⟩,⟨Z2681,(R (R Z6632 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z722,Z3881,Z722,Z722⟩,⟨Z1451,Z5016,Z1451,Z1451⟩,⟨Z2156,(R (R Z5926 u44 44) u108 108),Z2156,Z2156⟩,⟨Z2888,Z6862,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3263,Z7227,(R u65 Z129 65)⟩,⟨(R u84 Z1032 84),Z4234,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1641,Z5222,Z1641,Z1641⟩,⟨(R u109 Z2364 109),(R (R Z6208 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3534,Z7577,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1184,Z4518,Z1184,Z1184⟩,⟨Z1834,Z5493,Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6492,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z550,Z3737,Z7743,Z550⟩,⟨Z1356,Z4916,Z1356,Z1356⟩,⟨(R u103 Z2006 103),(R Z5676 u56 56),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2773,Z6676,Z2773,Z2773⟩⟩,⟨⟨(R u16 Z784 16),Z4075,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1478 29),Z5059,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2185 u108 108),Z5990,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u62 Z2965 62),Z6916,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3032 124),(R (R Z7009 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z883,Z4123,Z883,Z883⟩,⟨(R u29 Z1502 29),Z5108,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2238 u108 108),Z6050,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z244,Z3325,Z7291,Z244⟩,⟨Z1091,Z4352,Z1091,Z1091⟩,⟨Z1723,(R Z5264 u56 56),Z1723,Z1723⟩,⟨(R u16 Z2455 16),Z6368,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z476,Z3585,Z7638,Z476⟩,⟨(R u84 Z1232 84),Z4568,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z1894 u39 39),Z5541,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2591 49),Z6548,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z579,Z3810,(R (R Z7800 u44 44) u108 108),Z579⟩,⟨Z1402,(R Z4962 u56 56),Z1402,Z1402⟩,⟨Z2030,Z5738,Z2030,Z2030⟩,⟨(R u103 Z2823 103),Z6756,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3096 124),(R (R Z7061 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R Z957 u20 20),Z4167,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1554 29),Z5142,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2316 109),Z6088,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3437,(R (R Z7370 u44 44) u108 108),(R Z296 u72 72)⟩,⟨Z1128,Z4420,Z1128,Z1128⟩,⟨Z1759,Z5425,Z1759,Z1759⟩,⟨(R u49 Z2505 49),Z6416,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z501,Z3649,(R (R Z7668 u44 44) u108 108),Z501⟩,⟨Z1304,Z4654,Z1304,Z1304⟩,⟨Z1943,Z5599,Z1943,Z1943⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6596,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3857,(R (R Z7828 u44 44) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1439 u20 20) u60 60),Z4992,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2083,(R Z5803 u56 56),Z2083,Z2083⟩,⟨Z2875,(R (R Z6822 u44 44) u108 108),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3211,Z7136,(R u1 Z101 1)⟩,⟨(R u84 Z1020 84),Z4204,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1592 93),Z5178,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2333 45),(R (R Z6144 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u8 Z354 8),Z3495,(R (R Z7539 u44 44) u108 108),(R u8 Z354 8)⟩,⟨Z1147,Z4471,Z1147,Z1147⟩,⟨(R u103 Z1809 103),Z5458,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2521 113),Z6458,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z525,Z3710,(R (R Z7713 u44 44) u108 108),Z525⟩,⟨Z1341,Z4707,Z1341,Z1341⟩,⟨Z1966,Z5653,Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R (R Z6641 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z767,Z3885,Z767,Z767⟩,⟨(R u124 Z1455 124),Z5024,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2160 u44 44),Z5956,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2892,(R (R Z6866 u44 44) u108 108),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3274,Z7237,(R Z165 u20 20)⟩,⟨(R u84 Z1036 84),(R Z4239 u56 56),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1653 u80 80),Z5230,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2386 45),Z6244,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3545,(R (R Z7590 u44 44) u108 108),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1193,Z4527,Z1193,Z1193⟩,⟨(R Z1844 u44 44),Z5502,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2554 113),Z6504,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z557,Z3759,(R (R Z7750 u44 44) u108 108),Z557⟩,⟨Z1360,Z4924,Z1360,Z1360⟩,⟨(R u103 Z2010 103),(R Z5694 u56 56),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2782 u126 126),Z6696,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4080,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1486 93),Z5066,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2189,Z5998,Z2189,Z2189⟩,⟨(R u124 Z2986 124),Z6958,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40015 ok40015)
