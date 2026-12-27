import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s38023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195253) (lf 9076861011850404134926) (lf 57349)) (node (lf 61026049777679) (lf 1116998268757737507) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 819754099502645288) (lf 16309199059) (lf 16309199059)) (node (lf 68727329300565) (lf 134150821412872) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13624270987) (lf 136349106503747) (lf 1153030369411907652) (lf 13624270987)) (node (lf 1405189058262892584) (lf 963857191340261406) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 9224371956932425629850) (lf 1144014372453990444) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988130267192) (lf 137999849668630) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 4093812749) (lf 1134999476013858856) (lf 4093812749) (lf 4093812749)) (node (lf 614467) (lf 1116998270368809024) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 864791196093382708) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 138005219033144) (lf 3260675) (lf 3260675))) (node (node (lf 8486322024707362447522) (lf 1135002771931029550) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7181279307) (lf 819754098831556638) (lf 7181279307) (lf 7181279307)) (node (lf 16040960235) (lf 8265060184905422045248) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 1099009161364930670) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1108015258624950294) (lf 1597575)) (node (lf 385065) (lf 1117002671837872200) (lf 385065) (lf 385065)) (node (lf 1761367) (lf 7379562412976084877352) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 891797947766325260) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 774698310208405636) (lf 100066498166814) (lf 9076843028238220197958) (lf 774698310208405636)) (node (lf 1466523) (lf 1144006673993547816) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 9150539918246993887276) (lf 17114603743) (lf 17114603743)) (node (lf 2089211) (lf 882795697320525860) (lf 2089211) (lf 2089211))) (node (node (lf 1843345) (lf 864785697394393132) (lf 1843345) (lf 1843345)) (node (lf 112713432342661) (lf 1008922874427998292) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 9298059832039456702516) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 1130538759554515012) (lf 3326217) (lf 3326217))) (node (node (lf 7046766629) (lf 1008905279020367907) (lf 7046766629) (lf 7046766629)) (node (lf 59928551661581) (lf 7527136360068471586846) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 9372081002112122585152) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342661) (lf 1044925280483049480) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 107213659177000) (lf 9002947946860493013028) (lf 4630814725)) (node (lf 16308920467) (lf 1117009263874179139) (lf 16308920467) (lf 16308920467)) (node (lf 1843415) (lf 8265060171711282511912) (lf 1843415) (lf 1843415)) (node (lf 13798732086666477846630) (lf 882790748645785614) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 10671497359) (lf 1116999920575774750) (lf 1153056760107286632) (lf 10671497359)) (node (lf 1024061) (lf 900815592649981998) (lf 1024061) (lf 1024061)) (node (lf 15101305041) (lf 963870387493060654) (lf 15101305041) (lf 15101305041)) (node (lf 2089087) (lf 91269867438118) (lf 2089087) (lf 2089087))) (node (node (lf 88255274378863047984037892) (lf 1116987276527599660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430052551) (lf 819747501761691678) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 1135012671428460608) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 140750776918086) (lf 3375389) (lf 3375389))) (node (node (lf 7181033515) (lf 112163273752652) (lf 7181033515) (lf 7181033515)) (node (lf 16040730823) (lf 7896161313535881281566) (lf 16040730823) (lf 16040730823)) (node (lf 140203773485231) (lf 9298167937122211463254) (lf 140203773485231) (lf 140203773485231)) (node (lf 3424597) (lf 936856480001851400) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208351879) (lf 107215269789760) (lf 936856480001851448) (lf 11208351879)) (node (lf 1098981675319574692) (lf 1144037463741677664) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778315) (lf 7895990184446622285868) (lf 778315) (lf 778315)) (node (lf 140204310192311) (lf 138001863180308) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5570224147) (lf 864783491727163427) (lf 5570224147) (lf 5570224147)) (node (lf 12953575583) (lf 1135006071808557108) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 9298059828740921819182) (lf 1990885) (lf 1990885)) (node (lf 141304359002305) (lf 140748629696550) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1368103) (lf 900815587817930787) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 7895981169550786134046) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 1135024766056366166) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326245) (lf 1071984265065775208) (lf 3326245) (lf 3326245))) (node (node (lf 103915460010125) (lf 900825483422728227) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 7084324435803647606824) (lf 53331750395977) (lf 53331750395977)) (node (lf 860241) (lf 10402332680) (lf 860241) (lf 860241)) (node (lf 3514795) (lf 140753326931976) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3211639) (lf 140750642249748) (lf 548871)) (node (lf 131404458746023) (lf 1135012670153392192) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 7822230227550390878248) (lf 16309182611) (lf 16309182611)) (node (lf 112434676543674628493180980) (lf 138005219033096) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5167489035) (lf 138548129792067) (lf 1153035866970128452) (lf 5167489035)) (node (lf 1007679) (lf 1144001176435408926) (lf 1007679) (lf 1007679)) (node (lf 14832804045) (lf 7896071249239915102252) (lf 14832804045) (lf 14832804045)) (node (lf 141303956300009) (lf 108862053597206) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302559) (lf 783720896249823267) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 954873081829687368) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1116992775226589236) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 1130512371275055172) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 100067638272052) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 9297969747952281223198) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 8265096213702441074752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 140754334629998) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3359103) (lf 8560036937906308562980) (lf 1597587)) (node (lf 532525) (lf 1144024269602144328) (lf 532525) (lf 532525)) (node (lf 12618104422856248672326) (lf 8265006128515753967656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298276040563618513108) (lf 1130531059214909452) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 918828891648401540) (lf 878307491057238046) (lf 1153055658313941062) (lf 918828891648401540)) (node (lf 2056347) (lf 864785696119324716) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 9298167914032467279916) (lf 14967038111) (lf 14967038111)) (node (lf 1711436586065756268) (lf 936838890701586468) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 303139) (lf 918828887084204067) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 1008923973939626070) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 8265105214304626065460) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 936857584546742342) (lf 3162383) (lf 3162383))) (node (node (lf 3825541129) (lf 1116999922052169780) (lf 3825541129) (lf 3825541129)) (node (lf 130305886871749) (lf 9150449838557864919070) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 9298113886230101524552) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3260743) (lf 891803990382395400) (lf 3260743) (lf 3260743)))) (node (node (node (lf 107763146522757) (lf 107213927612460) (lf 9076861023945032040484) (lf 107763146522757)) (node (lf 64325255864371) (lf 1144030862041055299) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101239497) (lf 9298113868637915480104) (lf 15101239497) (lf 15101239497)) (node (lf 140204444672243) (lf 1044920335231418382) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10671480967) (lf 774711497837576227) (lf 1153056760375722092) (lf 10671480967)) (node (lf 12685058221) (lf 1008901983707070510) (lf 12685058221) (lf 12685058221)) (node (lf 1843409) (lf 1144014372588208174) (lf 1843409) (lf 1843409)) (node (lf 115457101795695841518534718) (lf 891803996086911014) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 95119098552453) (lf 1135001672419401772) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430036103) (lf 7895963155152276619294) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 1008916279908368456) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 1062963871671484496) (lf 3490077) (lf 3490077))) (node (node (lf 15772000427) (lf 117660831891542) (lf 15772000427) (lf 15772000427)) (node (lf 16040681671) (lf 8265105202209998159902) (lf 16040681671) (lf 16040681671)) (node (lf 16040911023) (lf 10402881544) (lf 16040911023) (lf 16040911023)) (node (lf 3359067) (lf 936857579513495560) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1188972292462395396) (lf 112159850332227) (lf 140750776483896) (lf 1188972292462395396)) (node (lf 104465887019174) (lf 1144050657881211000) (lf 104465887019174) (lf 104465887019174)) (node (lf 1810635) (lf 9371729710346070769708) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968232630) (lf 127553751547924) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 3556941829) (lf 900812295390167080) (lf 3556941829) (lf 3556941829)) (node (lf 17114325175) (lf 112162401026124) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 9150503890549486485550) (lf 1990887) (lf 1990887)) (node (lf 141304224751809) (lf 138001863180344) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10847144904496058220550) (lf 918829986596020270) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12101532530700077006856) (lf 9371720695450234617886) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1117020816129425608) (lf 1144037462869262432) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309863) (lf 1108013062084804712) (lf 3309863) (lf 3309863))) (node (node (lf 846771849111306380) (lf 918839888039215168) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027432137) (lf 9150359772062875484200) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 108862053597192) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 8707745985290935238668) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 140753863868436) (lf 1106053)) (node (lf 1071961176664260774) (lf 1144019869408149568) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 864791195288076328) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 698136016963354636) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9887797121270128132100) (lf 139651064135806) (lf 1153051260133146692) (lf 9887797121270128132100)) (node (lf 1548459) (lf 100066833596456) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 9371810775139363586092) (lf 1826911) (lf 1826911)) (node (lf 17249018101) (lf 129752774836246) (lf 17249018101) (lf 17249018101))) (node (node (lf 12819095695) (lf 810742494416699427) (lf 12819095695) (lf 12819095695)) (node (lf 55531042086981) (lf 1135017066924834888) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 7527136372163099492404) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 1130531062973005892) (lf 3514795) (lf 3514795))) (node (node (lf 3825541159) (lf 864790088998453300) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 918834390145531934) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 8265105220901695832128) (lf 7315693645) (lf 7315693645)) (node (lf 3506497) (lf 140754334695542) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1044925280483213348) (lf 1409359877)) (node (lf 3557187603) (lf 1008918477656555596) (lf 3557187603) (lf 3557187603)) (node (lf 14967038151) (lf 7527172394363048755240) (lf 14967038151) (lf 14967038151)) (node (lf 9298276040562678857908) (lf 1130534357749841932) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9961448981879698046982) (lf 918841536971112478) (lf 1153049061915164752) (lf 9961448981879698046982)) (node (lf 4362575917) (lf 963864887921655852) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 7084360467899201519662) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 1062939682415673380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351843) (lf 954857684640038947) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 1135030261064368224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 9372062981116543303732) (lf 7986864231) (lf 7986864231)) (node (lf 3195157) (lf 1062958374113345606) (lf 3195157) (lf 3195157))) (node (node (lf 128104447402149) (lf 1144013269854871604) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960629957) (lf 7822320294045380313118) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 9298113888429124780108) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3424585) (lf 140748628738056) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2617319431) (lf 98965710725172) (lf 1062940778772758566) (lf 2617319431)) (node (lf 64325255864341) (lf 1117010368419266646) (lf 64325255864341) (lf 64325255864341)) (node (lf 1745097) (lf 9371954888128416448552) (lf 1745097) (lf 1745097)) (node (lf 140204444672183) (lf 1130534357884059662) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9731956877) (lf 783718705078321192) (lf 9731956877) (lf 9731956877)) (node (lf 4362592303) (lf 100067638902836) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 7896071250339426730030) (lf 827459) (lf 827459)) (node (lf 140204310388927) (lf 1044926383417786406) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 125905424130181) (lf 810743593928343587) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259987013) (lf 9371702681051725103134) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1008918478931624012) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 1098992668690514000) (lf 3473695) (lf 3473695))) (node (node (lf 1417261) (lf 123158390030432) (lf 1417261) (lf 1417261)) (node (lf 16040648847) (lf 9298167906335885885470) (lf 16040648847) (lf 16040648847)) (node (lf 7449976913) (lf 10402037768) (lf 7449976913) (lf 7449976913)) (node (lf 3490139) (lf 1044949469739221000) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188989886728839174) (lf 116561319952468) (lf 1099008059235991608) (lf 1188989886728839174)) (node (lf 135252682399910) (lf 774706006990356510) (lf 135252682399910) (lf 135252682399910)) (node (lf 1827019) (lf 7822230229749414133804) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 130852286480404) (lf 2039929) (lf 2039929))) (node (node (lf 47830836371475) (lf 918826688061136936) (lf 47830836371475) (lf 47830836371475)) (node (lf 1581121) (lf 136351656837240) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 9298113871936450363438) (lf 1925315) (lf 1925315)) (node (lf 1157564759124213952) (lf 138002668585016) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 127005338443943) (lf 963877534318641198) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399367) (lf 7379481342685233922078) (lf 14027399367) (lf 14027399367)) (node (lf 1117020816129196200) (lf 7822320312737077985344) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3244331) (lf 1071986464089030764) (lf 3244331) (lf 3244331))) (node (node (lf 8707709974640019669132) (lf 954870336271843392) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206673) (lf 819750800967712808) (lf 15101206673) (lf 15101206673)) (node (lf 16309182643) (lf 138002668584968) (lf 16309182643) (lf 16309182643)) (node (lf 3211625) (lf 1153049057351761932) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1044943972181000214) (lf 1597573)) (node (lf 8781505959233624260750) (lf 918844288233209928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416787) (lf 1008906383364194344) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028053) (lf 1130493675819008012) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 95117487743109) (lf 783713201077731358) (lf 8781587036667273412678) (lf 95117487743109)) (node (lf 1564843) (lf 963862688898400296) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 7822338316140471222316) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 747687708499165220) (lf 1024123) (lf 1024123))) (node (node (lf 1843359) (lf 100067101212707) (lf 1843359) (lf 1843359)) (node (lf 97926681079912863791333380) (lf 1117004867438575692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 9150449850652492824628) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 1130534361507938372) (lf 3211529) (lf 3211529))) (node (node (lf 57728185999399) (lf 918841538447507508) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710733) (lf 1116992773750194206) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 9298167925027583557696) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195205) (lf 108856348950536) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 86871082819614) (lf 7674737337554715590692) (lf 2483134469)) (node (lf 12148170899) (lf 1144026468625399884) (lf 12148170899) (lf 12148170899)) (node (lf 15101255893) (lf 9298059825442386935848) (lf 15101255893) (lf 15101255893)) (node (lf 69827109511255) (lf 140754333827084) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9731956875) (lf 963877533244899358) (lf 1153055658985029712) (lf 9731956875)) (node (lf 499765) (lf 1144008873016803372) (lf 499765) (lf 499765)) (node (lf 193520556818512) (lf 864791195690729518) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445872513900345131196) (lf 1130537657895387172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 1008900885470511148) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 1144052853481914492) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 954868686333313088) (lf 7986798631) (lf 7986798631)) (node (lf 3211543) (lf 1098987171132375110) (lf 3211543) (lf 3211543))) (node (node (lf 127554691580068) (lf 107215270101056) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707800064226900869260) (lf 9371846796239801221150) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960495) (lf 9150593983432754987092) (lf 7449960495) (lf 7449960495)) (node (lf 3391821) (lf 127550328602632) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764852231) (lf 13087719568) (lf 1153049059096592422) (lf 4764852231)) (node (lf 103366241173668) (lf 1144031966183538774) (lf 103366241173668) (lf 103366241173668)) (node (lf 2040033) (lf 819750801236148268) (lf 2040033) (lf 2040033)) (node (lf 140204310421687) (lf 137999715434516) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 114358941237388) (lf 810740296400142376) (lf 114358941237388) (lf 114358941237388)) (node (lf 8523341871) (lf 954862086713409588) (lf 8523341871) (lf 8523341871)) (node (lf 942147) (lf 9371810776238875213870) (lf 942147) (lf 942147)) (node (lf 9445881521099197104318) (lf 1071947981182058534) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412526040113757855906) (lf 107214598946862) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259986953) (lf 7084324430306089467934) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 1008922876978135124) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 140751448006736) (lf 3195173) (lf 3195173))) (node (node (lf 7315234829) (lf 138550679928899) (lf 7315234829) (lf 7315234829)) (node (lf 1071978771065159822) (lf 9372080983420424912926) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 909393) (lf 90170355646472) (lf 909393) (lf 909393)) (node (lf 3408225) (lf 1099005860212703240) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033271307) (lf 123154966773795) (lf 140753863868472) (lf 5033271307)) (node (lf 66524279119913) (lf 864777999537930270) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056403) (lf 918834391085056044) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 138005219033108) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1252047976952643590) (lf 1008898686447255592) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 140750441922748) (lf 918839886764146752) (lf 140750441922748) (lf 140750441922748)) (node (lf 1597603) (lf 9298167915131978907694) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 138004547862584) (lf 3187075) (lf 3187075))) (node (node (lf 100617059360903) (lf 1116988373152940067) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035269) (lf 8264925058224903012382) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742795) (lf 9298059838636526469184) (lf 7315742795) (lf 7315742795)) (node (lf 3178809) (lf 1108015261108060268) (lf 3178809) (lf 3178809))) (node (node (lf 7449468971) (lf 1008911876090232867) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 7895990182247599030312) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 129752774836232) (lf 68727597867093) (lf 68727597867093)) (node (lf 3285391) (lf 7674584203072756809742) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 1153051256509267982) (lf 90117)) (node (lf 91277957943849737030778894) (lf 1116998268757762112) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14295916691) (lf 7084360464600666636328) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 134148673929224) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7453250302387237781643) (lf 136352529252472) (lf 8560226106682844512324) (lf 7453250302387237781643)) (node (lf 1405189058732695592) (lf 1008893187614048286) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 15101305045) (lf 7379562415175108132908) (lf 15101305045) (lf 15101305045)) (node (lf 141303956300021) (lf 16844783638) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 19059081228) (lf 1144006672784883747) (lf 19059081228) (lf 19059081228)) (node (lf 680003) (lf 1135012668878323776) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 900819993112412212) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 17180876856) (lf 3293443) (lf 3293443))) (node (node (lf 8486285992611741450374) (lf 1135014320159031342) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5167996939) (lf 7084360459103108497438) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 9150503900445091135552) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 1108016360619688046) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3473789) (lf 140753863868438) (lf 1204363)) (node (lf 532527) (lf 1135017065582231619) (lf 532527) (lf 532527)) (node (lf 47834326425623) (lf 7527136365566029725736) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461525) (lf 1130512367516958732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 918813498284261508) (lf 100066161877022) (lf 1153049061244076102) (lf 918813498284261508)) (node (lf 2056371) (lf 783720902826508332) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 9298113870836938735660) (lf 15101321375) (lf 15101321375)) (node (lf 2056435) (lf 891802896575283236) (lf 2056435) (lf 2056435))) (node (node (lf 1843393) (lf 878307491996762156) (lf 1843393) (lf 1843393)) (node (lf 117111478853765) (lf 1117009265485086804) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 9371846808334429126708) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 140750642962500) (lf 3178765) (lf 3178765))) (node (node (lf 31338833158153) (lf 1008905279020490804) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124497688531386436) (lf 7822284265248361283614) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139104127590573) (lf 9150503904843137646664) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162439) (lf 1062939679260966920) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 94567664025635) (lf 9076734923155465437220) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 1117009268907638868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711868617) (lf 9150503887250951602216) (lf 16711868617) (lf 16711868617)) (node (lf 13798732086666477846614) (lf 891797947900542990) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 11745239183) (lf 1135014319085289502) (lf 9076870070726705397868) (lf 11745239183)) (node (lf 12953559221) (lf 918829991159496750) (lf 12953559221) (lf 12953559221)) (node (lf 17248821469) (lf 1008906383766847534) (lf 17248821469) (lf 17248821469)) (node (lf 14093884496544902529118) (lf 137999849816102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274414891845003001860) (lf 1116987273641484332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503794375) (lf 7084306415907579953182) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1144019870683217984) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 140754334302278) (lf 3391773) (lf 3391773))) (node (node (lf 90068884478223274941366282) (lf 116560447045699) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027382927) (lf 8265096195010743402526) (lf 14027382927) (lf 14027382927)) (node (lf 16040943791) (lf 9298276029010826690656) (lf 16040943791) (lf 16040943791)) (node (lf 3539285) (lf 1044942872669356040) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355835527) (lf 109960827043907) (lf 1044942872669356088) (lf 13355835527)) (node (lf 134153036538020) (lf 1135043453861691459) (lf 134153036538020) (lf 134153036538020)) (node (lf 1558312547588390986) (lf 8264925065921484406828) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 135805189939383) (lf 108862053597204) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 115460667555987) (lf 864783498371137576) (lf 115460667555987) (lf 115460667555987)) (node (lf 17114341567) (lf 1144013271063314484) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 9371846805035894243374) (lf 1876163) (lf 1876163)) (node (lf 141304358969569) (lf 140754334040102) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 25841275035655) (lf 900815593925050414) (lf 25841275035655) (lf 25841275035655)) (node (lf 12101532530700077023300) (lf 8264916051025648255006) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136904835899561) (lf 1144031965311123542) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162407) (lf 1130534363923857512) (lf 3162407) (lf 3162407))) (node (node (lf 130304812884133) (lf 900825483422752832) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448841) (lf 7379472340983537303592) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260479568) (lf 16844783624) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3539297) (lf 140753863868424) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 140751447654420) (lf 286739)) (node (lf 131403384938639) (lf 1135012667535679552) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 8264952085320225423400) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 17181138952) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3020005381) (lf 138551552508028) (lf 9076843027138708570180) (lf 3020005381)) (node (lf 11585104751533025017898) (lf 774711504548495400) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353237) (lf 8265006130714777223212) (lf 16980353237) (lf 16980353237)) (node (lf 17249018103) (lf 114359611818006) (lf 17249018103) (lf 17249018103))) (node (node (lf 34636696838159) (lf 783720904101576748) (lf 34636696838159) (lf 34636696838159)) (node (lf 1728707) (lf 963880281084444744) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1135007173736103988) (lf 7315693605) (lf 7315693605)) (node (lf 3416479) (lf 936856485035114564) (lf 3416479) (lf 3416479))) (node (node (lf 2751782949) (lf 107214598996020) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 9371756724247253647390) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 9150539929242110165056) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 1130538762775740532) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 8707610890496253411364) (lf 7158066364012550996100)) (node (lf 532521) (lf 954875284275494988) (lf 532521) (lf 532521)) (node (lf 12617996332616565440534) (lf 9150449844055423057960) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298276040563618513076) (lf 1062934733606715404) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1171471) (lf 900806791725080606) (lf 8707908152260916215888) (lf 1171471)) (node (lf 9224227824150015983770) (lf 900814493138354220) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2089183) (lf 9371954890327439704108) (lf 2089183) (lf 2089183)) (node (lf 1711436586065756220) (lf 1130517866685792292) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 319523) (lf 918828892922937388) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 1135024763506229334) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 9150593965840568942644) (lf 7986815079) (lf 7986815079)) (node (lf 3211535) (lf 1130517868967493702) (lf 3211535) (lf 3211535))) (node (node (lf 7046897705) (lf 1135006070465912884) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323589) (lf 9298023791147809767454) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598572) (lf 9298122893429356281928) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3293511) (lf 936839987327189000) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 95667175669795) (lf 1153051257985663012) (lf 1105927)) (node (lf 64324987412501) (lf 1144030866671910996) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711950549) (lf 9371900844932887904296) (lf 16711950549) (lf 16711950549)) (node (lf 136905775538359) (lf 1130531059349127182) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11745222791) (lf 774711505823563816) (lf 11745222791) (lf 11745222791)) (node (lf 16980091061) (lf 1116988374764159022) (lf 16980091061) (lf 16980091061)) (node (lf 2105569) (lf 7379562416274619760686) (lf 2105569) (lf 2105569)) (node (lf 141304358953199) (lf 1130512369261789222) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125905692598437) (lf 1135014320024813612) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 8264898036627138740254) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 1117002670965456968) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 1130533262801600592) (lf 3522845) (lf 3522845))) (node (node (lf 11745452171) (lf 123157516910627) (lf 11745452171) (lf 11745452171)) (node (lf 13624729743) (lf 9298122870339612098590) (lf 13624729743) (lf 13624729743)) (node (lf 17114718383) (lf 85221546491912) (lf 17114718383) (lf 17114718383)) (node (lf 3391835) (lf 1044943972181000200) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188989884648439812) (lf 112163273441356) (lf 1044949469739221048) (lf 1188989884648439812)) (node (lf 1107989974220161190) (lf 1144052852273938467) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 7084360466799689891884) (lf 2056413) (lf 2056413)) (node (lf 9150697582724241866934) (lf 138004279394324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704425477) (lf 900827139132686376) (lf 5704425477) (lf 5704425477)) (node (lf 12819226783) (lf 116560447537236) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 9298077843139431333934) (lf 1892547) (lf 1892547)) (node (lf 141304224555201) (lf 108862053597240) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10847144907794593103878) (lf 918841538044854318) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614661) (lf 6641611579735509680158) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425576) (lf 1144050657008795768) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326247) (lf 1130538761970434152) (lf 3326247) (lf 3326247))) (node (node (lf 1062952877763674276) (lf 918841539252813888) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206733) (lf 9297933724652820332584) (lf 15101206733) (lf 15101206733)) (node (lf 16443662547) (lf 108859906113544) (lf 16443662547) (lf 16443662547)) (node (lf 3342691) (lf 1153029266142167052) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 936838887815544854) (lf 1138821)) (node (lf 1071952929991475342) (lf 1144019866924638272) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1531287650685304900) (lf 900819992307105832) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 139104664576181) (lf 85221546557452) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95117487743115) (lf 878294296917508126) (lf 1153052359644790852) (lf 95117487743115)) (node (lf 1548443) (lf 900812294115098664) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 7527172396562072010796) (lf 6510338135) (lf 6510338135)) (node (lf 16712114409) (lf 130852286480406) (lf 16712114409) (lf 16712114409))) (node (node (lf 999903581552459918) (lf 810742501865848876) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 46734412128261) (lf 1144024266179592264) (lf 46734412128261) (lf 46734412128261)) (node (lf 107598678076773038304034852) (lf 7822284277342989189172) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3547567) (lf 1062957274601717828) (lf 3547567) (lf 3547567))) (node (node (lf 2751782921) (lf 878307492533633076) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921869) (lf 954863187164561438) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 9298122889031309770816) (lf 8389501005) (lf 8389501005)) (node (lf 3522881) (lf 1044913185854963720) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 1062939679261130788) (lf 2483101701)) (node (lf 7717953587) (lf 1008918479804039244) (lf 7717953587) (lf 7717953587)) (node (lf 16577650887) (lf 7822320299542938452008) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 1098963530625744908) (lf 2023543) (lf 2023543))) (node (node (lf 1215988393071165446) (lf 954849988058832926) (lf 8781713142954398154832) (lf 1215988393071165446)) (node (lf 532541) (lf 1008900884195442732) (lf 532541) (lf 532541)) (node (lf 193520556818512) (lf 7822230230848925761582) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304224653533) (lf 1130533259848810532) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368227) (lf 954870334929666092) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1144037460319125600) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 9372080995515052818484) (lf 7449927751) (lf 7449927751)) (node (lf 3277077) (lf 1130533262130511942) (lf 3277077) (lf 3277077))) (node (node (lf 11342758052) (lf 1144021519816441908) (lf 11342758052) (lf 11342758052)) (node (lf 130305886822541) (lf 7896107270340352737310) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 9371900864724097204300) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3457353) (lf 107756703383560) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764803079) (lf 107214464483380) (lf 140748628885542) (lf 4764803079)) (node (lf 64324987297813) (lf 1135024762163740739) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040021) (lf 9298275998224501112872) (lf 2040021) (lf 2040021)) (node (lf 136905775440055) (lf 1098963530759962638) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 114908697059469) (lf 878297596123529256) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362592287) (lf 864790094165835828) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 8265006131814288850990) (lf 827427) (lf 827427)) (node (lf 9445881521099734106334) (lf 1130531060959739942) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413499013) (lf 810743594935025710) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 6420241643651337650206) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 1117004869988712524) (lf 8121032777) (lf 8121032777)) (node (lf 3490079) (lf 1130537660848177232) (lf 3490079) (lf 3490079))) (node (node (lf 3020251149) (lf 136351656640547) (lf 3020251149) (lf 3020251149)) (node (lf 1071978771065159878) (lf 9371954882630858309662) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 909421) (lf 16844488712) (lf 909421) (lf 909421)) (node (lf 3539291) (lf 1107999865461932040) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188989886728839172) (lf 117657408552995) (lf 1108015258624950328) (lf 1188989886728839172)) (node (lf 1107989974220161190) (lf 783713206245113886) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056415) (lf 8264952087519248678956) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 138004682096660) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47830836371463) (lf 918841537642201128) (lf 47830836371463) (lf 47830836371463)) (node (lf 1441187619047702584) (lf 138550680092796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 8265105211006091182126) (lf 1925283) (lf 1925283)) (node (lf 1157564758855778496) (lf 127553751547960) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 100616656707719) (lf 1008901980485435427) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035271) (lf 7527055295275178770462) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020815994978472) (lf 7896107289032050409536) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3457327) (lf 1130534364192292972) (lf 3457327) (lf 3457327))) (node (node (lf 1062952877763625100) (lf 963875879145439267) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724066449) (lf 7084333443002902364200) (lf 114912724066449) (lf 114912724066449)) (node (lf 9224480056519836713138) (lf 127553751547912) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309929) (lf 9076861010750892507148) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1098992666072973334) (lf 1138823)) (node (lf 4362461229) (lf 954873085252239432) (lf 4362461229) (lf 4362461229)) (node (lf 16443482325) (lf 1116992774421282856) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028021) (lf 747682759690207244) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112709673787525) (lf 878297595452440606) (lf 9002947965552190685254) (lf 112709673787525)) (node (lf 1564827) (lf 1008898685172187176) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 8265060173910305767468) (lf 6376054815) (lf 6376054815)) (node (lf 1040507) (lf 1130494776941264932) (lf 1040507) (lf 1040507))) (node (node (lf 12953313425) (lf 100067102187564) (lf 12953313425) (lf 12953313425)) (node (lf 97926681115941660810297348) (lf 1135019265948090444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 9298023803242437673012) (lf 15638241445) (lf 15638241445)) (node (lf 3227913) (lf 1098986071620747332) (lf 3227913) (lf 3227913))) (node (node (lf 57727112241161) (lf 954862082686738484) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 1135007172259708958) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 9371954901322555981888) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227973) (lf 127550328324104) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 107212988088350) (lf 8560226089090658467876) (lf 4630618117)) (node (lf 16308936883) (lf 963886874261880899) (lf 16308936883) (lf 16308936883)) (node (lf 14430150857) (lf 9371846801737359360040) (lf 14430150857) (lf 14430150857)) (node (lf 66528440279127) (lf 738675560569667598) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 96216999387271) (lf 1008893184392585246) (lf 1153056758496673872) (lf 96216999387271)) (node (lf 8389107765) (lf 810743600102408238) (lf 8389107765) (lf 8389107765)) (node (lf 23623114832) (lf 900819992709759022) (lf 23623114832) (lf 23623114832)) (node (lf 9445872513900345000124) (lf 140748495478820) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29140078370853) (lf 1008900880973979692) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736542807803314182) (lf 6346436652957855711262) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 963875885588070464) (lf 6912794663) (lf 6912794663)) (node (lf 3277079) (lf 1107994370387132486) (lf 3277079) (lf 3277079))) (node (node (lf 15570641062) (lf 109963377180707) (lf 15570641062) (lf 15570641062)) (node (lf 8707854109071898132620) (lf 8265060166213724373022) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 9298167936022699835476) (lf 8523735143) (lf 8523735143)) (node (lf 3457357) (lf 129749620293640) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617434119) (lf 105562780467235) (lf 9076861025044543668262) (lf 2617434119)) (node (lf 1098981675319574692) (lf 1117015865977405536) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2040009) (lf 7084333445201925619756) (lf 2040009) (lf 2040009)) (node (lf 135805995245751) (lf 91269867290644) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1204243) (lf 100066832744483) (lf 1204243) (lf 1204243)) (node (lf 8523341855) (lf 963869285968166964) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 7527172397661583638574) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 1130534359494672422) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412490009117514285188) (lf 864786790262095907) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 7379472335485979164702) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 1135023666544738388) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227941) (lf 140754334384208) (lf 3227941) (lf 3227941))) (node (node (lf 59926403915789) (lf 138551552819324) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978771065127054) (lf 6420241649148895789096) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7315726417) (lf 137999715434504) (lf 7315726417) (lf 7315726417)) (node (lf 3440993) (lf 1108013059601661960) (lf 3440993) (lf 3440993)))) (node (node (node (lf 5033287691) (lf 123154966773827) (lf 7674737355146901635140) (lf 5033287691)) (node (lf 66524816023593) (lf 900806796556959774) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728667) (lf 954863188104085548) (lf 1728667) (lf 1728667)) (node (lf 1693419988264583272) (lf 17181138964) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302683) (lf 1008898681950724136) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 954868683783176256) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 9371954891426951331886) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 130852286480440) (lf 3195139) (lf 3195139))) (node (node (lf 127005875364007) (lf 1116988373153112110) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012101) (lf 9150368773764572102686) (lf 15638012101) (lf 15638012101)) (node (lf 7449960523) (lf 9371846814931498893376) (lf 7449960523) (lf 7449960523)) (node (lf 3211577) (lf 1130538762238869612) (lf 3211577) (lf 3211577))) (node (node (lf 3154436111) (lf 1008911880586788928) (lf 3154436111) (lf 3154436111)) (node (lf 5839167571) (lf 8264925063722461151272) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867061) (lf 138004547862536) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408241) (lf 1153012773601722382) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 548869) (lf 3309941) (lf 1153052356020912142) (lf 548869)) (node (lf 96218744414351) (lf 1116999922857476160) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 7379508369780556333096) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187077582389300) (lf 138005084798984) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1155085) (lf 138548129792035) (lf 9002947964452679057476) (lf 1155085)) (node (lf 516157) (lf 1116979578671136798) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 7527136367765052981292) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554793) (lf 107762541953046) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 19059408916) (lf 1144006675268616232) (lf 19059408916) (lf 19059408916)) (node (lf 1614019) (lf 1144019868133081152) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 918834391621926964) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 17181925432) (lf 3318163) (lf 3318163))) (node (node (lf 8486322021408760414342) (lf 1144009971319816227) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328511995280900106) (lf 8264952079822667284510) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726059) (lf 9298077853035035983936) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 1130538762373087342) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3506557) (lf 747687701855387684) (lf 1335435)) (node (lf 4362444841) (lf 1135017070347386952) (lf 4362444841) (lf 4362444841)) (node (lf 65426781003799) (lf 7822284270745919422504) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461493) (lf 936833944040112140) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 918828891648401546) (lf 107214598815774) (lf 9076861042636729712710) (lf 918828891648401546)) (node (lf 1400987) (lf 810742500590780460) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 9371900847131911159852) (lf 1827031) (lf 1827031)) (node (lf 2056427) (lf 1130512369127571492) (lf 2056427) (lf 2056427))) (node (node (lf 15101075601) (lf 900814488306475052) (lf 15101075601) (lf 15101075601)) (node (lf 117111747289221) (lf 1135023663994601556) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 8265060178308352278580) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 140750642700356) (lf 3195149) (lf 3195149))) (node (node (lf 57728185999397) (lf 1008913530995081268) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124497688531386380) (lf 7896071241543333707806) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130307497500845) (lf 9298077857433082495048) (lf 130307497500845) (lf 130307497500845)) (node (lf 3211591) (lf 140748494503944) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 94568939913260) (lf 1153035864822644772) (lf 13221601413)) (node (lf 1482805) (lf 1135023662652096579) (lf 1482805) (lf 1482805)) (node (lf 1761481) (lf 9298077839840896450600) (lf 1761481) (lf 1761481)) (node (lf 13798705064518622167126) (lf 1130512367651176462) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 10671480971) (lf 1144001175226966046) (lf 9076897092324469669996) (lf 10671480971)) (node (lf 12953559213) (lf 954858788178526254) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 1116992774823936046) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902398014) (lf 882796796832153638) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274414894044026257412) (lf 1135001672419213347) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512007) (lf 7527028273677414498334) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 954873084379824200) (lf 16577847527) (lf 16577847527)) (node (lf 3440925) (lf 1044949473161969744) (lf 3440925) (lf 3440925))) (node (node (lf 11745468587) (lf 116561320263764) (lf 11745468587) (lf 11745468587)) (node (lf 16040845521) (lf 9298113863140357341214) (lf 16040845521) (lf 16040845521)) (node (lf 17114718439) (lf 9372063005305799114848) (lf 17114718439) (lf 17114718439)) (node (lf 3359063) (lf 1107993268392067080) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 109964250185800) (lf 140750642249784) (lf 13356032135)) (node (lf 135801968418983) (lf 1135043458626453624) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 9150368781461153497132) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968363734) (lf 114359611818004) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3556941843) (lf 864783491928686632) (lf 3556941843) (lf 3556941843)) (node (lf 12819292335) (lf 105565331259456) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 7896125293534955274286) (lf 1876131) (lf 1876131)) (node (lf 141304358969537) (lf 107762541953080) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10846892702916925472774) (lf 900815587818102830) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12101532526851584983048) (lf 9150359766565317345310) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 128108474212521) (lf 1117015865104990304) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211559) (lf 1099005862830047336) (lf 3211559) (lf 3211559))) (node (node (lf 130303739076749) (lf 900827140743299136) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 7527046293573482151976) (lf 6510223437) (lf 6510223437)) (node (lf 1990771) (lf 107762541953032) (lf 1990771) (lf 1990771)) (node (lf 3162467) (lf 6125057699778824273932) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548883) (lf 3309943) (lf 140753058463764) (lf 548883)) (node (lf 131404458745999) (lf 1135014321366990912) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 9297969753449839362088) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 17180876808) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5167489029) (lf 139647641436195) (lf 1153049061109858372) (lf 5167489029)) (node (lf 1564861) (lf 783718703803252776) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 9150449846254446313516) (lf 16980353229) (lf 16980353229)) (node (lf 16712130793) (lf 127553751547926) (lf 16712130793) (lf 16712130793))) (node (node (lf 1288081174635470870) (lf 783720897659125804) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1613893) (lf 1008916277358231624) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1144014372990861364) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 1130517868833275972) (lf 3449251) (lf 3449251))) (node (node (lf 31338833174565) (lf 864790088797028387) (lf 31338833174565) (lf 31338833174565)) (node (lf 1925323) (lf 864791194616987678) (lf 1925323) (lf 1925323)) (node (lf 8389501035) (lf 9298113881832055013440) (lf 8389501035) (lf 8389501035)) (node (lf 3408193) (lf 140753864188020) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 3408255) (lf 1153012775078117412) (lf 1089541)) (node (lf 1369129474180087848) (lf 963882476215304259) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14430134471) (lf 9298023796645367906344) (lf 14430134471) (lf 14430134471)) (node (lf 9298276040563618382004) (lf 1130533258238197772) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 25840603750411) (lf 900827138461597726) (lf 8781695128555888640080) (lf 25840603750411)) (node (lf 1548349) (lf 918828891647868972) (lf 1548349) (lf 1548349)) (node (lf 1826975) (lf 9298276000423524368428) (lf 1826975) (lf 1826975)) (node (lf 1711436586065690684) (lf 1044925283906158628) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 352291) (lf 918828887084392492) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 1144031962760986710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 9298167918430513791028) (lf 7047274567) (lf 7047274567)) (node (lf 3244303) (lf 1044943975603830854) (lf 3244303) (lf 3244303))) (node (node (lf 7046766601) (lf 1135014320561684532) (lf 7046766601) (lf 7046766601)) (node (lf 114912724033677) (lf 9371810767442782191646) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 9150593976835685220424) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3342663) (lf 1044926379994693640) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006706695) (lf 95668451541038) (lf 936839987327336486) (lf 1006706695)) (node (lf 31339638464533) (lf 1008923977362178134) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843413) (lf 9150593959243499175976) (lf 1843413) (lf 1843413)) (node (lf 140204444672231) (lf 1062934733740933134) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11745353871) (lf 878296496611885096) (lf 11745353871) (lf 11745353871)) (node (lf 16980091053) (lf 1135002773273673774) (lf 16980091053) (lf 16980091053)) (node (lf 17248821457) (lf 7527136368864564609070) (lf 17248821457) (lf 17248821457)) (node (lf 141304358887647) (lf 936839992360697894) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 99517145063557) (lf 1144008871808172067) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 9150341752166807830558) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1144024268729729096) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 1071971070926241872) (lf 3359007) (lf 3359007))) (node (node (lf 15772016811) (lf 123157517459552) (lf 15772016811) (lf 15772016811)) (node (lf 16040681615) (lf 9371909846634584522782) (lf 16040681615) (lf 16040681615)) (node (lf 1144045712696983726) (lf 85221680726024) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3440987) (lf 1107994367903711240) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205152082650513412) (lf 116557896908835) (lf 140751447654456) (lf 9740205152082650513412)) (node (lf 135252682399922) (lf 1144052856904466556) (lf 135252682399922) (lf 135252682399922)) (node (lf 1810587) (lf 7379508371979579588652) (lf 1810587) (lf 1810587)) (node (lf 9372063017957162926262) (lf 129752774836244) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5704687637) (lf 918826688060915747) (lf 5704687637) (lf 5704687637)) (node (lf 17114325167) (lf 117659959165014) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 8265096203806836424750) (lf 1892515) (lf 1892515)) (node (lf 1157564759124410592) (lf 108859906113592) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 100617059377319) (lf 954870335063883822) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512069) (lf 819750800296624158) (lf 13490512069) (lf 13490512069)) (node (lf 1049465172316979368) (lf 1144052856032051324) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162411) (lf 140753058881640) (lf 3162411) (lf 3162411))) (node (node (lf 1062944631225090188) (lf 954868679756480547) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 9371720700947792756776) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 138001997414408) (lf 16577880275) (lf 16577880275)) (node (lf 3457381) (lf 1153035863212032012) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 891803990382395414) (lf 1204357)) (node (lf 1071961176664260750) (lf 1144021520621748288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1531270608053633044) (lf 918834390816620584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 134706483601589) (lf 137998104690700) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 112709673787531) (lf 878296495940796446) (lf 1153055658179723332) (lf 112709673787531)) (node (lf 2056381) (lf 918826692624613416) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 7822320301741961707564) (lf 8523620447) (lf 8523620447)) (node (lf 17249018089) (lf 138004682096662) (lf 17249018089) (lf 17249018089))) (node (node (lf 1302673) (lf 810742495423397932) (lf 1302673) (lf 1302673)) (node (lf 55530505150469) (lf 954875280852942924) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906709733) (lf 7896071253637961613364) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 1130533261996294212) (lf 3383707) (lf 3383707))) (node (node (lf 7046766631) (lf 900818886352986164) (lf 7046766631) (lf 7046766631)) (node (lf 59928551710789) (lf 963870386419318814) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389500973) (lf 9371909865326282195008) (lf 8389500973) (lf 8389500973)) (node (lf 3547567) (lf 127550328307720) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 107214463729699) (lf 140748494667812) (lf 4630585349)) (node (lf 11289920812058490978322) (lf 1117004870861127756) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 135804116164807) (lf 8265042157312772997160) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511283) (lf 1130537656284774412) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1215997189164187654) (lf 954870333990141982) (lf 9076861048134287851600) (lf 1215997189164187654)) (node (lf 8389140541) (lf 1116987275252531244) (lf 8389140541) (lf 8389140541)) (node (lf 193520556818512) (lf 7896017207143898185774) (lf 193520556818512) (lf 193520556818512)) (node (lf 139104664527069) (lf 1071946881670430756) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1400995) (lf 963864884029186092) (lf 1400995) (lf 1400995)) (node (lf 56630687899719) (lf 1135043455203901560) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927719) (lf 900825490804768832) (lf 7449927719) (lf 7449927719)) (node (lf 3293461) (lf 1071965573368102982) (lf 3293461) (lf 3293461))) (node (node (lf 127554691580068) (lf 105565330604067) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898132676) (lf 9150485867354883948574) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 9298167931624653324364) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 108856349229064) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1543626759) (lf 12214992931) (lf 8560172046994641551398) (lf 1543626759)) (node (lf 134702322573477) (lf 1135024766928781398) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711950537) (lf 9372062974519473537064) (lf 16711950537) (lf 16711950537)) (node (lf 136905775308983) (lf 140754333843470) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14026940559) (lf 810740295393411107) (lf 14026940559) (lf 14026940559)) (node (lf 8523358271) (lf 900818891184865332) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 9150449847353957941294) (lf 843843) (lf 843843)) (node (lf 9445881521099734106302) (lf 1062940781927301158) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229502117) (lf 100067236405294) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 6641602572536254922782) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032745) (lf 1144026467752984652) (lf 8121032745) (lf 8121032745)) (node (lf 3522847) (lf 1107999867945271376) (lf 3522847) (lf 3522847))) (node (node (lf 3020201997) (lf 136351656640579) (lf 3020201997) (lf 3020201997)) (node (lf 999913480043151502) (lf 9298275992726942973982) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7449944145) (lf 10402054152) (lf 7449944145) (lf 7449944145)) (node (lf 3318163) (lf 140751447654408) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006739467) (lf 117657408553027) (lf 140753326932024) (lf 1006739467)) (node (lf 35737953542185) (lf 810734804009386014) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826971) (lf 9297969755648862617644) (lf 1826971) (lf 1826971)) (node (lf 66528440393785) (lf 134150821412884) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1252017190627065862) (lf 963877533915988008) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 17248559295) (lf 139650191720574) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 9150548926545760272430) (lf 1990851) (lf 1990851)) (node (lf 1157563659344150720) (lf 138004279394360) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 127005875314855) (lf 1008901980485607470) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012103) (lf 7822203200455068467230) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 8265042170506912530496) (lf 1925227) (lf 1925227)) (node (lf 3244337) (lf 1099008061853302892) (lf 3244337) (lf 3244337))) (node (node (lf 1433647) (lf 963875879145463872) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 7379481348182792060968) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007157) (lf 127551604064264) (lf 2007157) (lf 2007157)) (node (lf 3342697) (lf 1153051256375050252) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 140751447654422) (lf 1204359)) (node (lf 385069) (lf 963880284506996808) (lf 385069) (lf 385069)) (node (lf 16443416773) (lf 1135007172930797608) (lf 16443416773) (lf 16443416773)) (node (lf 136905641205973) (lf 85221546852364) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 112711552868493) (lf 810734798842003486) (lf 9076734941847163109446) (lf 112711552868493)) (node (lf 2056383) (lf 1116985076229275688) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 9150503889449974857772) (lf 8523603999) (lf 8523603999)) (node (lf 1007723) (lf 90170355810340) (lf 1007723) (lf 1007723))) (node (node (lf 15100797073) (lf 107214598930476) (lf 15100797073) (lf 15100797073)) (node (lf 97926681115943859833552900) (lf 1144026465202847820) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 9371810779537410097204) (lf 16443613413) (lf 16443613413)) (node (lf 3260681) (lf 1130537660042870852) (lf 3260681) (lf 3260681))) (node (node (lf 3825541157) (lf 954870335466537012) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 1144014371514466334) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 9298276011418640646208) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260741) (lf 90163711868936) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 92369916657704) (lf 8707800041680603316260) (lf 2483200005)) (node (lf 12282388627) (lf 963886881576763476) (lf 12282388627) (lf 12282388627)) (node (lf 16711868629) (lf 7822338313941447966760) (lf 16711868629) (lf 16711868629)) (node (lf 69826975260759) (lf 747682759824424974) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 9731956871) (lf 1008913529518686238) (lf 9076861061328427384936) (lf 9731956871)) (node (lf 499757) (lf 100067236249646) (lf 499757) (lf 499757)) (node (lf 1843423) (lf 918834391219273774) (lf 1843423) (lf 1843423)) (node (lf 9445872513899808129212) (lf 140748495216676) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 55528894275589) (lf 1008913530458210348) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821732469624815622) (lf 6420223629252828135454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1008911881861857344) (lf 16040927463) (lf 16040927463)) (node (lf 3293463) (lf 1130538759688732742) (lf 3293463) (lf 3293463))) (node (node (lf 15570641060) (lf 109963377180739) (lf 15570641060) (lf 15570641060)) (node (lf 8707854107422429315212) (lf 9150503881753393463326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 9371954912317672259668) (lf 8523735087) (lf 8523735087)) (node (lf 3490125) (lf 17180327944) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764917767) (lf 105564056191040) (lf 1153052357631524902) (lf 4764917767)) (node (lf 134153036538034) (lf 1135030259721961507) (lf 134153036538034) (lf 134153036538034)) (node (lf 1117015867253227720) (lf 7527055302971760164908) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 140204310323415) (lf 16844783636) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1543675923) (lf 100066833752104) (lf 1543675923) (lf 1543675923)) (node (lf 12953575607) (lf 1008905282241953844) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 7822320302841473335342) (lf 1892581) (lf 1892581)) (node (lf 141304359002361) (lf 1098969578946330662) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8412526037914533249156) (lf 864786796906020910) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 7527046288075924013086) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 1144030865799495764) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260709) (lf 1062977065811017832) (lf 3260709) (lf 3260709))) (node (node (lf 130303739125925) (lf 139650191573059) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978770662473870) (lf 6641602578033813061672) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 893033) (lf 91269867290632) (lf 893033) (lf 893033)) (node (lf 3473761) (lf 140753058463752) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597722763) (lf 123158389719136) (lf 8560181070686570725444) (lf 9597722763)) (node (lf 1405158271937314856) (lf 918821195066474526) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 2056395) (lf 1008906383632629804) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164280) (lf 17181925396) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269907) (lf 1008913530189774888) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 963875883037933632) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 9298276001523035996206) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 138004682096696) (lf 3219847) (lf 3219847))) (node (node (lf 127005875298439) (lf 1116999921649516590) (lf 127005875298439) (lf 127005875298439)) (node (lf 15638077641) (lf 9297942726354516951070) (lf 15638077641) (lf 15638077641)) (node (lf 7449960491) (lf 7822338327135587500096) (lf 7449960491) (lf 7449960491)) (node (lf 3277113) (lf 140753327317100) (lf 3277113) (lf 3277113))) (node (node (lf 7449468967) (lf 1008911876090257472) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 9297942731852075089960) (lf 5704933395) (lf 5704933395)) (node (lf 66528306044981) (lf 130852286480392) (lf 66528306044981) (lf 66528306044981)) (node (lf 3457393) (lf 140747018272782) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90119) (lf 3162487) (lf 936838887815544852) (lf 90119)) (node (lf 131403384971431) (lf 1135012667535654947) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134419) (lf 7527082322370501181480) (lf 14430134419) (lf 14430134419)) (node (lf 112434528969722038816768052) (lf 135250333057032) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3020005387) (lf 138549405024380) (lf 9076734940747651481668) (lf 3020005387)) (node (lf 1007677) (lf 1134993977180651550) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 7822284272944942678060) (lf 16980386013) (lf 16980386013)) (node (lf 16712130805) (lf 138001863180310) (lf 16712130805) (lf 16712130805))) (node (node (lf 19059408908) (lf 1144021519011135528) (lf 19059408908) (lf 19059408908)) (node (lf 1630403) (lf 918844284810657864) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1008906384169500724) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 891820488761327684) (lf 3326211) (lf 3326211))) (node (node (lf 8486322024707295297670) (lf 1144009971319988270) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679563) (lf 9150395795362336374814) (lf 1679563) (lf 1679563)) (node (lf 16040943819) (lf 9371864829330008408128) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 140753461534830) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3539325) (lf 7674593222366639472676) (lf 1597579)) (node (lf 368681) (lf 1144024264971190339) (lf 368681) (lf 368681)) (node (lf 65426780905495) (lf 7896071247040891846696) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 1044920335097200652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 918828891447050372) (lf 864777994370547742) (lf 1153051260267364422) (lf 918828891447050372)) (node (lf 2056363) (lf 100067102031916) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 9150593961442522431532) (lf 17114587351) (lf 17114587351)) (node (lf 2072701) (lf 936838892849070116) (lf 2072701) (lf 2072701))) (node (node (lf 123158188507280) (lf 900827139401121836) (lf 123158188507280) (lf 123158188507280)) (node (lf 125907840311429) (lf 1144030863249358932) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369543845) (lf 8265096207105371308084) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 140754334285892) (lf 3244301) (lf 3244301))) (node (node (lf 57727112224777) (lf 1116991671687995444) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531337228) (lf 8265006123018195828766) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 139104127393965) (lf 9371864833728054919240) (lf 139104127393965) (lf 139104127393965)) (node (lf 3227975) (lf 91263223513096) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221798021) (lf 94567664214060) (lf 1153049058962374692) (lf 13221798021)) (node (lf 31339638579221) (lf 1135023667417153620) (lf 31339638579221) (lf 31339638579221)) (node (lf 2040023) (lf 9371864816135868874792) (lf 2040023) (lf 2040023)) (node (lf 13798732086116386390102) (lf 936833944174329870) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 11745222795) (lf 1144021518340046878) (lf 1153055660864077932) (lf 11745222795)) (node (lf 16980123837) (lf 963865987433283630) (lf 16980123837) (lf 16980123837)) (node (lf 17248821457) (lf 1135007173333450798) (lf 17248821457) (lf 17248821457)) (node (lf 14093884496544365527102) (lf 1130511269750145062) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99517413531813) (lf 1135001675037114412) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909063) (lf 7822176178857304195102) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 963880283634581576) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 1130531063778312272) (lf 3473693) (lf 3473693))) (node (node (lf 11611234443) (lf 117659958689859) (lf 11611234443) (lf 11611234443)) (node (lf 16040730767) (lf 9371900839435329765406) (lf 16040730767) (lf 16040730767)) (node (lf 140203773452463) (lf 9372081019704308629600) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424599) (lf 140750642249736) (lf 3424599) (lf 3424599)))) (node (node (node (lf 108862792384647) (lf 112159850332195) (lf 1044943972181000248) (lf 108862792384647)) (node (lf 135802505322663) (lf 1144050653250650179) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 9297942734051098345516) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968363702) (lf 138002668584980) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 5704425491) (lf 878307491728326696) (lf 5704425491) (lf 5704425491)) (node (lf 12819292319) (lf 109963377770568) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 8265060175009817395246) (lf 1925351) (lf 1925351)) (node (lf 141304358772929) (lf 107760394469432) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88859811084653856798556166) (lf 900827139535339566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532530700077023240) (lf 9297933719155262193694) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835670185) (lf 1135030263614505056) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227943) (lf 1130537662458789992) (lf 3227943) (lf 3227943))) (node (node (lf 130304812884109) (lf 918839882200645667) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223433) (lf 8264916056523206393896) (lf 6510223433) (lf 6510223433)) (node (lf 7986913395) (lf 138001863180296) (lf 7986913395) (lf 7986913395)) (node (lf 3195235) (lf 7674584201973245181964) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342711) (lf 1108015258624950292) (lf 77978150488493595035746308)) (node (lf 855780147877691534) (lf 1144019866924613667) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 9371756729744811786280) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320629) (lf 17181925384) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5167751181) (lf 139647641436227) (lf 9076861041537218084932) (lf 5167751181)) (node (lf 1548467) (lf 810740301567524904) (lf 1548467) (lf 1548467)) (node (lf 1135030266232471756) (lf 9298023798844391161900) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141303956283625) (lf 138004279394326) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1288081174635470862) (lf 878297596391964716) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 46734412161093) (lf 1117002668415320136) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 7379562419573154644020) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 1044942876092203076) (lf 3482023) (lf 3482023))) (node (node (lf 22542605918217) (lf 864790095440904244) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663115) (lf 900819991636017182) (lf 1663115) (lf 1663115)) (node (lf 7315742797) (lf 9371900858127027437632) (lf 7315742797) (lf 7315742797)) (node (lf 3440961) (lf 140754334679156) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 3441023) (lf 936838887815708708) (lf 872488965)) (node (lf 1466419) (lf 963882483530252364) (lf 1466419) (lf 1466419)) (node (lf 16577650899) (lf 9371810772940340330536) (lf 16577650899) (lf 16577650899)) (node (lf 9150688575524852891828) (lf 1071941932861472780) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 25840603750407) (lf 918821190502998046) (lf 9076843033735778336848) (lf 25840603750407)) (node (lf 4362575925) (lf 954857688666898476) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 9372080991117006307372) (lf 17114587295) (lf 17114587295)) (node (lf 14020088513050675347516) (lf 1130531060825522212) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 417827) (lf 918841537910636588) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 1117015862554853472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 9371954894725486215220) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 1130531063107223622) (lf 3178773) (lf 3178773))) (node (node (lf 57728185999369) (lf 1144013269854748707) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323533) (lf 7527172388865490616350) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 9298276015816687157320) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3408201) (lf 1062940778772611080) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1543577607) (lf 107214061830190) (lf 1044926379994841126) (lf 1543577607)) (node (lf 64325255864357) (lf 1117010363385823299) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711852233) (lf 9298167911833444024360) (lf 16711852233) (lf 16711852233)) (node (lf 140204444672215) (lf 1071941932995690510) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 6420178585566483398790) (lf 783718697226534947) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564735) (lf 1144009972528431150) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 7822284274044454305838) (lf 843877) (lf 843877)) (node (lf 141304358887615) (lf 1130517866820010022) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125906229469349) (lf 1144021519279570988) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 9297915704756752678942) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 954875283403079756) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 1130534362313244752) (lf 3408159) (lf 3408159))) (node (node (lf 8633859947400709554314) (lf 123157516910659) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966907023) (lf 9150593953745941037086) (lf 14966907023) (lf 14966907023)) (node (lf 7449976937) (lf 137998238859272) (lf 7449976937) (lf 7449976937)) (node (lf 3473755) (lf 140750776483848) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740205152082650513412) (lf 116557896908867) (lf 140753058463800) (lf 9740205152082650513412)) (node (lf 135252212596902) (lf 756691608480841758) (lf 135252212596902) (lf 135252212596902)) (node (lf 1827027) (lf 7527082324569524437036) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 138004547862548) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10182981059645083369476) (lf 918826693899681832) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17114325151) (lf 123157517303904) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 9150539919346505515054) (lf 1990891) (lf 1990891)) (node (lf 9482770506747171569856) (lf 114359611818040) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 96218610196615) (lf 963865983540813870) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147973) (lf 7084333437505344225310) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 7527172407557188288576) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195179) (lf 140754334580840) (lf 3195179) (lf 3195179))) (node (node (lf 1062952877763674252) (lf 954868679756505152) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027399313) (lf 6641611585233067819048) (lf 14027399313) (lf 14027399313)) (node (lf 16577880243) (lf 114359611817992) (lf 16577880243) (lf 16577880243)) (node (lf 3178857) (lf 8781695091172493295628) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1044942872669356054) (lf 1335429)) (node (lf 1071961176664227982) (lf 918844280247222307) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1531287650685304852) (lf 963870387090407464) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 139104933028069) (lf 738675560435449868) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112711552835723) (lf 783713199668355102) (lf 8560226107782356140102) (lf 112711552835723)) (node (lf 1564851) (lf 954855489643642920) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 8265042159511796252716) (lf 6510338079) (lf 6510338079)) (node (lf 1153058410315284712) (lf 17181925398) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1581215) (lf 878300894926897196) (lf 1581215) (lf 1581215)) (node (lf 97926090784102505085681668) (lf 963882480107700300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 8265006135112823734324) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 1071964473856475204) (lf 3178761) (lf 3178761))) (node (node (lf 31338833174537) (lf 900827139937992756) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 1008906382693105694) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 9150593972437638709312) (lf 7315497005) (lf 7315497005)) (node (lf 3178821) (lf 91262015422472) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 136352529055779) (lf 7674728330355460833316) (lf 1409392645)) (node (lf 12282405043) (lf 1135019269370642508) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951430) (lf 9150485872852442087464) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440377431) (lf 140747891376140) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 96216999387275) (lf 963857187447791646) (lf 1153051260938453072) (lf 96216999387275)) (node (lf 4094074925) (lf 1135001673762045996) (lf 4094074925) (lf 4094074925)) (node (lf 23623114846) (lf 8264952088618760306734) (lf 23623114846) (lf 23623114846)) (node (lf 9445872513900345131228) (lf 1098968479434702884) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1466531) (lf 963877534184423468) (lf 1466531) (lf 1466531)) (node (lf 12027736550504451858498) (lf 1144050654458658936) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 918839889314283584) (lf 7986798663) (lf 7986798663)) (node (lf 3162391) (lf 1130534361642156102) (lf 3162391) (lf 3162391))) (node (node (lf 127554691580068) (lf 105565330628672) (lf 127554691580068) (lf 127554691580068)) (node (lf 8117504253868195217548) (lf 9298059819944828796958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735147) (lf 9371954907919625748556) (lf 8523735147) (lf 8523735147)) (node (lf 3375437) (lf 114354578456584) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2617368583) (lf 12214992963) (lf 1153029267886997542) (lf 2617368583)) (node (lf 134702859460773) (lf 1144031961552699459) (lf 134702859460773) (lf 134702859460773)) (node (lf 1843401) (lf 9372080988917983051816) (lf 1843401) (lf 1843401)) (node (lf 140204310421719) (lf 90170355646484) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14026940557) (lf 810740302842593320) (lf 14026940557) (lf 14026940557)) (node (lf 4228243487) (lf 918833289694380084) (lf 4228243487) (lf 4228243487)) (node (lf 843811) (lf 9298023799943902789678) (lf 843811) (lf 843811)) (node (lf 9445881521099733975230) (lf 1130533259983028262) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905692565637) (lf 100067235618862) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 819749700784979998) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047028777) (lf 963886880704348244) (lf 7047028777) (lf 7047028777)) (node (lf 3178789) (lf 140751448268880) (lf 3178789) (lf 3178789))) (node (node (lf 7315234853) (lf 136352529563768) (lf 7315234853) (lf 7315234853)) (node (lf 1071971074081079438) (lf 9372062969021915398174) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 909417) (lf 16844505096) (lf 909417) (lf 909417)) (node (lf 3375457) (lf 1062977062656868360) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2885787659) (lf 117660831580246) (lf 140753461166136) (lf 2885787659)) (node (lf 66524816023605) (lf 100066162507806) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728715) (lf 864791195556511788) (lf 1728715) (lf 1728715)) (node (lf 66528440295481) (lf 138005084798996) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10256777031044682629126) (lf 1008898681950502947) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17248559293) (lf 900825488254632000) (lf 17248559293) (lf 17248559293)) (node (lf 1990819) (lf 9150593962542034059310) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 129752774836280) (lf 3162371) (lf 3162371))) (node (node (lf 127004935774343) (lf 1008913530592428078) (lf 127004935774343) (lf 127004935774343)) (node (lf 14027399365) (lf 7895990176750040891422) (lf 14027399365) (lf 14027399365)) (node (lf 7449976939) (lf 9150485886046581620800) (lf 7449976939) (lf 7449976939)) (node (lf 3195187) (lf 1130537662727225452) (lf 3195187) (lf 3195187))) (node (node (lf 3154468879) (lf 963877535526600768) (lf 3154468879) (lf 3154468879)) (node (lf 1008921229187940496) (lf 7527055300772736909352) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 66528306159669) (lf 138004279394312) (lf 66528306159669) (lf 66528306159669)) (node (lf 3359083) (lf 1153055654421626892) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 140753058463766) (lf 1335431)) (node (lf 4362461225) (lf 1008916280780783688) (lf 4362461225) (lf 4362461225)) (node (lf 1098999269653364932) (lf 1144014372185554984) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205941) (lf 882790748511567884) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 112711552835717) (lf 878300893987373086) (lf 1153035867104346182) (lf 112711552835717)) (node (lf 1466539) (lf 1134999474738790440) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 9298077842039919706156) (lf 1843423) (lf 1843423)) (node (lf 2072827) (lf 137999715598372) (lf 2072827) (lf 2072827))) (node (node (lf 1581201) (lf 864785690750451747) (lf 1581201) (lf 1581201)) (node (lf 117111747322053) (lf 963886878154211412) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 7527172400960118521908) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 1107993270875504708) (lf 3293449) (lf 3293449))) (node (node (lf 2751766537) (lf 963869282075697204) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162573) (lf 7379562407478526738462) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 9372062987713613070400) (lf 130307900154029) (lf 130307900154029)) (node (lf 3293509) (lf 936838887815544840) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 92368640958504) (lf 8781587017975575740452) (lf 4630683653)) (node (lf 16308953267) (lf 1008922877850550356) (lf 16308953267) (lf 16308953267)) (node (lf 1761493) (lf 7896125290236420390952) (lf 1761493) (lf 1761493)) (node (lf 69826975162455) (lf 85221681070094) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 96217938927759) (lf 1116979577060089886) (lf 1153055660595642472) (lf 96217938927759)) (node (lf 8389107757) (lf 864786795630952494) (lf 8389107757) (lf 8389107757)) (node (lf 15101321425) (lf 954863188238303278) (lf 15101321425) (lf 15101321425)) (node (lf 9335178535360133824700) (lf 140754334023716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88253503491431971867082756) (lf 1116987273641295907) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736550504384708614) (lf 6641584558137745408030) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1116998272918945856) (lf 16577798375) (lf 16577798375)) (node (lf 3326231) (lf 140750777180230) (lf 3326231) (lf 3326231))) (node (node (lf 3154485291) (lf 109964250497096) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 9371864810638310735902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 9372081013107238862932) (lf 17114718443) (lf 17114718443)) (node (lf 3391829) (lf 891820483057057800) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4765048839) (lf 105562780491840) (lf 891820483057057848) (lf 4765048839)) (node (lf 134152566751396) (lf 1144037459110920259) (lf 134152566751396) (lf 134152566751396)) (node (lf 778323) (lf 7822203208151649861676) (lf 778323) (lf 778323)) (node (lf 140204310323383) (lf 107762541953044) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3422740499) (lf 107214598897704) (lf 3422740499) (lf 3422740499)) (node (lf 12953575599) (lf 1116991673299042356) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 9150485876150976970798) (lf 1925349) (lf 1925349)) (node (lf 141304359002337) (lf 1107976778201088038) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526040113556504708) (lf 878307492130979886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 7822194193255813709854) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 1008923976489762902) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309861) (lf 1130533264412213352) (lf 3309861) (lf 3309861))) (node (node (lf 130303739125901) (lf 139651064447102) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 819749701456068648) (lf 1712209) (lf 1712209)) (node (lf 893009) (lf 137999849668616) (lf 893009) (lf 893009)) (node (lf 3490145) (lf 1108015258624950280) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11476787339) (lf 136349106503715) (lf 9076689904751377694788) (lf 11476787339)) (node (lf 1405189058732695604) (lf 954849992085504030) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1663131) (lf 1135007173199233068) (lf 1663131) (lf 1663131)) (node (lf 1693419988264484920) (lf 90170355646486) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1269899) (lf 1116985074618228776) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 1008911879311720512) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 9372062977818008420398) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 138005084799032) (lf 3227907) (lf 3227907))) (node (node (lf 6715398561535624495238) (lf 1135002771930857507) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044949476249747652) (lf 9371729702649489375262) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 109412288176133265261412394) (lf 7896125303430559924288) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309881) (lf 140754334613612) (lf 3309881) (lf 3309881))) (node (node (lf 7449468943) (lf 1008913531800387648) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 9371729708147047514152) (lf 14430150867) (lf 14430150867)) (node (lf 66528305913909) (lf 138004682096648) (lf 66528305913909) (lf 66528305913909)) (node (lf 3482023) (lf 1153049057485979662) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p38023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b439087890f5a0bfc80991ed2422410a912d1bf204d0a0e90e82832447410c29b91c2a4430c6c81b428380a64874036871f0faa1dfc346902f05060bc490f8533207e411426586cb0de5487e90e91c2a4230bfc82292110a6640fc365866908420ce2908c2ff067a108433486cb242148760189006a43704ac8dbd1b700e148660fd8166a42f014c90ac07124271c843c487ad237d48462e9903ea41f19e4128918d23c5483600880210a461074197520b8e2e01ba904c7d50ed1481e27785cca40b00d418c520389fe156a8fed1fd0ab548062ad91ff900647f68cb87eea3f707f40b351f98b5647de2778628a3cb1c843c487ad1005201e12880ee8c870bfc19c427fa026410c2108f9f009e04cc1838eab1d4e1294403802d200e03742168447087e110407c873b0e7e1cf43fc87890faa1c74407877f04fe148c1948387090212342d991e504b20a34136911f031201a213fd0071d52410412f85e70cea094469586450c8609fc298849505aa45c2403c4a5208610847cf83071d563a9c2168447087e1104195832f070e148c28c8481208240ec24685e70cea14ac0d78645100e205c3bc828305e21bd482251f58bd2148c27d51efa3da47bc07c51f3806a01ba8f8c34d06da156c28190369fcf00cc0178fe6a3df47843d451ed8a6e109c19e51eba3ba014c3f991e980de09c63ea871e84df09bc14b8270a3cf145c349856ea31f04a48c751e58c5208ec2d951e38256478a3b3c7670e5b202c39651e38a5e016c0b451e18ff21cea131c14d04bf098c147825ea23f019488f512b85da44aa8efc3790a3215a2318c6510e6918b61c383d48b6718c4270862c8b5f16cc26f85ae81030f6c1e98081019d4776296855aa3b7149c0af51d98bd218aa8ebc2e504d1475627b802aa3a7137426f85cc83b7205c3d18802828304a401c81db028119b603e80ce8cd319a4274866c830f04cc2a68186a3a30b7c897478790660a2c3ca8786a39f01f405151cd81fe028a8e5c4010be5200640c8800a39304d40e3802aa38f1b2c2e651c5900646a403851c380a646b28e0c01f09f546fe29d880385fe0cea0a2c50f028a18243ae87f9100546f611b82aaa3770a4c15281e8a37304cc2a484faa36f05a48dac7930e2d2b668da8ae10bf22b628dac5fb0bfe2c928d9c06d0eb31d648d8c8190e311dd64058774a35f1e4c3f751ad85fe0cec8d5c06d23531e8c40b8716a34f0d841aa8deca34b071410751a39dfe093473b47c1902a1f028d0c5cb019e0f528cfc4fb0d4617b4240519d86f615a28cdc53d0ad52076354870b903a1c2c409c7d9096d1c363868812a3330bf418c5197902e1e8a8cac46d08fe0eda8c9c12902811aa634c86a88bd71a8c2f5519185fa140c1ad83188bd717ac240518f849a141401e8142a31b0a043b188170ef101fe0e2807f019d02a631386ba814b12a40894013814a004c054518b89120c7c1db51898d42129c33086d6a1d30a2414290e8a30f188c30884faa30b1a6c31c86c2a3070afc2cc86aca3031f7c3f087908d7b1a8417184a10dce1b5c2a282c7090e1af42c09174a2fb12848be517f8d3e122c30c86bea2fb1a84373917b85c61b628bcc48d0d7945de1c686a5095616fc36c82990b1145d634f86bb0d7a17a428e84fa8dfb1c6437dc00f0dfa1bea8b9c6a10c921b5c23785f2a2e312e4363916f90521f5a8b6c2ed0db545ae28c8328a2d3146c0d8856ca2cf14140a0473585d21b52382c7050e694596219834aa2c712c4093420580fe08140675161847e0aaa8afc4890775457618383730a820d2a8adc23704d5456688b877a8db71a8436d477d8ff21df28abc3050262011c01551558a3e0ec41945153891212028a8c8190e61453e1618126a29b1c14402514b9ca2393c24051498a4e011c19651478faa1e7a88bc8190eb11d862f4866a8e131c243b0408381fe020a3a6d1170e9945162a3854f0421450e242838707d60eda8a0c149005544ee1e1913aa26b44d43a6513f8b6a085238ac74d0e2a44f63eb84b8a2770f0410a51398d42061c2a4854d0db544de0998186a26b20ac3eb513389de18aa898c0cd225f071410a512da23212e2895c6a10956172c36c51298266153c0c351278f361c9e40587268e671ccc07751258ff21cca891c69f0d79448640c8798a23f153c0c2511d8fae1f1641587c4a2371d0c3ec5119a1b61f6288bc82b1035445638687c6a2271e7c3ea875ea22312341de510f858a43d236ac6a10da944363cc88190fe1442e1118ac0a2130b5416c8ccaa20f16042d55105838a0842881c53f0ad144060e285a5029607aa2b9c4dd0ccd15c62b884dd0ae543fe38888248ffb02142c590f48e1f1c3c3fe50fd857a43a287dc829103543e686d90f1857243c287bc135026e0aaa87ac1c503dd43ce34f82cd0b4e1afa355c6990d5543c634c85fb0d5543be87082f28edb1e343a1c81f0e851be637c876d038543b60a382c903d143ae184830b090143a62ca86aca1cf08dc872c1c505920aaa871c2291555438686d878ca1bf0b4465d50dd8eae1e4e40b87628e271c4c3c947e58df21f9426d47738ffe1dca86dc81f103943663c590d790561d3286ac8310ea71f843a94829905620a2869c08503dd1d2616481ea8e231c443a450d1956a023c58c50cf85660412866c49705a60432865c38d07a5) (ReplayFast.packedGroup 6 0x1cde28e922e8e5314b44014003800601b238fc03100dd0cee063802a850704ac8fd427f84fe111c13f833b1f3e401c22d8031205e0c1c14181ad2026013c38f835f206e1cdc1a5854722e11c7e1838283035a01bc38f87d50ed2175c394903f0a8e0d2a394c28300ca018c81391f11ff109fe7cf82830e520d7c81b834d067640ec0d6902f0f3210cc8218677183609fc13747999f3e0a0c394835f206e0d3419d903b035a401c81783070506404c39b834b0a96153c821826f0cee306a39bc28300ca4834813920f20811ca67cf903b0676401c8178283035a46dc8098031050606b4027806f0e321c8440c87890f321fd439490430cee40f461b472980620a0c0d6804f00de1c5c40b87370e521c6440c879901ba0ccc75486330a9640e48ce90271ff204cc822806503060db40fa80f901ea40dc24d82fd0a060c6c05a83fb00f610a423187c7102a1f3281ec283035a0db481e903707220bf42819204a0730a0c297871f0faa1da48ce9038a3e314bc90c51b7888a10cc61b86772085467614183d122e140e690c8ff886770cec81c47638a5a47fa19dcf9f00a60a0c1ac852d05fe1d8c19d5045850630dc33c86772082410c82285e90a9a19943659170a21b44348ee503d850614ac8f886730bba175c8229041207a40fc28e85810d6216a28b8c5d7207d40ee141855103791e8e2e5916c8ec70a0c1ac81ad0f46205c38b91b68e631d8c40b871700d10f3e1e7848087b7065c02885390cea48da19cc49522e10a0e8ce8f9f2076404c027902f243a06a414180690e3220643988339200d002e298800a850740ec1ed8283069a1cfe2a0856888e30e1c24043dba33a1cfa1ebc3d708e20f6a8ced2292075181e28684110c0d459605a8781902e1ca239fc73f20710ce628b90410a3240dc8b2803f06711cfe39f87811f3d1f9e25590ea8f03409c817805f05060d3481d8353036640dc28c856f0a7e410c91890128e7f3e7c81d8543233a0a0a322c82b0f020a2a005c5770c8a202440788190f121f9c39f84db001603e2918c427243a06a480387f981ba03e4034873b8e761fe438e519d86a640dc403c51923390ce606e880685070a0c19c806500c63fe47cf804b204e40bc0cb9230a42715049095231825607ec03891b502c90ce61418339207548660958193243148562f48664a2cb146428b9165206d47be28a80728f3b133c40147338e421e243d6864286733e7c81c9013067240bc025921d06f6116c2228451206e48c490e82ff0096150c80380dd0e66410c21391ee8e67401c817924f242a1e7482087f904a21044399524fa00e4854820850d08220c6a90ac5170bd218bc314866b046e0b2c12c43399f3e40bc81c8339242948c68138197235548560259013242a409c2a182ff243a479c03590410e321c8440c87890f321eb48f690430d1a15bc27e8519206e48c418d5215832e485219cc04b20260bfc0c48f9f243a01bc39087890f5a47b4821868d0e3e1f543b4871910321cc4817900701ba493c077840d06720624025842108ba0484573922702e6409a927c68d0a7e0944927428385063e7a88fc133223d494e3b380b4a46f48ac2f38645246e1daa928c65504dd493e82085170ad10cbe182832ea49b200c3d3c0b50e5a1e9a925c291041d492640b8736a43f0c14022921ea48f0e1c1ec524581ba03e2921c4eb09da00aa904d2090f554906029806ea47f14dc4015221860e1454022836f243f0ecc19652138a3248828e2c4a5090146de90e806ea35746ac8df516588224102755c3070a7e0dd48b2443d8a66200a141d03b0506484c21e4ea78a8615aa21ec4d3099e10f48138051236d141e3b188170e2e01c221ec5430a0e40f48e2921f20720c1c7558ea706ea1a4c1a59041094a10b421e850d206e45ac8aa83a9090148f60298802a44b192427d4507a38a141c91251c589fa48f48e2426789561b6a132c26504ce0aaa91ec54106ea15a291dc4cf2385471681c8053099e471290fc4cf243d0a0e9098282a4730dbc2b652378f12203a91ac8190fce136a323c53705fe47b421387ab0c8e1f54406514d8a2a06242b54185826606123cfd14d0f3d48ce38c806aa4531a548225213835240ba908c053242601aa141d03b24220a0a912d0410d1e4112911c12b00a248a2039c5810b5901c6038800100e548861b7856886330bf401a831a850740ec1419039243a1a349114283a05e40ec18c82828eff07442d64319a072014c90e806d0e3e1f543bf871910321e6418c82ff2446487428a8281048a48848208251200d48862f49220863340e48178053243a01b439087890f5a4894029921d00da1c6440c87990a86487433882ff0a2a467481b831b063210341c89233208619d482090450d6247de8fb85a8a467150c90e82ff0a2a19c48ce903706361034822922f208248c62089006a45f17a43588628850740ec9088282a45b073415551b1a3621e62908d013009e01c438b88170e6e4842915c12b245314e40b452118a820c1c1ba834b2026013c21080f901ba401a141d03d207240ec029921d00da1c7c3ea87692422489c8138543050619c439087890f5a0bfc80991ed2086487c299903f208a1b2c915816d0ad61384914522b85fe173427792298672108433252218c5e103420e9220a44f04ac29d8168a4230a0c3388053243a)) (q (ReplayFast.packedGroup 6 0x49fc82d52d1a5a2423c8619289214a14cc7ef92c9254e3dec7bc806125aa412401991c2a5ab011c1e752d3808a1f82968d0c3251242942998fdf254e4b2e01a91c2a5134b2486183c325950f3e0d8928887970f2c1e742838a6a0a0a964d00120e63f7c96492cd8062403a964d2c91fe63f7c861804d254e4b1c38c8717222e1e4c8cb92d120b6150c96990a5259a45248649049259e4b0486252d3a52210f2968c5350fa94b0612792c0a59f145c3478568a59b430c1b992cb8bb242d2964cfdf218607fc02692a7005e01d48b292c780d23f7a962c391258714448cc52af8a6a00bc95752c18a1e050a95fc533257b0d4c40151ed8a2247b295dc533257300bc8e152b78712162295ac23704d945668ac82808ebb1d7407752919fbe4a441a98045211d4ace34790c8a563146484752af84024ab603691b502cd45968b287168f9b1f3486252ab86de0cb2954c54f030546a68d48802a5233f7c1a6835706a64a42952c04d25494a9e83981a91fbd4a9621e91a9a35201aa951c6f725431c8c0485253a4a6416a94fc03903aa464a94ec03f049a050a0b4c05b02d14a6e292815ca53308dc172826ca52f0b2487a5295813a0ee2949c51b02b50ffe1ff91c4a50317842eb928121694a4685a908f0a321f82947c53d0ad14a2e94590bca51b14448c9911306354a2e2eb90c2a513150c28d818503060574817815aa50f149c0ae52858e4e1bfa941c52702b54a061e090c28ebb44943ae43bf8a5e066c0b343b9877211a41df527f8a76017c0fe9028a21b140c8869184a4fb48241c3846507a520ae105882aa4f70b9c136527981ba03d293bc60b09f549d63eb84b6a4e70b7417c5271896e1dbc3ec47a780b210f40ff87a6a4df08dc12c526d8a9a060a935c23f22f549a602a903aa4cf073427d52658bc209fa931c47508fe0f52900c52d0a064802930c4ad0225449e28480750076076404891272331497e29e85150ad54976347919ca4b70e1c1da525985d20aaa92bc4870d6d49562f486830f31494e8cb9178a49f12141da47d38b021f4a91bc5010cf2156a8c2c03b230948c6286831aa45f07ec0b352298efa003a913c037241f483c05a476783f61d9a90fd25302c9487629f86852429486e099802aa027404c8188195204948662679198a41f1cb437f5209870e0eda902c0750df547f628f9026a3f714f42b651f9895e044a8fac38b010547c67518ea5090147b61ce91988f3b1e748cc51eb8a2a15b28edc693083d472e02b81fb0a5e059a8dfc547069546de8bc9209231d46be34a8568a323074c123828aa30b0e748c8518380b243f2814d02922f1459e2b1868d0d2617cc27d513988de11dc1ea50fda2f214ec0fd9028a083436c3ca4767816a1d9c0b350298f5a1dac0b3501383560644814482b8a92060a3ffc4650ffd207e34a88069033449400748178a9e0d2a40ac5410695202e05686fa8fff11a41ea47f786b247aa3f6c1972435051609481448fd714bc809464780ba191a3f4c13322711f8618290408fbf01348f847d580a248623e9c30523e91f4617f91ec8f9f04a48b347cb8d32460a054c69f01511af635e917c8f9312648c246af8d321aba09fc129027d050e0948142862f0bf418b431d85fa0c720b5c12b02d505960958164867b0bfc19e41678256059a364c69b0d911b1634d86c48d871a6c36147958d3243f219fc2ff067d1ab634c86ac8d8f1a6c36347378d061cda3aac7950ea91d2e3ca874a8ee31f843b847bd8fc21f7a3c4c7e10f791c1e3c487068e431e2439047038faa1c0a3d5c7d50f551cf63ea873c8a271ffc28947bb8ffe1eea3d9c7ff0f651ec640a87b08edf207c3b7428b903e0a2a3dcc81f0f7115fe415857e8eef20ac3bb41c39016070a11ac81904691c0640c87008e4b20643924385902e0e1237bc8170ded15fe3fb857e8a271fb428944db8fd6136a3dac7e909b5118e3e984628f071f3c23147778f92118a3b8c7d108c51dbe3e58462870b1ed41c2428b8f060a2a11ac7770469070e3b881c28e031dbc0e1400f8e02003a37fc6ff001d1bde37b800e8e071c0c00747078e0e003a8cec6b10a3a47e221ec0590879463e02f9226a31304c48ed517b8d46472a0a0c50b028145e602f91be814b03ec05251718d3e45e20d2c1a5231d45ae350917aa2ab0c148aa5169860a45aa8a4c54322d10816030820481c703f407145f38d4617ca0e7c135039d1b4e35086d28daf1a8436b46d98d421b620c1c13303050606099818082bf04c40af415d826205720acc13102b1056e098815a82ff04cc0bf432b860a0caa198c3050661162635285888d771a7c35d46b98d3e1ae235bc69f0d6d0d2e183834a848704dc121440b8616102a089c0fb02251afe34f86bea2530b04355432d860a0cb2194c30506511e8e25587a2a1e70ba48c450e780ca44a2822c3052291410e24690f2a0830eb4196503f853e0a6413543378a5a0bfc8fe833683e71bcc30c86f083db07b414881f2a07b11a41ec478588c60a2c3c287d0a07701d405a50398b0216a281bc51f243d40be17290e68f0b1f843c2476b8f121daa813c38707751e662a28798a027066433b922b235e156a803c477086d3fe62568f9f870e0f4a754c4130fb21efe40f87be8feb042409347cd88220c6e17e831a82d304ac0b447c785960aaa3ccc6cb0cc9) (q (ReplayFast.packedGroup 6 0x11b401c83a11e0e177478785931e46252c35f92d1259e06241a68de5270f014c96a538389c60c149c181d9125e0e84750815b03624e162ee8f0ea707385c0ad81b127031774713490b81fa03fc487890b00554dfe0eb8e168153122c16580a8a6fb023c083537b82da06ea9bcd0ef0d59161e352858709014dde09a8133041d4dd60e58214a6e70c1418483b4a6e3184c31284faa6df45bc25b536d89d21374317536ba23612da9b4d11b09714d9e0879135a26a12da9b2c82921ae0b6c99d810f0b6a02ac1ee5007894a401c1ee5363892a125c5d642e185c20bbc3795361870e0ef27e8d0831fa20d4c84b535f86ba0d6c7ee535da1123f1c1b0908ca2b302f41a483d68b3345642cc535b82de06ca9acc1730365193e2e58212842f193c25386d68427085c14c8212a6af193c3d1535582da09ba9a9c66104d94d4668182771a954d3e0b6934da07e08429a5c51b02bd4d2686d92a6a68f15340c05345869218b29a1c2c722454d06030817ea67f447c1eb533d8b7a4cee16d849d0d8d0e3e2ff85550d01020e1c78082a40f13a490353398bda102a89fc0ab227d4cde255916aa66b194436b533382da0842998c1590a4a148435f45998b321aba997c61b0d754cb62da86c6a6570e3c05c8082a65305e48eb53278e061ed297ec49925f94c9616a86c4a647209c95353218576180c355531f828e08e412c531181324c4298dc1c50186172c98d531d838a4c6e1768214a63308dc98bc14704b14c562a18568a62716f43635311812600aa987c14703654c3611b825ca617147c19753098ee22092983c63304dd4c1624386ba8f131e241d153038a920602980c8290d8d4bfe20180e28f871d2c3e152fd8c721b1297dc1e90a42057297cc2c10b161ab297bc14725ea1ac40f552f5828e096a979c34709f54bc62fa825ca5df0184015501589c24052976c7bd09654bae04e81eea5d30b6c36292e7a1aa043a972c0850b1607ba966c29f03d54ac62fc86aaa54f17e48944419883212023c4c789104948e6410870d0d01456641187bb074943260f490c3839216a280ac4ef0b513ea6319826c9f3305b41074f978a36056202dd01500b6017c02e8f9680b740547d4805b1f314056027805100a6405285ec511253d42d60ce929ea14b146491c5073a582093c8ac505b8a2e4b42824c04d00d1403e94e8fdf8eb201c2104cfdf259a403c861820907a242947ef83c7216a0d5c95892a700d9403e861820907a242947ef83c7216a0d5c95890bd201e4a9c38c8717222e465c8bc880320b6133c0d8904920e600cc8648142a5b714ec0b347c78c5e18a411b87c6a5ab46cc94f52c7899e059a958d0c304124ac47ef50bd8412430c7ef90bd2563014c96350bd8412430c9638fdf259a3f7c85e83590a5a4794953806f1fbd494e01991b325bd403e10490c307a24ac47ef900f209200cc86182091056416c02892a72416494c85252d18a7a1a3c2b55253a4a64ac610490c31fbe0f448528359217a430c29e92b0a01f08248618fdf201e0d341e890a506b242f429e851b0ad9403e8618209201e4b1e1e890a4a01f3f7c807803121860824415905b00a24a9c8d55231882248c2929d0c3041220ac92952b38a4e0ddc969482b80c220aa940c7170f261f7a810c3c107754006021815a841340047ef804d0412416c807803120e6065c034902110171c5c92487930e3204ac0b480dd09aa05944059278a18b093409f508f8a4e4b523e6c19f0a1e094c0348759028513f602180d88413082485e90012186152427e908f20e61f34824837b22911f3686487cc89fb082485e8fdf2002013427e90c520e63f7c01a90c303524b1c38c91172582412428d91490362116c8cd44fd841242f480090c30a9241cc27e81b120921f3410490bd09fa06c482490732193093480744fda186145c27e4ff3836205727bdc6930ad11f367ef81a9006601340348719222e4b048628717232e050c2678511211e1f3496790c88f9b3f7c026836f069a4b4227ed2b323350826800928125b63f7c0d680710e32448486185491ef63de4104900f00621f34824804309fa05740ad92e300ca3fcc29690a4a5c7060c81781849fe74b6c7ef8065238642923e6cfdf25b606b40388719222e069483942099fbe01347f98075201e3f7c0d692db00e21c6488b8ff325be412401791212186152427e87cd25c60a3414c820903de060c008815aa5c74b6c7ef8ff3005e13f4861854925c6423c023815b05924a5c0f78181053e09b2971d2db218615247bd8f790a060c6c20890c504ae0954155826d040e06023e6d1211fbe00bc27e815d008e423c17e8503063603b407388d50df513f627e85270a4a1f3484752db9fbe0d6496d90a4a5c309c40345281a5c24a0485252e19fbe0d642969001009a47940c480711fbd4b6e86192db1fbd4b7e282929ea5bb149c0238330a5633f7c1a68353256215b296dc361078242d296cc4ef09be18ba96bc02f009a01b296ac047065d4b4640190a4886310c421684808ebb1d740a152c987224662945c36b25a5430e861928aa523076c3ab52898a320de496950c3a5924a9c8618fdf1ef63de494490a500a64b4494883531fe6423c017900f25ae1c6438b91170f260a0c82d806125aa41240ea813f049a41ca96bcfdf1fe600bc03452d1a1864a2485292a725a2) (ReplayFast.packedGroup 6 0x11b435f8beb0bbe164c13f8be5077a0fcc28c856c8eeb207c14982a503de11fc07e846d01fe455c28d8f97077a1dd40ec8ec11dca064c9c5477583b20a4c15081a90ee908b60ec881f03b60a4c15281ef08fe03f423682a101fe38fc0d4937f045a455c28d8f97077a1dd612e8be525a20e84791422d8a7a060c0fa81a903b20a4c15093951d761c6c82d8eb70eea096c5f4822d04ee2f729bfc81f03624dfc1e385df04fd4dfe71f881f0a7a07640ed802d1c764dfc03a93850e321c9404883a11d423adc8ef5385835200b48244eb78ce206a49ca871d0efa395c14082511d761a3c75b4e3f9c7e06c474e4e3f903e03f407f882b1d3a455c8a4834d1c7e3b94893c3a1224d4dfe14982a503de11fc23683bb01b209fc1cf8aac903f207c9bf81a90ba63bea40fc81f26ff174c6fe4f879bca011c6ec481f854a0a6c9bf8211042a076c01693a1270a142c2ee85d30bbe3d847178f871e9a150c1e18f3500a64b541a9881f1e2d4e86152829b26fe084414981ef08fe03f423680ff22ae0ef407f80fd22ae174c9d0539d9c3e0d4c9ce53a386fa479a9d0ce2f1e2e07641d08be5036217747b0539f87863d329cece1f1c420d741e18e24a70b174c75a537f83b60a4c15281ef26fe174c9c2539b892e4d9a9cac02d00d2013c73f538f9d420d4c7515387809e49129c2d1e91d6a37f49c38e2f005a067c54581410eb61d7c3939384a7170e845f2538584e24e1406a90491c9d4e169c28e2ea70f38bc016818902821d6c3af872704e237f49c193859e9a0e7c9c05383831211fc23a846d08f64124034914b00a60f0c79a53818122001c034537f83b60a4c15281ef08fe03f423680ff22ae0ef42e98f171c5e37f473883a103b22ab49bf814d18de03b464c811f08a6321464e82771df54dfe5f28193035a3b647b085430305486e219826c83b70a4c15281ef01fa03fc0ed93810262455c9ca802b24364e0c0ec937ea70711b423f83bd054a0a6c7158f712706084476a81fd011e25aa9c1c1b10bae3d7290dc293054a07bc9c080ff01fa04c4015846d08fe455c1de81db053624ac90d8e2b1ee23c4c1ce88491e924e0c48580d504294e0e0ff80d51c99486e14982a503de11b423f80ff01fa4e048ab83bd026200ac09c81db05364e0c108921b27154e060ed8293054a07bc07e829b01fe4e148f4892b27020854108813300560c149c3939101aa21229c3ce2b270e3ac29c0d1e901fa03fc485938b24363dc475881fd1daa04cc01584eb030606249c0521b921624ac23f80fd08ea03fc1cf83a127364e3c7a683d303fa0c1c90d8ecca73711fc07e847501fe43f4099802b060e0f729c7c0fd01fe03ec06783ef273600ac272832d271d4e6e182938f8ba63c5a9c5ce2b26ff174c71751e9a3d24dfc715538583b60a4c15281ef08fe03f414d846d01fe0eec1de8305005604cc108902121fa242c8f493851c5547a60ea81d91d6143f687e81ff03f63b6287ec47f08ea11b423d8e3d03fa452a810c0ff01f60fb406741db85260a940f7847f01fa0a6c23680ff23d24e2c0ed820f27364084098915700560ef4183938f1c36384470f8e2100ae43f41a98dcaa71f07649c7890aa0430a6c14982a503de47a40ed820f271611fc07e846d01fe4e140ec9021121600ac18283bd271f24ac1d08ec503f639029c2ce1b1c22385c0fd81d71215408614d8293054a07bc8f481db041e4e2c0ec9021273a4e3c0ec84e512560e8442283ef065a4e129cec1d9121613cc27684e50b9a088c422892107da0fbc495832d0ad20e843728f22a0430a4c15281ef2716076c14d91e9041e4e6c46584e508fe11d423683bb07aa24ac8109390a73747a49cd81d90442242a9cac0fd01fe4e529cdc1892739076e9c58293054a07bc8f4847f08da0f1c1dd81db03124e6c9cece1b0316065470b92931c4d4e6e07e80ff03b224ac9c8839f22ae3b340c5827e83b70f441e380fd01fe4e6c0ec892b27220e7c18291571d9a3ca4015827f0a76017c2728141065a1d5c1a681daa7370f1c9ccc5df1c494e5e8da806ca72b056c09884e300554e4e16982f2925703f407f892b125e00aa9c8d391073e0e6c70f53919c4a0e84785538da71a062c0cf8ddca71b3a640c98dd8a7170a4c15281ef23d203f407f8e2b1daa4e2c015813109ca3ac40ea818b11964e3478990211e6214ec71581311d6200e42729391065a0d348e18df8a72338ac0988eb103aa11fc23683bb271f0fb4422502188fe11b49c7902106594e3e1b781b6a71b0a4c15281ef1daa04c4758818b1c56075423f846d061a42f41de875712561e4c1ce8f49271a0f04798538d8a76017c9c6538b85260a940f791e91daa38ac23f846d060a0c1c1de8f131e6200ec29d805f27163ac40ea8511031624bc8c9839d0eae3d243c9938da45e0f1c726538b9daa0c1c798853b060a3c4c01d84e302b606246fc8353238547a607e80ff026600ac182830709c647a47158f131e6200ec9c38eb102b606240d88df91eba0d7c9c4c52d23854e1e9c0819f1bf14e061828f130a2200ec1838f311bf20d4c9c351e988da11fc18283bd2706075c4979389270211b423f8305077a075c49793891c3e01041838e210a16138c2a482930b2638dc4a586bf25a24b3c0c4834d2326372c3af805323d14e260eb850b09c60c1c18285490526)))) (q (q (ReplayFast.packedGroup 6 0x4ed23efc835274a1dd40d683c300e21c5c3c9924906e2175c727804d0fbe3b6440b84211ce2491474953b58bae3cd241ad3a50eea4ecc71f802f01fe03f48ab80070a4204c40d68581276a4e6417e8503078e0f047218075009a4b5c38c871722421e4c3c0831b23321f7c05a83911d9207d42d68549030605240a3802b1cc6039c07688350df54ed69d2877527664ed471fc0ff01fa455c70f85d71c5e00d471f53b38eea4e942eb93b31c2e38bc0198e3f878238fc71053b99c3e4e5628f9394a767175c3ba93a5035a00bc9dc81ad08fe11d4236847b07824ecc75a9253009a03548a553bb883a0ca23bac775230b1784712477588fe11b407f80fd0eea455c1db80070a424e9401781ad277616042d480710e3244848c285e11e163d5c91886b11ea14eee2f092658bae3d323bad3a50eea49929dcd389035a11fc23a846d08f647c492993b7809e3a228c2c0fd01fe455c73291851cbd4ed60178e3ea7670f0c1b882a505360a8410a8ac121fa153c89b921b102d4ec623f847507a54e969d293af8bae37f23d3c0750f4d4e969d293ab835637829d2c0071c164e946f28dcb27564e8a9d6c3d101b14eae01d83c11bd214b49d48e070a5a160428183c7274e373433980591c02200c28e86b10f4a16a489092c8a75316042a286cb078e17346e681f500ea016492653a7878e480402c8dcca74b001c15280fd052603fc8ab81e90bae37f42c0851f0b5a0eac9d1c5e11bdd4e8670586b10b554e661e08f06a72b0eac0394edfa72a15242a28edea72b3e0c2a68ed8a72316048dc538b9e763cfc39b8f38a6ff147c9bf538582a607a28eac0fd01fe13d48ea53818a3e0ddc9bfc3ab06594b860d1806e82b308b40ac524381fa03fc92152d18aea1f928efc5151ce9459600b80190a2a0a8423d8f878b0215a48b3856c92530d5c8e1452b86f60a4c23683ab23be08b42d781598d2a1aea003c00702b237e20edc0ab24c505660038293054a07bc0ed89291e2638ac01681591eba14ac7c38f3107a23f7e2eb8f709f0f0d7c71fc1ad271114ae0038293054a07bc0ed89291e2600b471581591eba0d7c0d68e4d25ae1c6438b91210f2646148e58f491daa175c7b8852b0782470c798452b8a5614b47bc8f3108660dc440b41599e2631bc0ac835306ba3cc47a483c107863dc47268e9100ea07fc0269165193131be0d48ef682b33c4c6378eb10a3639b471f87190e2e1c748908793232e1df49188f751f0e3f7c79891791daa06c42a18159048a3bdc94fc2810ce215aa7efc51b0a821a4c1ba8eab0ade08240d8922b1da93e1e0278e9098df067c85e875f04e201c4824835306ba31ba494c02d008e47a47588df91cda067c4948e3f9d223266027806898df393479883c31e9124a60cf8719222e431477b481f85260a8464c80ed04b231ba1fec0750121001e00383fd0af3177c6f743fd800e0a4c15281ef03b6207c6e48dcb03b200b423f846d01f60f7c71f830d05fa14241d083bd12522d7426483c71936373424b84b500ea1f5c04887230e4e0f043cd8de9063a4a7c37b83fd0eee15e41c24e3f83b6207c0038dcb005a3e1c0948fdf078237a417f929f078e373403a8e3ea53f01641e38dcca16b06746f04fdf8a163dee85a8de09c7f37443ab86f701ba3752116c5171ef5001e40f8007045a38841e09398845b001c40f81db1c7e38442ee8e270a7a3aec11683531c3e201c34a8e36845b00b42ee8e2700a601b438c87172242445c3c9822d1fbe06c470d853b245d08b670b850b04593f7e01680fd01fe455c70f8e130a1246649189391274638ca75dc1a91c3938fe01685dd1c4e0f1c71283571c7e06240c9882b1c3538fe029806d23861c64267853b222e386c41581b1045b47a48c98e16800f207c0ed8007045a38fc75d85dd078e392275dc053005a177475b8f0f008e3ab40cf814125c21d7a75bc353224d38fe01683c11e5a06b471f8719078e41247214e3f89fe11fc07e847508da11ec07f9121222e05048f891571e0e0e841af9198993b4b7c3af827107a241247234c7586c20f447964775833e3f7c96f422d800e177c2ee8f44800f207c0ed802d045a142c0cf929f0ebe09c43ba8e3f033e142c94f875f04e21d6c39381d9005a01a4003804d01220e7c63a4775845a207c0ed83c10eea067c285929f0ebe09c429e802d193a38fe0298068993b11b414986bf033e142c94f875f228e076401682a503de3ce464e8c9f8d2a3cfa64ec47f08da201c1de8f0707420c7464e85f9193d1dd60cf850b253e1d7c138875b0e4e07640169381033e142c016839f0eea38fc1a6837906de4b540298f289c7f0e4420e916898eb391c1e88f288eeb0e84285853d27221dd49678f228eeb067c1a6837325aa014c783422d903e14f40ec81db005a0a4c15281ef08fe03f423680ff045a1dd40c481b322ae146c0a683bd18ea38fc1d093911d8a014403487170f2648ac78f86851ceb0df42b44e3f831214f4149846d18de39d489192cf069a3adc72d8e5f00a238fa75bc0ed08a2326273ac29b05421a4c31585e904d631e263ac46d08fe0ef4149847b0d7e107c63a8c6f193e326430180ed1ce931d61d08ee51e36397c128859318e938fe284919917d346c40364775845a076440f8293054a07bc3ba938d15162fa428b92d11d752fa629e847f0526) (ReplayFast.packedGroup 6 0xa0c71790dd86ea43728dac06d236a0a0a8f6c71b00e638941ae87d51c3d1c6e38d8307016615043ea834d005e01cc23f846d076e43748f6939d1d9a0d74762539d80a21cc414151ed9e9a0d7478b50dd800e145415280fd052603fc2c085ad0ada07a40a4813100551c6e03980b30a82001c28a830708fe0a9407e829308da0a8423d80ff0faa0edc38d85810b5a16a40f48131005613ec0a4925f1f03182c2f986890d751c6e01785410e36014403687190e2e44843c982831e2e39c49188f8106ea08b2852d11323d91f5605980fd01fe455c0a2471b9d9a176476c41458a8206cc85240b380e61d6c15280fd052603fc7138df31e8a3b440c985d91ec202cc787915703d23ab40db81d5275a2a2a059c5d91ec201440c9802f073a0d7403687190e2e44843c99199099e1f549d940738eb602cc6f98145054a01cc14d83c3042a43747138e4900ea3d840ff804d005e02d4396871b209143760c4819325523b420a2c75b016637cc7138073000e03f407f8f2d028a3d8479685331be600bc787835300a646a20a2c51f22ae0eac0a28377277505167348ead00a600bc3e68f6481670514039847f08ea02cc2a083dc816705141528073052602cc0f480070a2a43749e253839c363b6476487a71c79437609880fd01fe0c1c1b9802b029215b2810c515052611b42b6857109ce1a4c34a86bb0b51207601780351c3d051607f8293054a02cc0f48073053603ec06a80cf27060842059c073000e051405990dd07d214542c582a50536408410882150a8615a49e480d5078645242a18293054203ec1f593cb273a4e3c116815903aa096c5598a7115522adc552849705660b4c9bc824f10394f2e8718af6a7930a4c14d869505f14086039800721ba0fa428a9021278a15048ae93c7888e15a29e2c47f08ea0f729e1c19303523b029c6d38d04460874554538da71a2a8a899d1330b554e361148abe9ca73ce47c0843d1ca543761be80070a2a16b42d784e7277d3e5e29991c29c6f38dc38c9117275e3c8a7bdc90b1c3a3bac7728e9d00a6144496a490b833e14ae0d48e9c828b14541d585ad09ce14aa059c0731bfa372c00382a5053602cc2d781451bba084429a90211b9a01d402b87670aeb06446f0414580e6001c28a8dcb016616bc2d584e707d215b407f80fd000e14542d584f309e200ac0d88048816737946fe8515054a0a6c0598145042214540a28ddd03fa0a6c1508de11c161ac470085751216157c29f8e0704d619d4662490b9bc204c46f2829308da11ec70086bb0aea242c0a68dd1083e10441288cb29217145407e80ff0056242c27882290b5a257c42786e907e615a22bac293054209747cb414585260a842a181b10ad63e5c30d825c816737f46ec90b50a2a37647bd80b3072216b42ba851103aa04a4353803b05fa0a4c15090bd0eae378470586b121ba380412d87e5049e14cc0a28de9061e0dcc63650dd8d6238042f38e071fcf1a248ef4f7b9bb214a42a185411bba4e346f481fd00be42f486e8166816714447bd851100761d7c8a393c3233101ce0598fe7000e160428a85ab0a7a01cc9e1c34d277f15a40acc29308da05629dec033005e385a039c0070a2a01cc1f480070b02145403985ab277a04cc29e829308da0a8423d8569277e1aec34485f309f64f061f68864a77f16ac149829b0d62182c17c84fb124e08a44f253bd8a7a0a4c23a829b08da4b7c1f485690dba1aec34286d6a75f067c85e4fe7800e02cc9ca875b1c4e37cc787802f27523f9c75690bd0a221d7c13893a525aa4b5c02993bca74b0d4c9d74fe79be614847f393a500a601349decf2d27670f4472453a58a4201cc1c893a9272a3c3c03687192242466426783c123863cb28dfc01926e20972059c0070eb60a9414981e90a423f9c8df93a50166389a9d7c3c11e5902ce07f80fd22ae3c3c1e08f2d05fa02cc9d4c1a91de502ce017805300da1c5c3c091970e320f1c72491c30c8601d405984d70df603c474653a5800e0a4c15281e90a7a4e9434691dea74b14f4003858108ea0a6c9d286d70d2a477a9d2c53d25be4e0e1be9148a5bf0a9414d85cd078e083a8dfc75b000e0a4c15281e90a423f9c8df8df2a4cb381c9d48e0aa37f14f429081310b020a6c150847b23be0df4346856d229209ac4df91669fcf03fc07e9157069a0f043ba8df30a7a38ce2b48c9f8d2a382a3bac34d0eea0d4c796853d193e15a23bac34d1e1e14f42b486951e451d6e00382a501fa0a4c07f87751c661d6c749915703d24e52749c3c1193a0d7c1ac9398993b37a41a88de48eb7001c71985810eea0d3415280fd05260a8423d80ff1c7e0c1428f915703d232746e58dd91bde075401c81a125be0d543ad8de90e4e151c1e891bf1b9a036421983fd108a0e4427d83290b6218442f94c9d81fe03f43ba8e3f22ae38cc0d6836106b238947f3827f193a3ca271fce3f06be0d847854e3f9bde0d6c6f24e339c661dd49d7836124c938ce3ba834d000e0a941498e3f03d24ebc1af83591d26385c70f8e210066147c1d583290786384c20e8e111c6601343e64e93835a0a4c150802f0bae3ad478b81d525be147c1d583290ebe39c420e82711f0209849c18e4f84a62f7271fc775275e03fc07e915706be20d62eb8f168fbf1c640344775a74a06b43ba93b31c7e00bc41a87df2712)) (q (ReplayFast.packedGroup 6 0x8444b8de5193a449c6fc85810a4217348dc86c10bca19643238e068ecf01240088021054a0a4c949876703dd225e6e5804900220a9414982a127020ddc90681ef1bf2374470081d92506376413090b51c9d042e0248dcb214a3754085817903b6012c44b8dd505fe01d402583ef07da02d4395923b249a1bec06e8dd0a49b00e401d8dd9208a379291dc33309ae04a49268dd9208a4524919cc9d1be5225e17f80751ba2037401b80b50e56215437d41db8666076a085c333015611fc23a83d507be01246ea82ff1b9601d46e4804b0992374406e8037241e03ec096812f12e6225c0808497096a042c32287d6a14b0ccc055806700911d9e2c0829b0542145492f91b90c9609b202bc0570ecd3e061aa835b1e0d3a762eb8e2e9c3f0c1c1e94c959c4e0754756492b83aa09fa09fc13f1c3d211e32a826c903f11fc23a846d08f638840ea91f08f3b39240fd8ed08eeb3a640fd8e3a8eb71b7435d452b869e3c3a09fc1d51d4102ce152829b01fe03ec06783d1042101ce19993b0809301cc09f8def00923ca4029881f1c4a1d6c423847f08ea0f4c1ea852b24223b34415879d031202cc13f452b80e6012409f8f291bde1d6c4238007054a03f414980ff069a0d4c1908f0b22ae07a209fc0070eb601cc02488470a2a11fc15280fd052611d407f813f072214ac40f83d307aa47bc0f491570eea1e74495839d1e0e324e9088ec4925738849088e1a903f03f407f93bd22ae2072295c13f07221d6c0398049108e001c23f82a501fa0a4c23a80ff1b960e746f2915703d24ba209fc0070eb601cc02488470a2a11fc07e847508da03fc09f8dcb1bd214ac6ec9157076e379401d834f276216042d483d51c161ac4700850d23321e5c8cb91791bba1e760d8882a8a570124039847f08ea0f4c14982a5027207a4003875b00e6012442385150b0214f48f785ab232a3e041bd84d3836615b2190c51509a504fe003875b00e601244238515054a03f414980ff027e0d341ab835d1e0e455c0f483211e6a134e2c0853d277e16aa190c47f08ea16d41e9413f80e61d6c0248847027e388475d805301fa03fc1908e1722ae207470f832380da1c64890923b23310c8602980070a2a0a941498139006607a403687190e2e44848cb92c31c3e1764717858123de16ac7c091791c3504fe3ad80730092211c003847f054a0a4c236802f0a5604e40cf90a503d204fc1db8f0723de4aec78b413f89a614ac14982a5027207a4024813f1256324c191881f0f3a398a09fc30505260a9409c81e900e6001c3ad8049108e145407e80ff027e00ac09984f30b561e740cf802f1d923cfc02886b125aa143c79c413f85260a9409c81e9033e00bc0248321064a32543ce8e6301da01c43ac813e8f3b067c0178053016514ae039875b0092211c003847f054a0a4c23a846d08f61e740f491f10a56014c0178515257601b475a87170b0247bc8cb93b28f3b134c0178073000e1d6c024884708fe03f423680ff22ae0edc3ce8f071d3a06240d88ec900a23b0603687190e2e44843c99199062e48ac286840d27153a7607f80fd0262285c5f28c3111e600ac0a98e63180e03b42288c3c942f06a4775479d80e600bc02480530f3a1eb4390806d0312064c0d4847f08ea0f4c1ea882b1d811e76029807301fe03f48ab802f0eb60124423879d035201b438c91211d3a06c450b4e9d88fe01cc23683b700922a5406c847f08ea45e440184cf07a646644158ec4942f45e440192191d891e7602980ff01fa455c0178ee5246644843ce44d380e6001c3ad8049108e075426993ad1d39134e50b8717232e1c640ea81d1005e01cc003875b0092211c28a81a9250a134c95d93ad1d6a16048f793b38b5646547c091791d313e06182853d01fa0a4c23682a108f603fc09991b900560c847c08568a75b074423f80fd08ea11b407f9157076e4ba68f783d289a744840ea80fd01fe3a8c8ab8f0705fa46642698e63010e4ba2942c0492509285e0248a17250b014c9db4a17805e01aa423c47f01fa11b407f8e271be63d14796802f06ae0bfc0299285108e07547569157076e0dfc7878a17010e39a491992e9a2421bec0738316908f389c6f98f451e5a4a140298357005e11fc07e846d01fe211c756813122ae0edc1bf8f0f1926286401581531cd2347c076806b23620c5a423c05306ae00bc423528580a60d5c01780fd01fe0e7478791571d5a211e0cf80b3a4764b52024c0730eb601247a280b30bb23d82059c0730eb601246f98f451c4e03fc07e8307016604cc015802d000e11fc2368847076e3c3c1ce90a51d5a4a1441580d927522a52942c5810a4205242d650a586ba42949d74847800e16043ad80491c4e03fc07e8307016604cc0158073054a0a4c28f915703d23ab409481d50b5a39a46f98e27005a0e4419283d101b239245578847009a01d41fe80e72509051630585f280930dd405991490166051407f80fd060e04cc024802aa3db12749744145800e051405950dd85360a8438dceab04d905161b788170a2a153c9e340b380e602cc2a0830708fe03f423680ff0e3605148ab83b721b9051600380b30e361604039851508fe0a94149846d03d205141db85ac8e371c6c03987d59bde17646fe471ba78601cc0598541060e11fc236871b1c3601448f687d5076e207403687170f26) (q (ReplayFast.packedGroup 6 0x37e4019802f1d6238ac29387e096b72d6c0c487cd1daa202c0258c9d1bf12d6e6fc80ab0f9a3b546378f13101600440708f49054a0a4c14d820f032607ec54680d703de4a0c8f48bda8f9b135c6378f131016012c0708f4900ca3cc46fc83591eba4a2428c8543241a38ac7368f75005e15b40d887cd1d61135e6378f13101600440708f49054a0a4c07d8f7d1bf2372403080651c9a3cc47488f7101ae07bc715802f25ae01d438c8717232e2f8c0b784d716e22d6c10d811f173d2f8e5f1928323d1135e17f804b1f0e1bec26b91c29f0f03c43214f71901637247be8a9302e62b9a6e4cdf918de3c4c40580e11e92372472680d500c60eb4715802f1fbd37260558ed51bf23df4405804b01c23d240338f7101ae37247154f719bf23df46378f131016012c0708f49075a38ac95783c11ee13df66fc81ad1eba31bc789880b002203847a4928903120a9414981ef033e4a4c7584c6f9bf231bc4058f871bf200d40328f311efa012c00882a5052603fc03687192242445c85284cf0a5a46647ae839122923ac40f59193014e47a2852c80b1f0e01947988f7d259637e27c3cf7d101637e401a8f871fbf3b546fc8f310326012c8d54f879daa37e40c980351efa202c02580631c9a07ec8524f7d9bf20d4c01a8f311016008400891b71daa018c726804b1def064c64ec1fb193a4122405c00701c23d2406b880b1eba03847a48ef71e620f047ef43ad808a0eb48e64ef790163d740708f491ef20eb4789835101c23d247bc83ad1e260e444058f5d1bf2140c29680351dee46627bcc2a5052603fc0518013008607aa77bc0530f2e2fbe8cb92bc901737e40708f49000e4a2478980351dee3de476a819310163b540c980e11e920a9407e829305360a8407f830707860f042a08e4d1ee2086410088d10056010c8f38eb11cda3dd4130825317dd3de677b80e11e920a9414d8543030644ec77b80e11e92001c9448f131e620d4c06b8c6f15253bde0708f49000e4a247898035031239b47bc8eb10a223bdc94e87570ebe465c13890491c9a0f0c1e38f311ee2014c95f4f79831203847a492891e2600d407e80ff0262010c0d8802b1daa0c1c405c0511e620d4c8d540e19f0e39346fc804d10163ac4019819f242e01b438c87171dee445c8cb92c11eea038479891c3087a190c29b8f7108423de492a8f7c81c3202c7588df90066067c7c38e4d009a485c03687170f26038471582a5224e0114182829b236e3b5410781b3239607ec5fa836f1eb9485e7c38e4d009a202c758803301c238ac8938045069a0d847ae8519065e39b420e87cd1ee946de07e80ff02660194015512790163ac478985111bf20d748938e6d201e3bda893c80b033e3ac2727c1eb1c9d43662888041218b46cc8c94f879016038471583df054a0a4c0f580d11c9f11fc23680ff0026028402283b49017038471580fd01fe04c40218e4f1daa202c7c3915700563c4c1838f311bf200d49084f879bf2393c76a8f871e62202c0c992169f0f012c4058e4f1daa018c6fc8e4d1f0e3c4c01a81fb032642960368c9d993a1c5a7c3c0631016393c7c385e11eb93e1e7268ed5054a0a6c150836f041e09a40fd8cba9017393c76a80e11c56010c1a68f87009637e41ab836106ba3cc47ae8f131d22018c9068e4d1cda00c4852818910163262852c51b05260a8412e815c9f0f03847158043026203f407f915700560c1c789834f1e61393e1ef847f08ea3e1c0308e4e9fcf06bc0384f8781c238ac021813107be11fc07e847501fe00ac18383d501c238ac07f804307be11b423f80fd22ae0ed46e5c0d1239903860428dcb1c9a3e1c6fc8dcb1c9a0f7c042800700a2058403180e09f0f3b5403080489b9737e405583df08fe021423a8dcb0092393e03283d49b973b540c980851b960f7c23f846d07760d5c1b0835d1e623d747898519255600440034dcb809a3b546e4d2d70e2e07ec64ec79302c931d624e810e912f0d5c63a48199e9a0a0c766476785821ab2323d0d905e515e603292a88aeb0bc409341db86ae4aea070ced51e623bdc7a4853b06ae1fb201cc049007237340308dcb01c237e40ec8293054a07bc150829b04d22a9c06a85791bf1038607080490072373403180611bba0a9414d85751bfa08440fe85d903b637bc705853f1fcd15d602480391b9a01846ee857501c2012401c8dcd00c237740318de9236e0d342f2c515003e0084150847b0a7a3e1a070c0391b9a03846f941db9baa37a423a829b054211ec7038273086e109c66040e18bae17846fe83c71bdd00e602480391bd2019414d80ab054a083c6ee81fb01c2377414d82a11bc209a40c88bf08217206407740e1807237a40c4804900ca37746e58075009607ec90f4039815611fc23a833307aa03840c490a5021607fc6fe82ff1b9601d40248011054a0a4c1508039036237846f981db0a4e4e041bb920d03de09740af41db8a5a0ccc6f28c9d224e37e49d3867724c900e60248dd51b96012c6ec8dd100720754094818901ba1bdc3ab90c51bc103860248dd505fe372c03a8dc900960a9414980fb0bca07a46ec812903aa00e40ed83df216a132444b8be715162cec6f28497096a42f43eb875707da1bdc5f280e1072e1dda2f2c333015611fc23a83d5214a042c0ff8dfd03ea4c0c3b38df30a9201246ea83331b96) (ReplayFast.packedGroup 6 0x16041e0827f1ea21f3c28e877e9c4f0c1c8db8043054a0a6c70b8215037a15e270bc0ab1b93175c23f847508da11ec9cf914a912f019c44b8dc9005a00d401980310bc2038407f8be3014e079472b4dc98bc2385c6e48e269c570e4409f8be29c4f1a1407080ff1e520ebc29580d3014e390c0e881e5009a3a8c03687590f9d38760268e1d01a2390a70bc0e10b021a140088e2b1c2e0e4404d8e27224204fc2f08be29c57010c008868508fe11d4236847b03a2026471391170f9e37248f84e279c3a1c640364e1d81fe03ec0298051009a3b24721820b019d385e02180450d0a385c38c80709c2f1a1407091171c2e397c7508505028616b4129851d1e35385e89080e11b92398c9188f390a3a16b26fcd2910f9d225e0338897276a37263429388993b07440534bf583ca09fa5f1c3af07663c2a44bc0e1005a00d401985d7112d1e9e23f847508da11ec07f91f10f4e3c1a44bc0ff1e2e3ad43d3c3b306d707940534181805a470a058d28100d9019e024806700c202c463786850092019c03080b101c20dac0c087a7112e00bc74e48978092012c342806d0e2e1e4c1df81fd0092012c29787ed1df51e9e024804b1c4e3b447b0802f23690606024801117ea06045f18f2c83030d643d340b180ce0f1c024806700c20dac05881811e5a389c7688507805e48420c0c36b00ce02c434285070d0a0dac03380b1030214b48e1802f23090606342836b00ce01240308ec923c63a22058c8971e8a0d64794406786d6012402580210d0a0384058852100ce3cb47218e2100ea00bc3d392d70e321c5c39287930f02472c76480b503ea07fc79a85810a9246e40c081730b0211fc23a920707aa32542d483ed07d22b9a64ac581003e0084149846d1217236c40f917491b711d414d82a108f617cc35886d6830303842908049004216048dc8549003e0044150847b02ba056c0c081d10122481c1c886590b524dc42f947a786c23ca41a6835f12163c1a033c04900961a1403383590a5a4ae4296835923ca3f9c70e413f8a064662033ce8d01c23924713804900222f8c3d38f610b02012c342802f00da1c5c8cb80b10a420dac00f8021052611b43e880671ed215248dc813f03ea207c8ba858108fe11d42e685a907aa0fa432c83ed15cd207e2c091c6827f03840088be300961a14017806d0e2e1e0481d40b186d60124025868501c20a9414d80fb23764ef45fa806d0e321c5c88b9197103e0bfc09f81f5041e05e410a816f01623ab47138e491d1a04a496a81d500ea1bec2678b3b01e20cf2058c2ff0092012c34293bd00da1c5c3c09197237614b419e8c951c76385c73f8075016203c446d86f6992b012402586850a5a038492985e125964ee4712481f9e5a207c3e78ea2827f04fc34293bd01c20dac5fa9389009206dc0bb804b0d0a4ef4070836b17ea01b438b91970e32445c00f8ead1c4e392474690bd25aa1e9c3e88f0f0a1e3d847b487d38fa63d925fad1bb009200445fa835917c72f8c1ab8f4497eb3cb41b0835f1e523c1c9ca93b497c70d641a993811e1d04fe1b5813f27892a2e71d843d1d6904fe1b5926301c246ec9ca868515162a345ed881f027e0d4c1f78bf4951746ec5458223043a047c5f0479d8cc210da1b5c0490d0a0a9414d806500c6083c3ce91bb036e0dac06c8a8d15170874545436b809201943ce81b70536018c152820f0096004434280e107820dac5f18ed11d32386c64a8ec486d70dac9bf4be38092012c5f18f611d6a38bc78b8c9586be494a5f1d3bd2376012402582830ed209c40368be304022f6c09f835f19291e76024806503761e72637ced10bae3b625f7c36b12152f8e724835f1c81285e89686ac92170eac822479d8092018c032868512161e7487e8a1700c60d141e080d91525285e87e836107823b340fd8e4692170a6c0248063054a0194107804b01f62a3459e80d907de0fb41f883df208a2fdc5fd881d092e12d43ec8743092e2a340348717023e1e045f982b305a6041c9b3808901691a16070890b0d0a062401c8df30eba06846ec490b8d0a202e0d693a88d0b062423f829308ea11b428a880b0eba012401c890b0a7e4f0c0328061142e160492f91eb0d121a1435d85a916b70fa41ea4a178312202c3ae8039142e06a477d4a178312202c3ae803900924f0c0328a1716b60d348a44b5b8a660624405875d00723aec0178049009646a2485c18910161d7401c890b0a864f0a485c1890a2a202c3ae804900220574010803902620a9414d82a108f609b48a693c300c2060410a858109f6183c2f9475d80861d72405c90b216a37623cfc37307b1181e3cf86068fc33cb41a98f0e8f9b4e3c6ec44d789ae3d123aec52103ca056a295c3af2399135e2958f2c875b03f407f84f109e600aa070c0e11e92135c1d6837d1eb90eb66fc84d701c23d241d683711e610eb60d6852d00a60eb4789803509ae0d349058053075a2fbc78943ad81c23d243ae8e2b01ae0eb23aec0e11e92135c6fc83791eba06b40708f4909ae37e4017836b1e62014c1bc8f5d0a5a0d348d644d781c23d24405801118de3c4c26b87cd1daa1f8472680631e6237e474883591eba4a2428c920d1c560cbc7368f7516b600bc20680dd1d62063c28782530eb92d6e94482a505260a840f7825d23111f866378f13101600440708f4916b6))))) (q (q (q (ReplayFast.packedGroup 6 0x58440e8ea1075e0daa039c05300e2019c34280e101fe14cc105807302c20ebc29580d3014e07440f2806d0e2e465c54590d91c8210f478b4073841601ca191c1b10eb9082e299833301c2019c28a868508ea160471385a90b560e441d783b303a2079404e83230c5a082c02990d91925082e07f80fb04160184067432380a60c8c7504e2780e214cc0708e27066611fc23a80d71939389e07f80a30b4e028270bc02123812d6e29e858109ea13dc8ea8c951b92242c1f7852a8a670ccc03880e100ce14540248021003e389c29985810a7a13ec41a806116b6325496f890a992b1604149846d11b61b2c8ba4b5b81c2019c03883331c4e14cc41a85150b0216a41e3837b232920d6024801f0a2a14f4010858109f611fc1528475053620d410785cd07aa0fa464a85a8906b012400f85150a7a00842c084fb054211ec41a925f16b617cc307860b1fe646ec2d54b5b803e145429e80210b0213ec149846d0c921a24485917507d216a241ac47f08ea06c48dd8b5b23dd14ce029868500da1c743be8717232e1e4c03880e100ce145441a8e170a86470c26785331c5e4b5454581b11fe6091494f8efa9c4f0124199806701c2372403980e100ce0ccc0248dc900a61a1403687170f2601c40b088351c2e150c029806d0e2e465c8a48a8b0e32445c1998f7b258208b47294e1786664e0c87e92da906b012403092111069372600f80210a2a0a9414d85810a7a13ec2b685691a06173448583c702de083a681c47505360a8423d86490dae4b3c2f9490b88fe11d448585cc993b03441ea4be3a332444c8c9481f88fe11d440f890b81960f521bcc47f08ea13241fb80d701aa01242f283dc82c30de49bf415983ca06ca058c391193901c600880490086011401680670d0a03840388161016205644858be300a6340c6e48e1700de31bc38b91971515385e78b92a51c8137260168f971ce1340e7cb8efa98df46cc3e74be39e0e398c7518eeb0a22403a485c0e100ce01c40588011009211fc23a83d3075e034c1be890a82b3150c0088049008a0d340c091df075e05642d78099121713241fb40b180ce05842a1807100220124070847f08ea02c410583d506fa45920b0c16100e200440248043008a00b407080670d0a0a9414d8ec51d323b240298353121614f4058820f018601b486c871903a2448496280129217004402480451d8a3b241a9802d106b3e5c76c416180a205840388011009200b407080670d0a20d4485853d016207d45f18bf51e7614e49564bf58a7640a25f1c0e10d0a01c40338161106a242c008804900861a340d9925e921700b4028806d0e2e1e4c8cb828322f23cd244bc53d22c91fe6008804900860ebc1be87f8906b00440248043008a0d340c083af0ff306cc810418183020d4c1ae8f2883033c1c1ab8f0a80e30044024806701c211fc23a854100e205840c0837522ca0f643e9c0d101651d6614181670a723e0a058c01700321454149846d0b0213ec2e6890b0b52027c2d5407180ce0044152829b00e202c489d90dd21cd02c603880b100ce00440248043010a1d6407047cf8a224a723acc541002211fc149847505360a84755837522ca1b6c1ec825921ba02ac87380c30eb11dfe1268d028eb303ec5898a7b15aa127416d82b9021e1d3c287c743020d01c605880110092010c022802d0d0a3b1472d8e990a2201c438c9121222e0c6c076814283031504008804900860dcc28740b180ce15040088049008603841a680b10302143e0d991ea8303019c008834d102a15040248043005a038428a8685054a0a6c1508181227615a442390e683030d74732827f0a223a2c7778c990eb24a72058c0110092011472f8067069a00b4342881508423a1402787f880cf038403380b1069a40dc0c0835f1c7e3a4c41a41818162019c070834d206e1a14787835d1e8a06041dfc0d70a5506061ae8f4506a63cb401a834d00224e947348f61078639240268069273a1c5c7689249102e10849228e8c81631a14058877f1da20efc796850f0a760602287c0b10efe3b44028806701c2143c75681bb0eb90efe058877f1da2014403383bf1e1e00d434280e101fe1f3c00880630a1e39240368ead0e321c5c0f291210f26029c917839124311f3e18380b100ce03f407f87cf1d5a1f46098804300551f3e03380b10f9d1dfe0588067077e3c3c3e88307236e010c3bf8eac8fa30efc78780350d0a038407f8f2d00a61f3c75681e50086029c1c883228f9f0efc787877f9cd21444342900f1de5143e1df8f0f0a2200d434280ff00da436438c81d122424b2405343bf8d0a038407e80ff060a147c02283b30662029c0e881e51d5a00cc1df8ed1026646dc0158f2d009601840368e491d1a1c6438b9117232e464c21e87d10a1e3d847b48edf0fa50efe019805100da1c6488b91930a1e10747b240b180ce038407f88970bc202c40168035006600c45f18e5f014e1f3c5fa40b18bc2225c033877f077e02c41838333236e01149cc8f0a877f019c44b877f060e0efc8db804510691f3e28f928a8eff1dfc2f088970f9e02c61e08ecd00a21a141e083d10162391a3e7c77f077f178444b86851c2e43f46e4804d00da1c5c3c983bf18dd1dfe44b85e10efe39942eb83c11ce11dfe3428897060e46dc03380430bc2038403887192242445c71592311c4e) (ReplayFast.packedGroup 6 0x46dc6ee820f03f6258c01585e507b1019e02680e1007204a49d1402d809a0384016803900ce04a61d784c901ae0fda033c04d2746019a069cf811e520d44785406780ce01346f940b181fe0794050407180be2fd201ec04117c500b61a68067009a1a1407080391bd237cc016837f007a01141d98ddd239a460c038402d8a5a013401c834d06ee3794016804d00e7035c01c402d8a0603841d786850a56004c016804303a237446ec8073251a1d7c88b8411228e1fc4700855b0a3a19c470586b101a501c60688dcc807b37cc6f4852d02660d3434280e101fa03fc1bf8305008a0ecc01580a7009607440f28dd11bb200f46fc4067809a01c41bd837d0d0a02c403392630a7a03842c0804d06f6379401c834d0d0a03fc09c812903ca010c06880a0827300e428a86930ad606cc0f293a081630134038837b1bca0df46f48039069a0384342847f08ea0c8c64f80b102520f4c2f48e0b0f3210ec39b41299bc237640208e0125821d7c8a392311ba102c617f804d1c0e14dc026837b1bca038401c83231bb20104288854302660d3428a86851bc2327c0588e0b0d62034c3d087090f9e3742069c0410a224b0c18d8391081a47da058cde11c0e37640948293054211ec12d8e010be619d42f3824f258226a43ab92d109f501c60708515009a01c42a18e3280e3038428a80d300e20044025804d0d0a038407f80391bfa377481b82831bca019c3b283af222e029c0e881e51bb201ce0208511232501c6342804d01c2012481b80710ff2019a038c0e1009240dc28a804d0d0a0eb492193bf0b520ebc033cde91bde37f46f28ddd069e49fa026c0e100e2013403980670162150c1a685150d0a0a4c14d91490ada15a49df869505f204e4025806102de05649de91bb271a03640b087cd1c6e01a20acc34d206e06041d7837882730d3402483ad0b5240dc1d7818081630384033804d00e60d3428a80b101a714f46e483210ada056402440b180e64ec4026807301c2019c038816101621a1410580d306a64e7476440d3a73a3b12058cf3506a60d5c78b93811e9901ce038806701c211fc152847505360c1c8db80730092018c107834507b20c1c03891b701c2019c2a0804d069a14542b480b10d2a3b82058c68500ce01341838071236e01cc024806301c20a6c152820f068a082c28a8541069a15a487e804900961a34398875880e70c1c03891b700e6018c3e94073809a0d34070830700e246dc03385410a2a0a9423a829b041e01cc2c083450b9a15a434a8eab0dad01ce23f847507b2038403883be809b01c40338139009a0c1c8db837307860f0414d82a5041e43f4150826919750136070806700e204e4105816100e61a14783804d0092012c03687170f2602c40308ec905060f1c79a40b188ea01cc236847f08f60384033807102720584783804d1c42082c3428049009601b438c9117275e47c438e877d0e2e1e4c28a85331e6a0a0c764854303623fcc2b582450ce20a04775404d8d0a038407f83af0a56034c0538e4303ca01340588ea2827311fc23a816507a6059403980e100ce0dac09c83231d46150c09980710a2a1a142c081671e0e0c141d984fb16b616a20b3c0b10096387209cc07302ca0dac03880e10d0a03fc764805102ce04e40f287a7014e00d41c88ec082cf05940398ec900a20dac03880e10d0a3a8c0588f070766372c93140b1806601b438c912101fe436405892c282cb0dac0388307236e059c3e9830700e246dc0b28051009a38f20b2c29b060e01c48db82a5041e03fc07e8167005604c48ea836b00ce03849108685087a05947208ec51d4207ec019896311a201b41a085670e2e3c8c3c98799245e14e478f41658262019c0709221060e01c48db8685006a01b438c871722421e4c18b816507224b0c8cc8775258d05963428071060e46dc03380e1244204c418b803500da1c5c3c980ff014e074486c877502c90c5e07f8e9906de02c486c416786d6019c0709221060e01c48db8685054a0a6c07f804b00c6083c1a290fd087a079405383910fda00d403687190e2e44843c983172332206420684cf24ba059c77047ed9d8a3c5c77285350fd9206601a9199099e14340b38edc868b007c2a083070a2a16042e684fb068a340c2b4443d887a17647858819006a4e5a21ec0ff1d6a3c5c01990d900da074438c80a722424b121b7ce991d8a00cc5f492c286d710f4342807100e601241b7836b0096007c01080e100ce1454710802f00da1c5c3c9926300c23b241418f350b0214f42d484fb192a242a299c049106a372221ec07100e601241b7836b0096008407080670a2a46dc03192ab01b2207421e8e1b1dee384221ec2a1053609a4299843d1d8914ce14d82a11dee09a4720843d873a2ba21b7c04b00423ca471291b700c600bc7668ef71c8d0dae8ca8049003e008403880e100ce1454152829b06de0dac2a091b700c6083c06c8ac121fa16042e684fb1a06484a1b5c04900e6019c0708dc906d50dbe8ca8049009601cc03880670d0a03841b78e21005e01b438b879306d614f441a80611d923cfc40f922b1e750dae2ec8f3480e701cc01780311c260384033807100e6082c0198035066611fc23a836b1d420ecc64e91cc86d70384033807100e600d434280ff03ca0c8c05380a107663b148c180d11c81082e019803501fe)) (q (ReplayFast.packedGroup 6 0x3a8e4148ea2a0430ba499a500f84b2149412e4ff38c6610da357c5930d5d0e261c482aa9fcf20a43624fdf8a42441a7d4c65104d93e6687091289f2f12241da4f878cc24ad27c1c23712151bf637e806e9e5b1d2c7964f81828e097a7bec4af21d53c3e29e8f0e9ef71db41794f4d8b7e3d327bac66d0022473a12ac29f04aa07aa7b8ceb103d53d960a38eb1028e0b241d7825886630cc496e804503d13d862a485cc9ebb1b8417c4f5189561b6436b85bf1bf13d362e293709e930b2431285a30d711e7e3cf83dc9e8b06a40d68193209d3cee160810486870d0c1eb41c383861bfa755c2db093a3aac99d4df39fba06847d24d5f9aca18e46af480b90164eac6f94f398b961e8c2a6838a9d0b08ec7424f3586a23f2276fc2db1dbd3a661608e989e6308dc134436b85820daa796c8270d5d3ca672492609e3f378c0d58df688d3119423483dc9e2f0e1c1ee4f1388fa0f72787c53f0db53c2e03f866d03dd3c1e1a08efb894a0f4a77bcf051ede06bc70746d58ad6466c29f86d49de714fc3334eef858204143a59322864712ac1b883230db13bae16c92fc9dcb414c7d881a320593a461608e909dbf07141079105015616d476f8c749dc303348e84edfa1aa4cea764c2ed1d913726328843c84e718cc139439f873e1ab230fc2370c3e40bc3518dc89c5738ac8944e47895e0bbc7234edd856a1aaa76cc6610db5372611b902f05ca1a946e44ed58fda097a65dc2c919760962768c14703d93b3636e912a9d93171c2e08e2e9bab0e1c1de8dd5211d3b162a986808b130e342df85889d830b2c97b4ebb829a096275ac6330f453ac6358825e9d5b0d041eb464d852e0a7c3264eaba1aa0432751cfa90d8938ce09b8e329d434cec89f8c749d3b1d640934e99a1b61d0c40f86ad010a3a4e2c592969c77172c71d4e91a1b63a363a182c90f4e207c356829f25c93a2e35281c90555187e16481550c3e096a744c6511c853a16307825c9cff055430f825e9ce312ac36c4e49819239226f2cde50a7139b616b810e8677032c19d4e6981fa08e48724e638582398c0824e6582a6097a731d0ff2251397e60c827b1ac9396e314825c9caf0a7c108431f89120c7a729c2d105a62de2726c58103d53926062802a9c8f1fa4030820a9c8712ac36b4e41853e0a4412d493d847617ca303c607103124e649c893d09f538fe2ca8c9a9c7b08ec30791729c770bb48984e37871a1622719c239005538be16490e521ee08ec27d4e2b8bea09826fcc65f1bf1387e23b83d28717084470f821487130e241c581ce9c4f0bb4350865f0cb2389687b9267055538861698b969c3f01840c24e1d84760aaa70dc4e109ba19aa709ccbb04c1384615590f7039213ea705c3091c3d17b62f684fa863f0c7c1da4e01895e0bbc36d4dfd8b8e13ea6fcc65909f537be0e492b69bd30fa41dc4de58ca21e8a6f0c71305e5377624d810e9bb30fa48c54dd587d2409a6e8c5c1256d373624d810c9b97164c3564dc989f6194c0bd826a9a0708dc34e4cbb853e07c2329c64b0ca613ea64fc23724f532760a381bc992712941ec4bf5838a07aa19cc69b067104a6348812897c70ad49bc4b5b9d2638fa545c355221926a61a892008e2b0b6498944d7870e1c52069c0d309ad258e02992bc92170ba49a948978062326234ec2c925e915fe34e857e846b04bc11a46f9825a1be20e1c12d03851c060968700870b0c041c24835857a4df2362c49d0d890efe16583be903f0b04083437189560dc21b7c48506dd207602f92da903300fc91848178a363fca3fcc19523951d6625687588fdb011c94147d580ca205a3e9c04723111f461f284b88f9f043c3e6c1ff26751b1616d86c48f4f436c97891288f330b2c313825c8eff05b48eb477589420ba436b475985d6033408944358a9610d41a54737892a12da38ad1fd076d193611c83ac8bcb4d5c29cc6f5225514ce24984b68a570a6414681ea821701d401b810a8a23125c34d84b906721f5c2da90d723a202ac08744d3896e133e8b786c488ff0b947cc443d895e0bbc36b43bf8c361ae21d7c29f051e051c0f543ad8422085403e92ee87570b24966825a86f30b240a392cd25e90dce15a92b086e3171432686d286df0e1c1f583ba86d7041c3a588270d59061e0308186868b169c8b843238b7e13ea190c715021d0c5e326922484170bbc8fc418187520ec424041678a3a4e420b2c0330a0a1fda0b0c489070e0ffa0acc0fd01fe1f4209cc4330cd104a635880b1898e1bb2039c3e90c59019e30c86ba809b0eac2d4403d8a2200f201cc09d0b5100b6016804d00720dc41ba8def0bc237ca01cc04d0072038407f80671be601cc6ec804303ca029c19083af0fa901ce02680b10072034403940b384da439a039c04d01c200b405880671be601cc01c847f08ea3734059832107b102ce6ea805501c240dc6f280410a220c1c34281d10132464c8db87571bba1e4c91782830a7237f470385e51d5502c6059804d0072038481b802d016237cc0948e3e816300e418385150a8204e48db80b109a504e601c8011008637646e882930542378486e8259049a2b42059c04d007200b407082930542019c6f9813900c6034405983231bc243746ec8dd104b21dfa09cc039025211fc23a8139112e0f6209ccdcd007204a4183847f054a03f423a829b01fe) (q (ReplayFast.packedGroup 6 0x20d463b4f7b9ef6041a70fc53f1c3d502e24a849709262f32a04c36d08b9501e23983d4a80b107412e5403892a125c5445401a1fe1f2a9ffc743103e021416481ef053e1e9a869c7a7103e0a7c86944d3892e0b6c26953fd8a9e13ea9fdc2db06713ed67d983511f694fe60d693f78352419e831835320cd4ede9db832aa7eb13741a553f3857a04129f8c2cb0d7d4bb69768830899f133c25c5301a6021f5a9f7c49526494f8609893e0a7db0b5419c53eb860e4fa6239847d07a50e2e14f823707154f9e1608c8e9e3f3c7c0d481ad1de94f963338436a7c70acc08353e1826a07aa9efc05313514f762c5802c81c7101c07153db85b64e6a70fce1f086d4f6682283290a46097a9ebc5170a36096a9dbc047276d09561648254a7ab0a7c12c4fad85964dc435f4fa7892a134a7a2cf451f5a06540d58fa69f5b3d147d681911f714f4e24683b4a7a30acc9c953cf852e09829e6d3cd14e14f1e09893c6a79b20d453e409b813600aa071c23901c5106620d84189c230b2470853cb8f7e104a9e4cd83106a32329e3c13303654f163a18834a787147c19453a7971a4e9c5a0465985d2196495f53bd892e44d408653bb9bf21b6a9dcc08f14f94966350823724b14ede16480451c254ed60aa851707554ece1a584e908154ec6290825ea75f018479853ad89d2137431450ef86e60ad487753ab892e043a9d4c49705a60c829d3c27b17314e96323810ea7470b5c9cd5367892e0b4c9b353a184ba17a472dd00f1cb54e7e3de84baa523124c2144599857e1662750c82921ae07141728ea08c3b157c948460d8c1a18728afc387013a0fb48af539d89ea138c31745fd86e212ac2fe859b22ed48ee16a82d317a517f62fe923b051a1b5a996d32d2295461e24591870d754e661f69208a72f0b1c17c537f823e4dfa968c2c10e86436c40f86ad010a4b429bfd37f22562b2417192d5043a2aca9cac71521f6372a9bfc11f15de49cc14782c7058a047c9bf538f82da4e2e061820ea70743ec356537f85ba2ccc5988ab30f2a206c751811715054df60bc826e8d2f145428e86969b770b8c17c4d279a4e36ec6964d278bf6349a637c03518dd4de61028264a6a705b481f847e8dab146c36a40238046007406745eda1d617b4240533f84ea09e46cb533584860aaa991c5a30c2e1ae20a6c14d03654c762f78242a627188412e51eb85ca47aa693c5f91a4d4bfe26b85aaa5030b1c16e9280a5ef0b1c03352f5856a1ab28cfc54b233d4bce05583d69c7f38fc6da8597195138fe2c98e3e868b0b341a252c982924b22977c2cd0c161aea974c2cd05554b9e29085a8a5cb0ba425592cb0b7e1b6a96fc59d0b4637e296ed1e101f14b6e32886daa5af1b8496ac2c505f136ee2ff8dbaa5a3162c0f652cb895613ec6fc85c50db54b2604f81e8a58f0b8c37282f8a58b1ff43c645f18be2101c12152c3859a169c8db9042a3d30b7c16291e8a4ab341c92a8d3ca57f08fc13552bd82da4aee1728edea07b119481e52b982da0b9488252af881217ca955c68b0d2217ca954c6a304820aaa952c023002a028a94fd0d710523a8294ec5b50d854a6e1579266a52305d40dd46198c32410a946c74323bd4a2e15d8dcaa513477c87f932090670b044195285829206f2419c82d106637868e18de0a50704c409981b4a4c30f1c93040678916019a940c6e905f149ee0a4809f03d949de11e826ca4cf0b54932c27705e549763c5882925f9495613b8d648433435c4148c75267602ac10c523b862e123491d42198b6a0862929c5f50d7d49360b0936ca477168430b86b69db30ba476c45fd891a45c435d859b0b4249da2fbc5f70bfa136a918c54109f5372636e8dc889df1ae427784df091618ba917c567037548b6172816d245a1d4c41886c5267618cc2da934ca45b31d40559225a43211fa910c2e90ca21b9436b4e57a6aa1dfc3658e569d130ba4744521f8422486614f877ea3870b048e15217847a1dfa908c6e52255482e07280e90e0d44ce28e9132a40305e410751fd847a0aaa8bdc60d22f547e611e92fea3ef02ac8f8c5cb263947be75191d4a3d7435c4148ea3053e3a828f4c1c50ffa20b43a78ea0a3cf146c0f651e58ba21ab28f1c58b0771477e15c80ed02091ff6160874321b61ff2750c2db1d41475640d90f08ffb207c3fe86aca3971d0c08251c7808e4a1a8e1c74321b604141289128a383145c31551bf85be0be230ec61d09f53cb61608f2d103d46de0f781eb00864a6a809d013236e46ee0d0819f1f7146de0ce9012a36b010c12c4d5f9abe35a27f3cfe70f1537f62e08dfc8c9b436432645838b060f728d9c2cb04b946b616591bea357009c00c80a0a353127416d810ca3270b2c313848b0d7d31d616d8c74a31312241de8477083d4616751878aa2f306647d851738daa459628d851704bd45362da80ab0425452e99f8212a27f13bc273866aa26314742d551278a9a19aa041c1cb0105444e09a813304210ffe1c683fea21b129c36d5107a6760b6c24e92e682b70964807815aa1fb14842d550dd8d4a48b286cc5c30b9213ea86ac2370efd38763518e1ca17b0854107854903091d6e165861b0eb515ce2f485730c5142d62038480a14b129478b504f8c6619ea81dc3d907ae0e34979502d85ce211a518ca31146600aa800d00f20020962814d0db2561) (ReplayFast.packedGroup 6 0xd41a68ef5005e0a741518e8f009e01347698269032e015c7b5805b8e62488a02bc6a30d42152c337404da23e486c3ea402f854e0a74151805b0362015c1a6802f0a9e1f54a1f806f016637dc1ae804d1e8d02ce1a687d5054e0a74151835f06b601346f8406f869a1f54153829d0546379c78883611e1a013689d8433016500be02b802f00b606c46f68f2f06c20d7c795804d1e11015e037802f00ae3cac02d81b11e5e1a94351869f0bba175c7998f370a4216a49c883ed07d22192036c04f1991015e098805b0e66148403781b10f5a1eac0c4805b0362015c3b1854f060e00d4747804f00da1c6489088191cd51eb67a385dd1e951eae2ee8e4a8ec71d8c017805b036204c47848f110e661484a234763805e016c0d886a50d4604c4182852723721ccc79b85d71e5d181e7b38f111ed639ac2f386068e671a94351830727f901be2ef85e1005e016c0d886a31e5e3d7c2ec83070a424e447b14057805e016c0d886a50d4604c46fb8ded060e153c27d85210bba37ea017c05700b606c40178df70a5a378c0c486a100de37c439987ab0fe6177491b8dfb1c0a04a47074733805e375c02b805b036200bc6fb805d0e5101be02d81b1005e17846fb404d852a0a8c1bb804c80af016c0d8802f1bee0ccc14a82a3069a0d448d38de71be2013602b908e805f0ccc02d81b1052a0a8c026802f069a0d5ca1e908f1e8e015e20e825d00ad00be02d81b1009a014c35286a30e660c1429391b91ec61d8c3d6872100de00bc71492b328a11d8e399943f0a5248f2399c05b036201340298f11006a01bc38b8733232e014c401853728663daa037c18900dd1cce0298717232e1ccc91f8f6a8e67014c74084210c851406399806e809b016c0c486a50d4614b41ac8501060a149ca1f91b90a9a1fdc3b19237009a19dc79e8f8a809b1a9434f92030bc2175c7a7804d1ee51fde02d85010d4a1a8c29383052372175c77e45018a0206248ee91ff0a0600d43fb8671289e3e3a8ffc503006a014c0c486a30d3e149466487f70e3219c48908629081a460a8eec3590a5a014c0c488030f5a1c8403780311cc114060c483590a5a014c8ff85009d031a8c35094448a03140429691dd246e19c474054458a9a19929c0c6a50d3e17842ee8df1009a37ea8c1c50306be0c62725c3c1288114d61e0944480af1f4c02382a7052a4e02001c05123063cbc1e083c31ec6392c29a82830ed2015c1388002a30749fc8c1944b1ec54e06959938103dd514ea1f85471ec6514c71481e50ba63d7aa29d43f0a8e3d8c1538295010a07bc5f794518bb23d1aa25c3c71c9550ce3458f6ea6a34d4469a52319d0e3d0a8f9c6a50d460c1c918476386b2014c3b14f3d8a4e1a8c34f841d0c521a447c84e958a8206ea740d44f1e09358ea02908e99930d7c8f9466f886619ba1edc35906be3c2202dc2a3053a09a40c4847308f206eca2483db0a52157c29e8541086e016ca278f9080b7016c14e82a304d23324153829d04221a847658f3d1e6d3326153829d04221a8474a8e811db6109c66485bd1ac53a56350922b0ed21eaca198e951e7b07f4664ccc5198218e46644e879e4e0d4c70743db82620a8c14e82690376146ca2486a50d4611cc23c943f09f60c1c21b94510d261a542b3944b28a63cf47a1945506a63a1c7748f1d084e0f6aa2acdd7084e272279ece091e7a0d4c79054539bbe3b2c1a98ec6a8a30a8c14e8269289e11cc23c8307086e1a847c889d793be272431c89d6a89f1a7ca26c6a109961bb2a25c2a3053a09a44df54498d461a8429f868d0ccd511e2ee8f14a8873c1433b8f9090331a943518131287e13ec788852510323d9aa1fc6a50d4604c4182852709f5467e35282a7053a1a848cf85d71dfa17842a385cd22763bc28cfc3070d4a11f435182a908e611ac098943f233e13ec2948547288651162eb8f18a887140c2eb855b0cee3e12a20c5d71ee550fe2908525287e14bc2ee8ed6a87f177491b8f76a87b3cbc78883531bed50ee28185011e39509e1639426a8730f942c98a16a86f165c2ca8b1aa86b14f42a481b6a8670174213833e8c0f0944303542385aa508aa18c5bd067150be15f8595142d3b263508ec8a85b125c19053bb85ca4eea8c6c7910f7a12da8a9c38722a543160eb819f21893e96150829b04d13b968c6918e831b3b940cb818d1f494146028819300d930ee1158c3aa06712241de502b892a4bb49924fbb851a0a3c3ea82689f5f125c25c916f0d893e8e8158fa31f7606347d7502ba066068c0cb902aa06740cc0c79050899f1254267542b87ce2c1aa14c09d03d9509e37586ba9c270b240a38e12a84b12cc88c9128a3c71f643a190db103e1d9c04291e2a8470ad439b8fa70fb21f8c86d87131dba19d4179464d84761932a10c61b27e117f636e85fca5ef1ba497b541f8b8a507625583d2a56f166c95b541b8b42188c35f541985b64bf23c3c2af24c906fe34d81bf0f0e1c529f3c2b90209069e16c8fa682cb069c0b2532385664f9a957c2cd264537460e68dd08107031c041424184824aba889c2a5005a162c14981ee8a230b6c28843ada2260eb29b2c49d26c9459e2af9166992b13a464a4f7b85663dea954c0fd2551505e3ec8532a603125498084b6a82b0afc3555413857a041aa08c28d04d94f9e15e93e6a81f116c223834aa81b)))) (q (q (ReplayFast.packedGroup 6 0x5ac28d81db073630c462288f311da311c8cc84fb0f2e14a42ae853d0a7e310c2e8858d1f0a18d43f241db82d6146c02f850900b200fc000852f001600bc09881db067a103418d87a10e4249046f8433d8d461a7c349862883b71a94351846b0d3e11e420f8f5303b6104419e8593189105ae02f8059000214bc017846b0d3e11e42278525083e14042ed8f53082205aa280cf471ece0e6c2088c3c889f017c2848059007e0004297800b005e1a94351844f1e8e0e6c47991990f2e17443c98f632372463c769444f8bba017e000852f0d4a1a7c02f8319a5ce3d2a058c6290d223d6a02fc059000214bc22785010bc2017c18c850d082205740588f5e80bf00bc1ce8c3d0822017c7b345018d461a7c29286290ce21a443498f6f15163dfc017875d1c71113e000852f001600bc2358479083e178438f855b0a0230c42278c428a0311cc23e833307a611cc23e802f00160ccc38f855b07aa20ac280844f0896181a280c02f053a0a8c280863304d6306a38fc43b087230c4303c3e51869156e2928333005e1a9423e86a308e60a7415185010c66156c47a8c1704d646e41e9455b8c661a94351829d0d420a8c31c8907183e09ac29bd1b927d1140629286a50d3e16a43508f5f243a082227fc5e11ebd0c660178f770eba38d2058c00b005e02c43ae8dfb00a600d45f48318867b31144798c3d09f617e42ae8c4283b71a7c6198c390bf230dc34a8f5a833317747a3416b9892164c61e415d8d4a1a7c97340b18a361a9434f85a91c59017e01788f30d4a1a8c14e82a30262146c27d85430a7e09ac60a405980b20004733815d0a5e002c017846b08f2107c29280b100be39aa0aec02f07360e74737875d1c2902c634986a11862310c623843b187e487431c8e7880bf1a9434f85db0b5239ba02cc0010a5e399c02c86a30d3e017c31486911cf9017e0008e670666002c01786a50d460a5434f82a3026239dc12e805f02ba006402184fb1ba60dfc70a81db0a7a39ca02cc02f052a11ac34f82a308f21484292900f1cde39dc20f839b187a31143018c06800302c4000800b00b205ac7078f050a5a48dc3f7919703323c9a0b5c05902d63bda02cc0b100b2131c27f86710d163c8419e93df1c1113fe34f86a10dd90cf678081af1c1102c602c816b1ed650cc0584129a23a12d2058c05902d63dac78886a30d4202c426e866508423a3c6fb805d001600d478f8500816301640b58f6b00023bd478885f5005e1a94351829508d60a8c23c813104ba107c735815d04a2104400c8c0909f637dc2a681971da50006000816b0e623d9a000c6a10002140c27f8128800302c43f887ef0fe644848cb827100023c7470281998a5a258a000d19700b2002c0cc80011cc2379c029871e8003149400586a30d3e0cf4314840d06360004394433d8d221a1c7c840b18a5a002c351869f0a6e14940cc855b0ce202c4314840d1e4e39f401f831b0f421c84707805319910666292852d00b2002c351869f03323c047748e5d0d0e00fc314840d06361e5c8cb86071d023a0c210805d0679181e761819b1bc506660d781991bbe1494351869f1c121a1c314843f1d0114de0058eff0356156c33880b11f1d017e61c8c330c06301202cc6070e4e02c433885e70ec614dc0b5800b005e50ec02f80591e32379c774882b035e156c3f791970ed50166017879b105601623cdcdff1dfa014c0d789a880bf1c9c2f3943b016219c43b1816b00161e6c3d58efd00be3b6a3d5c3c700b3016478f89a88f373b1c774805f80be1faa3b5c00b0e52016602980591b9d1c9e3b1816b1ede3e2479387270bba3dfa393c503001600bc352869f0eba14842d490fd1c720e440e8803b23321e6c39383fd078e39523b1c5d70c0f18cc0b5800b1ede02c42f386710c0e3bd2398cf6f0bcf1a44058c69f0d4202c20b5c37d02d515de0cb922287b7222c2c9886a82d70f6c0b5802f0a3647ec00582a7053a45241088ac10d4216f4589416b87b600bc28d91fb02d6002c01791491db6064c54943db81aa11cc199802f0a3647ec789416b805e05ac1be857082d71a54707400b869a05ac1ed9045001615dc26d8e868bab1a9434f85a88aef15dc1ab83531e1915de6f8834f1bcd002e1a683db208a002c0b58ded1e120d7479585359e86136e26384da87b705ac005834d07b6423c29784c92462136e34f86a109b514be017847d08d60edc3ae83b489b71a5437643db82d60d34017857102d600bc235847907b6471c8ed43db852a0a8c989416b87b6002c1a6802f052a0a8c0b5943c87b7002c1a6802f0256471c847812b052a0a8ca02412b87b637b41a88de680df3c441a78f46801701bc00580b302563c44100c0b3005e514c3f6412b80160d341b0802f052a0a8c095816b9ac6471a095c5351e1904a6a1d8f1502523c9a037c00b1bce50fc2a38dff069a02cc6fb85d51be200bc3f68527054e0a545f792d303dd002e09886a30d4a0c1c00584fb0a8e01bc1af85d71bfd002e037835b06be0d346f885250a42140c17e829d05460f0c005804b00ca377c6fd8e051b9e14bc1e08dff0aee08040958e0904d2015a095c12b0bce136c3b5816a801713741a5842107820f0c29285210a060bf46fd8e051b9e37fc2198dd71c12015433985e7001501be059806f1bed19be2e98f62816704c428d91f280df) (q (ReplayFast.packedGroup 6 0x21409f850106ee05ac29384bf027e02cc1bb816b0d4e123c1e74527860a1a9c2718307061213d48c583b924fa18a42c585b5210a1d9c411870f20c219e42f1450182d60fbc2804525903e14263a185078fb212ea280c13f06ee05ac1f4886b097f0b04a1c8dcb0b2611843c4448f88a2123a1e7c3cf089f4e7c41243cf85820c141859129256217d420f8a2a86ef04fc0b580b306ee0fbc43e437782d604fc059845114b61a9c27184f5060a28fc31485f9210902ce18280b30996422209fc16b06ee115c160844f08b612fc1ef813f14b640a41e744bf878e113c1e7845108ae28fa060c307061212b406043cf889e111435384e309ea103431483cf08ae296a1e7c8110fb20c142fc90951e3a3c6c26583ce889f12fc1e387d9088a113a060c0c107a912fe25f87d91022142422784430a0112fe3a190db07be0c1440f80850ece162c1dc850b05824ac422d8a3486ef05ac1ef830506ee141c25f813f0a121f643a190db103e1d9c042858b0772142e2288a2a8a130f7c1838309096e113c2488497087622d41ea80c110e112fe1ef8449097e28aa09fca3f1466122409f450786ee05ac18c87d91022116c280c457081a0f7c35384e3060e0c2427a86290a02296c25b8491092e23041ea80c11105140622b83df05820c1495888250e22207c0428501027e46542358445079f17e494483df060e008400c8305089e2694526837f0aa219ec319863904be29844e883cf05d2456a227c44f096d140601480210032009c5188533088a28ba263c2d505e513065159289133112fe242813e889f124c24b849107be0c1c18488b907aa030443b43c785821d0c86d839f103d0e761f28a1886ef0e741cd836a863743fc3b343198e86436c79d8411225105ae432812102d5080635084a121d5076e182830b21b644a42fa841e82d7076c0ae8a1902d61a6450f84b70fb21d0c86d881f106a44a43b38399124e162c3b783fb1436114c51085fb27fe265a0edc15d143205ac34c8a1d0882287c25b87d90e86436c79d881f22521d9c1cc876f081e10fc50d416b860e0c2424881db040228742208a1f092e05aa100c491060e0c2424d816b915a05ac1ea41db82ba286410083df058212ec3ec90db1b9505760ae93c109220c1c09f8485143e125c456862d02d70304432415d82d60f7c0ae84c9143e12dca1281db0fb212243a18a1b08223cea100c4c9143d076e182830b096e50943ec85f50e863cec208841f143505760ae816b860a04fc2428a1f23c612da0aec15d143e02ce26384c1016505761ef8305097650943ec85f50e86436c40f8767010a162c8c48a1b2512265c4df823704ba0b240ec8926827f0c241829373076e162c042836a81670c147918f27097e43aa058c4110639017e28590c480b316042c282148077013c01992e0805f189c986400b8cf241ca001c487284d00060178001238e0a54151800306ee358a001c0030076002c7a9403b8006000429386a30d3e1074058400b800200bc8e3829505464bc2001c003000250fc2f082011e5e14f42ec8f3680070ccc1ef86a500020c1435185270a6e0004a1f852700064e042ec8df70a7a37fa001c5df001600bc2f085d900b23dcc76d80030eba141c01d4059800250fc005802f0a7a3d7c769875d0a0e38a201dd27f1c61000e0c98eda800300042ef8002800300ec00080b300b23d7a000c05f00060f7c2978001001600bc784813f1e5e0dfc0ae8f330eba388c1ce81ad186105760008f09027e3cbc00183df00be0dfc297800b005e11f4239839b1862066c765816b0b9e3cda09fc001000600bc28d803b1e66174479b919b0d2a3d0a02fc00100be02cc00183df0a5e177c0ae8f3280bf37dc02cc5e1000500ee00183df0a5e0572001c0010076000c6fb80b31bd9000e01d80590002000c79780010a69000e059803b00b2002c01782a7053a04fc02f80031da504fe059819303b63b4a01dc0590bba000418c8f091e6637b4017875d1c4600ec18d8f2f0a42002c35181ad0bae3cdc0ae83c707223b2c09f91b120a10f1e9c883e911d50c6e017875d1c46148400586a50d3e17541c890fd03a237b418d8ecb07d2452218dc19300a2414438c87170e4a1e4c1fe82831c8a0f1c79b4319801600bc35286a302620c1c05983191e223d7c3ae85211c521ccc27d803b1da614a42a38f6303fa37dc0c9805125590c661e0802f054e0a7418c805f032b06542274319801604c418c94410a421ccc8cf43198fde1e4c09885d71ee614843998edb0ff20f0c72841db805e0666153829d00bf44ec2bc40598d4a1a7c297831900023cac05981988003000419993e900be000402c8333005e11f423983d510563b3c0c88ef080bf076c02c80010a5e0ccc01786a508fa1a8c23986a102620c6c02f851b0a7a13ec00c92930baa17341ea882b019a140476b81911df1140614e86a1073628e476f88b080bf0004297815d00be0cf62ef8f5e80bf000418d833300be0164017882b067a113e0d68dde867b065402c41db83b60c6e199800127d1076e0ed802f10563b1c02c81931bcd076e000833300bf11f4a03405980be016400081da80bf0164000852f0d4a1a7c28d805f0b523c520edcf0d0bc23c420b5c82b07a9017e00080590bbe3c3202cc0010a5e0bfc005802f0d4a1a8c34f86a10262016401f805f0a12) (ReplayFast.packedGroup 6 0x1eb630d91b28f5708dc1748fa88f4302ac31990068f373ed41ac835f20bd1e5e182830b0c4e1e26245841e8f030abc92e92668ed7047c43e476386120c142d3809d22211d763b681048b6342241d08fec8a0f08dc16e8268873702cc51b84f109c600641828027014e16c44a5808f106a3fac7fa87430736141a284c50910691cc616c93008e4b1c9487582930d760c14791830b1cf6107c20887278166291a392c2a3052a000413080011d7e0c14793830b1cfa107c1e7471f85aa3e9a384c30906163e347c784808c0f0b0c6dd46018fb2436c99045db90764cec44845d5943213c42718309061628942d4859301c23dfc24044a3890e1a7c184830b094517460108019239a01222e7d4411ebd15be06b80488adb121c2aec0b31449128e07d84a28ab743ec1b945378b261654497453581662832297c0b31115149e14c81e88a4b0b7c8d2450d85be4412251c4a3090114068ef89b2897f129c240448f81aa11a21e7c41104a626721bbc88b0b2a212218cc307060a0dda0edc485014504fe24f8e0a816702cc01f80b181620c1c184830b0a02132c25e84c5069e3cfc7a1848081630c1426584bd098a3c9c79190ea807f02cc1a684eb09c60c1c0ed803f06ba0d3c1ad8fcf235e3f2a01fc1db027e00fc058803f01660d3427584e3060e0c1418c83c71fa20f3c1a991af1fa90f3e042881f0e96209c3b380b3069a00fc2718307213e1a5494785d321310f1e1af8f34863300fc43e811f13fe0364061822312ed05060a382c927aa43b2058c189060a12ec3ec874321b60c642478f3b103e44a43b38037010a14342c583b9016228ac3d08709028209fc1e38999028e076449743c78bf60f3a0edc305007e076c844830720f602cc1a684eb09c63f041ac91af2105076e0598307060a0f1c0ed907d06c23efa0edc307060a0f1c0ed9080878f02cc18283571f8e02cc1aa8357060a3f0c0edc0b3069a13ac27191ae827f00fc05983c7069a13ac2718307060a04fc7e08fd51f920d440ed413f869a13ac2718307097e0d3c1ad8fcf027e3f2a25fc34d09d6138c18383051f8e3efc1aa813f1f850f1e01f80b3069a13ac2718307060a12fc1e387d909760d741ab8361210204fc83e43c785820c143a190db078e207c3b380850b160ee4479886b022a047c45889eb092e463429744bf807e0b0418288fd10fa045408f88bd13fe14bc3c6874321b6207c3b3858b078e02141dc8a32878f02cc1a684eb09c60c1c18283c7091e422483d835903b73f4409fc6950add00fe059813f007e28fc25f88fd03b6149c292452f83524e4a293c34d09d6138c183830508a615bc9fc4525803200a40138021146223f41a686a709e213ac271856d0b52164c2ab8fd683b700fc25f813f147e02cc353848903b61fec43e88fd07be13c42718309060a035c06a83bd0b1616ac2ab85e3044208ac2da897723a227fa18dc31b1e7512fe09f803f147e0c141858525097e28cc244841e897f149401f84bf14b613c427584e309ea149c3b387cb21e2162c49c887d134a035c7684527807e0b0427884eb09c613d441288270e221c4c41a887d1272045408f88bd13fe4e4c13b89d1134a0b249864525807e12fc35384f109d6138c0148021003213d401385f50c5644a4412887d0e220fb4518883513a224e4285c23709830b2498b44bf827e00fc2298a3e863b500441a403f827e0f7c182803f063a12ec3ec874321b6207c8948767010a17d42c5918910e10dde834906506a241ba19bc2c5258d0c7601f80b3069a0fda01fc13f07be035c01f831d0fb2436c3ca83ed066e436c1ef84bf125e0ddc4cc90f1079f114c51a4377a1b61d9c2c591290bea4a5c709896b044223ca18ec3df097500fe09f83df07da12ec3eb87d921ae1d0c86d848f1e76207c894803f0a1a045408f831d116227ac3cb90cd04464d9c3c0926882d704b4097828a827f0f7c206813f02d612ec3ec837707be0fb486d87670b1612fc3ca84c127fe24ba1bbc3df02d612ec3ec928906ee214c16187a7046e21621bbc0b305820f7c0b584bb0fb2436c958876722521d0c40f813f2512214c09387590b160c141a683f7010a4d8423285f506ee0974164938c86ef1a9c275830700420c1414b8237226e0ddc840906520ae3f1c0cb8ee486ef049c37a86f10d16498436d416b827e4a24059887d134a035c1f680190052009c0108a310d4e13c427584e309ea0c142c985a902d63fa4768808f127105ae27184eb069a0c1c182856d11fa155c9fb8fc2827f0f7c059830f06321f6425d887d07da28ca059c3770a1621f40b583ef01660f3c1bb850b147e0c64408813f02d61a9c271830709ea0c14292841108b611141bf862914b6293480d85512136109c33d452586ee142c1e78a3f02d63bbc22d8a5a8a1704fc280c4c9099612f42628f571eb643aa1e7c45102d50dde09f84bb079e0ddc0b583050fb21d0c86d881f0ece02142c58de8879f02cc1e787d9091f1d0c86d881f07421d9a1e7c13f09750dde09f84bb016605ac3ec83190a150cde25f8a2a816702cc22d816a816704fc1bb8525060e04fc182850120f64224059837702d60b043538309010a0f3c2478527146a462c1dc927d1486162c2da86010ece1bb441185cb142e1c3c4be849304420cdc2f14527827e12fc1bb448f827e0ddc2279128879f))) (q (ReplayFast.packedGroup 6 0x1b4408f86d101ae0354037820d0ed6057427584e30ad211542da8307060a12ec3ee870f00521bd4401803f0aa6428c7ff908d1fe23f7475b85e2805308343b5806f02ba1b44350830706161d8c16684ab0b961064256818308ba4e7421b879d0d9600a435c420d8da201bc250830700420c241f8820d07a91b4603785cb0da22184432c223109d1f2604291108da301bc059888b0bb71b8417192d48adb121c100455d838a0bb427884e3058a07bc4bb85a88a1f1b841a244ad80de1dac0ae86a1060e0c2c14d86d1083226a222ac0210add0f1603784c9078a13143e143c589420c2418383d5004223f4106c0d1098a0124100406f841a13ac27885cd078a16d41838309060a01bc22a80c30ffe0f541db8491093e021404e876b08b612b498084b7050a143a256c94f14520af41f39369020d11562da84f109d617341e2820d00de12b4448883b093a11643b585db10621ef422d88f3096501be25684eb09c60c1c1828455112220ec441933b093a20bc41891150f7a12dc3b5849f090a1104226845710ee21c42b488650c720fec0698553085201bc8754455895a0c1c184830501861ffc1ea83b7094a127c042809d0ed615b42ae839d08a915b6534839d1181157652c894f0a660af4287c50f0fb1115645c87c907b745bc299420d89d613c42e683c5060e0c24106855d093e0f54061845508ae116443284f109c616a4435888307b60f8c2a990aa88ab13ac2718455069a11642b444558996239c22a856d0ba9239e27184eb08ae15a23c4c00103d51576106876b09d613c42e683c5095a16d43fc8997073b0b6c980420d89d613c42e683c50b6a083424884a5093e0e742ae88e70ed60f9c25683510d1a1a543c448e789d6083424f855d073a0d341e284e3060a1bcc2b483510fc34d7c9ae455d873a0d3427884eb041a127c3b583c50b9a138c45a86e90ad2047c49c8350873b13c4275820d093e1dac252849108ca17341e284ad0b6a0e7408f89390ab90e763b587e10de61dac22d839d13591f8627884e3116a1f844cc82cd0b5a239c35b49998d76239e3438788916b0b7c9cb47e189d613d43328789860e12dc3eb90d710521f8451c878907ca427a3f0d301267627423c4ca151472231c52c90cd07ca109c85d45d185964cba106c69f09d613c42e683c5095a16d4183830907aa030c2e890eb090e1dac49c820d0abb1dac09388e7116a28a2106c4eb09e217341e28309060e0f54061869f0ba243ac243876b1272083425684e3069a049c163835105f21ba42b443c5899226941e289990aba0d341fb87890ed60f7c2da8307061212ec3eb8829132e12549b286c7059e49843fc4789869a13ac2718307060a123487593bf16b61f84919455d93321dac4d283c507be1e241fb855d097612343eb90eb01f6276a3c4c9a509e213ac2e685b5141a27fa20cc309060a0c2c20c8788941b0f7c3b588b589761f643a184eb09ea045c228845b088a239c45a86650a024a644ef49ff934a13ac27885cd024e0bac9304999860e0c144ff84db02561a7c4cc49ff8d3e26641838f43060a3a1a095c12b2879276e183830914524d9445649a589e213ac1e285cd0b6a26924e8c2d5115126b651493ed13c926a621b845c934b0fb41f883df004215bc06b811f0ed612ec3ec90db0e86269450a8a390452253c0e289a9125e29b24d4c229129e1a7c875848b1496140411590ed120d26963b584bb0fae0c1c184833926ca0b5408a88a8807f00fc512499d857a07640834999816628941f7888a932f02cc53648b594964fec45a498b892a125c463497d80020a9c14a81ea92ef0b1c7ae44ad860e0c2425680cd07a9258e24685aa91cf0ce416d883a91a70f9419c418389d6008446991372632060a469c15d09d6138c987856b1e8a239c11188d291bf0c1c18283ef06fd0f3e183830b086d00a627884e30b5a00a40ae939d0d4213d41828243055607140ee88df2112402c85c83cf04fd237e01084eb226e057427183ef0ad206dc7a288de92b325ac2c9898292730f94435492f856a372a48bc2d712bd23d644d822311510c869b491de82bb02cc48b8447023e057452a89f70dba088c895897082bb116c48b80b3023e05745128ecd06410576249815d08a6245c059811f11ea27144938a4691eb0f9c25a87d90e8623d44ed89b91382477c41a898b123a08ac30d825f028e237a47ac7ab11ea249e36e8e8891eb477c4d6432193ca088c4b3415d922e045422d832111ea0f9c0ae48f58dba0f9c74489be82bb05745124321922e111c183830909560fb41e983d50b9602ac1908493096a1f5c86b892711ea40844524927821e0b5c16989592442257a190c8b912e2125c16b8320922f216474486dd0a5d23f6255830700420c2401391a107a523d636e87f891e70f9c43248bd87ca50aa1a8c307060a22f47e8835111d70d647e048bd860e0c1483d83c7212d21f63dd87dc90a7460417948198d421f9e2c5802d0fcd20469e287d88f3b129c183830b0f391f0e07d87c2900702cc53247fb933220d448b47f98166230a3fbc08528251f0e3508f7c882f477c3e184168fe71e6c8338fb88ed71dac4ff887d09e213ac27184f5045224e4111822b12ee23f40e280c308fe27423f8c2370f591fbe87093928fd7405c1a990188f030b543c047e585864c323e5c48d0eb5) (q (ReplayFast.packedGroup 6 0x454058875910c906fe03782cb0c36097411b89de827f02c416a8418823718e499240b18032046c50a80b10986001c183830907de507208dc4c3022a130c0588019000e0c2445483ef02363c1c4fb845b0c72281208dc2db098602c400383ef027e3e9c3b540b18986001c058876b07e204fa058c019037e28140588a1504ce10fc4fb86390986045408d8fa684cf00640588a15096206fc2618007060e117408a88a905b63e9c3d0939a837f00644f28447016211643b581bf08a627c450a83e709661f5c3ec88290e861c544af89b905ca130c00c811523be22a44c9815d846e3a8a058c0b102ba11643b540b18d4200644f284c3000e13e427884eb09c60c1c18480b10882129c3b5856907ce0f3c1a88455091e17b2058c019140a27dc058845d00322794058876b0aa6001c182830b0a6a14cc24587db0e1a26e4174841f0bea19ec31982668987006443040b18032115c05889e4895f001c1838309096e12ec24883df07a5128e39b91810165073e5348a4b06e629b2069c3e725da1c52059c2b3098d009e17486d88033047c00c4021800e0c1c18484a28033001c00c802711220084297402786ee1dac00c84c301a6001c24a84b90fae20a438a8ee1109d0086257822e803320ec06983770ed60c2418280190166222c2d393d30a1e0f7c44882db0a2250c4427401986ee1dac49c883b01a6008400c80270146073c067855d0a2222420e7c3770ed624e40698007060e0c248e883dd109e12ac16b81ce89870ddc3b58007060e0f7c7fc8938895b1ba41a244a389560f72225c2dd25690ed624a871485ef0b64a18422f8dc245aa104c4a5086d034e08f80d31092089c42041bf892a124c52c40d381a606fc08f83770ed60b8c16783b507be213c0e7d431112106fe010811f235601240698117037e0be4163852e837f009c27881cf04120bdc155822f0a5e0ddc3b586e11092500c41d8891109e0af416b81be81a70ed422584a301a61ba427584e31ce9034e22583b50946047c1bb876b09d6138c34a86ed0ad20f7c003830909560fa43cf80d3095a03343ec84b9092e1fe2256d0db0ece222a251c2df076a0f7c1bb876b000e46fc14882c7022e4cdc3fc89970907125c94f913c8897047c9bd88588833275c7d343b5823e001c18283b5060e46ac93e43f5a166175c85543b5823e0ed41bb876b09761f643a1886b106a21221eaca39106a253a1dac11f06ee24e43b5420988e611ac27583b507aa0df426d822d04110f5634f84f109c616ac1ea80070bba19ba1eac0070b9d0f1638586ac876b001c9f5439b854e1e221bbc007099204fa104c7250e11076e99d86c7093222e2092d02503263e7208dc2db115103861619272818328149f68a68814f1254361406f8a02292a01fd3832675001e184830500de1a8400383df007e029c24687e727a5029e01f806f078a1dac00383df060e02cc44584ab0b9618b4060898301564e8c3fc403f80de0f14003876b095624e4184830707be0f5405580c1023e0f94458936713d500a60688048800f001c08d802900de00641848305004e00fc09280e10142029c1fa924e824b121c2b68293224500fe0ed811b007e00a43b58125124622549d4822304562474055890f244a2332092c4bb0fb202cc104874304520c241828125057a1f2408342098a6a08a44a541db807e00a403781db0ed61f0c1bb848d0166045444541db80de1f0c0148019004e047425181db01c1001e08d803f005201bc36786cb0d9a001c261876b02ba1bd4245848d04110dde25d87d90e8604941148115109108263b584bb0fb21d0c09282291266433c076891d256a1fea092c923106a27aa003c6a10042006401390eb024a029c0034125804200641848305004e0ef41da856f0141046e03780290236206201fc11f007d046e27884e312c616b201fc06f005200fc08d812504030b8c4bb4125a356138c27a80e10ed60574314872710060ddc27884e30b56431c2fc888a81c31a8425084c509e2138c2d58309060a43ac1de80d301c1046e0378029007e1b9c37086e509c613d431484f10b561dac36585b5023e0ddc10484bb10061f7438785e30cee19cc838403f80de00a435084f109c600841848305095a00fc37286cb0dce1b842d581250236080487580e101a615bc1da420189121dac059894b146e230c24b88110965049601484f109c616ac3b585b5235604940698209040202cc4a5420191161e5441188250e1e1ef42f184b310d6220c3398461011e1662069c5371296165c51b403f895a01bc350803f0832122c9ee9342807f12b4014806f09e213ac2718307060a16ac01f91ab024a0e6c3b58483089611242ea82010ad21324069412586120c14819403f805213c427185ab007e120c244839b0ed500fe01f81250ed500fe01484ad00de1a84875802106120c142b78f97007d12b6255806e807f13c427185ad26860e6a014c6d10052030403785cb007d08360558183810a036201fc02900de08343b5815d0da216d427584e3060e0c2425583d5015600fc2b4835112ce4e8c456403f8ed612ac01f84bb09560c2418383d511be1f7438787d721ae02ac18285510bc6162c94a818311621fe437080d10b61060e1718497021e0b5c4bb8958807f0c2418383d501561dac25d87d721ae23d424b810f05a6245a014c6d107de) (ReplayFast.packedGroup 6 0x2f740eb81d500bd00ee6fb80011d5e3bd40ce86a50d423b4c028922b05063dac7b181650a8a3cbc01d881c828700040de8df71d5e3bd40ce81430bce3d1c0b4818b02ca06fc7b5418b91d21ccc28e833c828700047578df71dea0674797818b00a6050c7888c6f1cd5062e0a1812a82d30d740a18f1082cb000475780331dea068c351829d0d420a8c2a582690cce19c434190731ecd050e00086a3052a1a7c151852304b21a44315405f9c5240dc7af405b8342062c769404b8002016c0258eb280b7075c0ea8e2c80af0004153829503d240dc1cd404b83b2386201dc1f50b99002e707800b0076016c7b7804b00ae00040b28ebe8097000475f805b1ede002c01d8e0f00be012c0b28f4280bf016c7c88f6f1e0a000475f8e0f1dc615dc3b29117034a39f2025c05f0096153ca07405f80b63dbc005803b1c1e000475f81651e86017c0de911e80bf00ec78280011d7e383c0d181b91835016e005805b28923e4202dc0070016012c78280011d7e383c0d180330d4a0a8c23c805b0d263e3c96087570f2615dc77181330a86459c0c2405b9e0a0bec005803b00020a54151826704b6342201dcf050ce200ec1268f910cea099c7c7403b8ce23c1400086a3052a1a7c35082a31ede19e4a218f8f0cce13740ed400b9c1e050c7b7805b026600ec7a1873300023afc78280330346002c7c785231e4e0d7c28e8f7f1d2e013c02f414380763d0c025829d05461c6a01dc00700b604cc78280011d7e1a9415386a3052a0a8c01d8f6f0a8613ec28b85190a2a4f5c7c78e871efe07ac12781d718d900ee78280011d7e383c0d1803306b2141474b803b0e32445c0e7814280b70a74151826880970a74151804b04d2012c78280011d7e383c0d180330d4a1a8c0b9806502fa3d0c70b805b1ede0d649c4405b9e0a000475f8e0f03460a5415185170a324f5c7c78e87049e3012025cf0500023afc70781a30d4a1a8c2398479009601947a18e9700b63e4421b8427182e351c0bb8e8706b2385c28c8f6e80b701947a18e0f00023afc35186a10a9a199c346867102ca3dba025c04b1f22016c02bc0571e85016e7718f0500023afc70781a30a76016c3b4816880b73b8c29d804b1f223c140008ebf1c1e068c019914700b63e3c96087570f2605a60b48e9680b71a7c35086870ae64834126840d1e4e460c7b7404b9e0a000475f8e0f034600cc771804b00b5099e00086a3052a1a7c151826685f7000475f86a30d3e09141278f8f0d264702133c2592381093635186a11de5076e12c91d8839f000475f824d1cf906fe14e82a30c6609ac609407d800e07bc0f5807d2281056601081ea827f001c17281c5046e40bc73480ff222646d401593af24010306171910c81630a7c14882588137011c3f69297250d02560038095013501be00385212721008600381590091006600386591bf9001e0108267016208a444a8019000e23d411588a52572224a010c0b106ee1dac9b380ab004201ba03dc2d3277901be03d80b100de0b541bb876b060e0c2c7d38633041101ee09f81bf00de0ddc3b58267016201ec46088b90f02508c44f88c30f2e117203dc06f00f647b4055806f06ee1dac058826713164c9441887bd000e0c1c25d83df07ad01ee03d83770ed602c40378267131612dc3eb882904521c541ea893680f70ddc3b580b126ce01bc31c80ab06ee1dac09f81bf0032001c27584e3060e0f5c2b483df097603043eb882900f504fe05883770ed601bc133898b039e0f7c25c87d710524fbc3ec90db27da00640df86f3000e138c183830909ea1144222837d027e076c9b380ab00f628f45288373045216f41ee846914aa24dc4b8847308ea0b3417281c50f8e1aea03dc0b106ee1dac037936705aa4ef402a93ef0a6200640df86f30d36099c4c5830705f60c1408d863d01e2109c21288372102428c7e792710b6e140c01a807b264d076e0df806f04ce076a0e7c1bf016201bc16a83770ed6099c2228fa7039e4d9c0edc8c10c7222e20e7c007060e4bca0dfc1bf0fae0ddc3b58267131612da0dfc0b106ee1dac0378829039e0b54133898b0d8e06fc22d89bf0b7a47ac4b341cf837e099c22d88ac837f073c229844700de0c640df83cf016201bc16a826706ee1dac4c584bb0fae435c08780ab10524fbc0ed90cd0fba1ecc00383070b7a0f5421384191d4227141eb83ed07e2270220cc5bd06ee1dac25d87dd0f66001c183896d07ae0fb44b583f1861e175c1b143d592e23a844e443cf80de073c18c83cf037f0ddc3b580b1000e0c1c1ef81be879f02c411480b106ee1dac03784bb0fae20a49f7863305aa2474a18826f121e05b411588cc863302c416a83770ed6099c00383e72862226c45282e50452030c8978894839f0ddc1338019024d06fe1eb80ab26cd01be1bb876b016206fc037845b08a2073c88c84ae80df22440df8451037e02c413388c706ee1dac18c806f26ce12bc1f9876301561f6406c894f0e861fda18cc45b037d01be05882b3037e0ddc3b58267118e29a49b384af01561f643f187430e2601bc08383d52726021413d80d9120e0df464e41bf86ee1dac18c8453095e1f643a181bf132d0c660588267118e0ddc3b59367015628a41bb8a6906120c1c00383dd094a1174058801909d6138c4cb86f30ad21e5c18c827713650d4688d853284cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c96880390a061d3c146820f0156151c0fe80ce8a8f04cc09b91d68a1f012449093c70456232a088c7cd18e900e627984e5026a04c40f4803927c1033e45093ab1399009616f850e803f007c0128111019d14ee0768277095d14de3ec87d080b70b140c481330a1a0b7c9f0850f24be016a1f8c0dd07e114d69e388dc8a630ad4297c2770fde43c227fd1190a6507f616881fd017e255223acf9905e50a8e15982a285d731d48a6933a8547125c1798f7b0f161e4404290d70f7a043c25c80ab07be03620fec2d3114107e608781d98156036205fc133026a0bac05f41b5801605820cacfe701650596414864503f21b1a092c2bf0b2a02861f38a1680a3047c426404b83fe07f47fd404980920b7448d804905ba0b7c10e895480930124028811f09ca1a7c2798017004a02842d5804a80a3049427284f700921a7c028862b09e611d47c781950b563ddc2ef8164832b049427284f700921a7c028862b08ea1a843768f8e80a3049422c8049052a1a7c35084f309ca0be42d5805100b64a0c0da8901120a23e424a859509fe50ba028c69f001604cc27b813700a21a242b3826b1236089c01d88d6824b0a8c024405b826604c40ca805b1d5d012609a8137024a0b1c02441b5826604c40da41258a5e049408f8844824b4f1c00b80250a620764092811f01410496099813103ae04940c88fe48a63165448040498556047c02440bf817e083a297c52f026204cc27984e50b563e8a297c133026206cc08f883c8093005c00f802501420122287c135026e0b149f093dd055514164c7928b13d1140e090850184564f1c41e44e78de6448a23ac941122617ec4a343ad8cc21e8a1cdc1d50e6909560b6915a818f50dc5568593156d016602c911305460b7c73481c505860a848da81bf05f2097412c814720b604c409f880b201e172c0638c1e84a711d423d8436818f03ec5a091e9183a184c185405985460b7c0e282c321ee4394063839b05be0b0c17c80c703ca097c35881c51c3a147415190e500b212c41298e69037e027c12a86290b52139c1c58c9d08a24b3a12ac51d05be0b0c17c86b10d1e16a464e84e70715094e0f2825f0a3a1ac412986910dd9093e10a81a1041d016606382df05860be402c824f03ca3ac2127c2df00b2031c151902f21ca07143a483af04aa010c821811f049d016606382df0546439416190f7038a01641cdc74902aa010c003424fa39e006c85e4059818e0b7c0e282c31c3a0a8c73482f903ca097c28e8059013a027c2cf81bf049e068429e94352026132c54d4059818e079412f851d0bea162c04282df0b52016406881231e5a2cc2063c2a3205e0b7c87281c5058643b40f4815307360eb406390bc89f7169c376439b858607140f482df05464a5c2908e1d21ee0c2c8e880610a1906760ce839b035606a47d0439b833a40c40d68f9c833b06748dd42a385860a8c0008258836b06d480988ca814708dc09f86a300020e6c0b3825a8037006c00880a280e712941a0807289f3191c08644f5839a4ada278c3ed204d13ae2e591d089c7013436b44db8cba195c01944cd892a1c2c990406f838a44bc10790f500de07a2261c42706cd12be159875d0165128618783a2891f129c36944738942121c36b804d0db1105e076841683c717142df803283bb07740f182aa88d31aec232846d0dae43dc0d2445584be1fb48c44419859a4bbc95791230b3a00ca026c54522461604026440f8ca21dd211ac5810a8e00ca06fc0df046a1ce407c43999dba0ad43568699096e1f643a190cf103e039c20780eb00ea49c437b83990e460ff21eec82d10621d0c3a983dc87e3206c41290d70e220f76087810b9e76042c40f43d98bd21a0c335438d89560e342df83d8800f001c32643d5800e4eea1e7c0071c210f160038fac875b001c7194377800e461a19ec0070bf90cee003860c8647001c96f4319800e4b2a18bc00725c90c2e00390d88613001c6fe4307800e3d32182c00720750bee0038322854f001c794429d800e3d42141c0070675099e0038e4884a7001c764424f800e38ba126c0071c49076e003861e83ab001c6fc41cf800e389a0dfc0070759069600383168343001c9c84167800e059a0ccc0070ca5062e0038c9482ff001c9b84169800e4c42095c0072391033600391b880bf001c35e404d800e45d2019c00709f500ae003802a8017017c019804d032a15440058001053a0a8c345869104d606d400082a3052a096c01d8c0080af12541e2404d8066154400081bd00ae0134352847d08e60a7435082a302d201847b083dc80af002ca27817f0066013406685b50016132c00082a3052a1a4412d80330aa21a7c3508f1f031630146068c0f1816469c0958495096e015c19c87d917ba436c874418b8d2200ea066c0330aa2002c34884cb054e0a7410a8f1f015605fc00082a3052a096c35080cd0076303c59f93db181505fe0198551000206f2026c55100020a7415181bd009905a6936826d02fd05962668f52806700cc0058695289d050e00081431bc606746ed41438002067c0d48e9e80bf1a7ca26800a80a31a3c8e0403b800200ec74f8eb904a2396201dd1a3049e094c72e4033801600047578ef5033a0a541518df7037a00cc0a1825b1ece093c9608c050eae1e4c01d80511e2204ac1ae81991e8d01460008eaf00ae) (ReplayFast.packedGroup 6 0xeae2af81470e92079c1d581c90c1e00ca2b6c2e5269d157616e877f26aa05b414f8633253a08422a7c495092e2f1a067c2e3058e12340674547a7da174c50b45358ba64fb2297c49f07d63e7a26dc5810b050fc629f86890ad1007e00f83f08147007c05140cf803e033a098c01f026104ce00f8132826f007c09b40ff803e03fa1cdc01f073508d600f823483c7007c0f14419803e136a026c01f00990f5600f84188073007c01c413f803e04fa03ec01f00f9025600f80948033007c00c4007803e001a1e2c01f07a90dde00f83c4867b007c1bb433b803e0cf2191c01f06750c5e00f8322842f007c10b430b803e0c5a184c01f06150c1e00f8308860b007c18342fb803e0c12153c01f05f50a0e00f82a6836b007c0da4267803e0a0a0edc01f04cd075600f81da834b007c0ea4199803e06920bfc01f033105a600f817e80bf007c0b44049803e017a019c01f006500ae015801f8092089c00f4049a78e0124471852f0452232a024c0490a5f074400f450fa6ba1f84858835f1fa9063e06e8037052906360c69053206a063c7de450585924962248c829260e1b121eec14b17e90e660b780cb04250dce98193470da50ab606e80550ded0a5602a8075241d0476325823f04d9044e2009152814703f40b4911280df04541729377038a083c0bc8505007601bc88982ab058a44bc2da83f108fe07d408980a3168630ac98d8c2f1d5630b46178847184e0b6c24e88e511c203cc078826d0c661b2441688310e861d4c40f8f3b18ea01d491340a382260b949bb81c5225e16d41f8847f023a028c98d8c5705a64c040908c4e81474c6c05141678bbe1ab2051c2e526ee0714107912f014605e428285b508fe0a540b38c54852b0b4c755933b1d4620c441987410f161d4c46a88d9103e3cec0598c7500ea037401b828100aa48a20b3c2e526ee0714107912f014611fc607928908a6312a08ec11305ca4ddc0e2820f225e028c23f8b4d038a11fc59f82e526ee0fc45a7820f02f2141489785b526362d4416a88330d8e211c24c8b4882270b949bb81c5041e05e4282803b00de444c15582ad225e028c1f8847f022604745a78b3f0bf609dc23a82d526362d4208ec2e526ee071410781790a0a00ec037911305560ab489780a30b6a0fc423f82d3263604742978c0f11aa236424e86c71d563a8c4188741103604143a9837301ba31d402a83dc823b303462b91852535044e1729377038a083c0bc8505007601bc88982ab058a44bc05183f108fe2d0c6168c0323de4c6c617406f85ca4ddc0e2820f02f2141401d816901fa0aac16281e1055a0274042912f014616d41f8847f02ce0a54037811d041609b4089863309220e646228c4f18ae0f949f64399a5a20dac41686c30b26311a037cb4f00de2d1214ac167052a3034083874105a60b947bd91eb04ee315c7d48c52852b059c1b58593073204846204167985a308c037c59306d500ee4be86a505ca44bc0e2820f0d46033428a8f1f052a0b94351806f010a25f489781c5041e059c2c5937701460fc423f803b06d63032282c2e5051e08f411f816900dd0fc617281c5041e05e434f82cd07e205a407e91fc87e30b3434f82e5038a444c8b0806e81470b24051439987e2301c1cc822317ed0fc624b84b70fb21d0c1f891df18790e661cc8c45182a08a45f282cd0d3e23bc09f4503856600f21ccc2d3092e12dc11487d921b64ef49cd805507e230f447688f1073113de13b803c89e703b425743f188a6310c20688ed11e20b4c24b84f3188a14c411484ed180e2f9408790cd0592015460a930d0bea3b741f88e6289e7114c621850309e60abc27b450384ee13de603802f182913ce1698497007913b63a790d721b61f5c97a85df097113962da813483bb00040ee411b892a046a036c1af00d90f1e1ad83c689c70b949c7447385ba456a017c2cb005d103e246941a87671b8c207438b8b3e37ba182c4a506090c661768f38853b4f0c9db422f852e0e2a10bc2e90631005e00b91ac83cf14549da41b585d20a720c5c4f7031503fe1f6816124c603fc07e8349012a00ac1929194826f129c8b684f509b504d61c383ed192504ce2538131858e0b8c067c6e109c608ba05fc4bb22de506202dd1eb0f15014617186e5042d012e21d81b4807b214c25b40398dbe11ca012c2cd0b4e4baa00fc50f09e613b40998135026e04c4012803d058a4f840f4858b005a016c01c80710b9a0bd4028804b01a2007a025c04b200a07ec82e405b826a04dc35082e3055500e602d8887058a00e202dc13502620b140f4808527c2162c1b5403d804a016c01e40718d3e4ba202dc22304564f1c468403d804a257411093c711c500962878133026a04c405f802510ba00f404e81e9051a4e2a01ec03d09e6139409a813113d2033c09a803d0b1600b40998137010a079c1b58a090d3e0aac16782ed14220344090821313f616d4469403d826204d49f081ed0e920b34042809d1412207c3a588270a0900960fa850f09e6139409981350262143401282c50a4a1a7c4be800b03d20d342d4839107660f4401e845b00b500f609981310a0601c474d803d1d8d140e752803d1e1102fe05f850e8a030bb415540bf8a0208ac05f8535026a04cc172820f02624f1c48082cd03fb03440f440cf83d20b342d440bf826204d428080bf0266)) (q (ReplayFast.packedGroup 6 0x41c9cd888908a2288c04280ab0fba1ecc17e82ff01b210fc22983df14a6298c094867706c50db6231866f0d32068c1b684d104522522268c4630cde125c25b87d903461a64522841513561efc18182fd082617d4164930d13b10db60d184630cde1a64505811f11110d9608f8a0a8347134421f846306ca068c143866e86cb118c144866e8347118c24b84b70fc61c4c9de81a309a20db430f86dd0c8e0d944f7926513863e0c4cd436588c6125c26884b70fb21efc33782fd0606105420985f506ca183c4c88ee704be1114847436588c6125c25b87d90f7e0c0c17e84130bea10541b2827b132215cc4db436588c6125c25b87d90f7e0c0c17e84130cf217d420a87dd0f661344210800d0012001417f80f923c21c7464c8365088a26f42b989948c8f118c25b87d90f7e0bf41818a41140610542098229134e17d44a1822b04be051c47f461f88c612dc3ec87bf0e360bf41818a49082a104c4d885f505964c344ee436d8e361b8439241a389a21084231849705fe19bc25b861f05120a1c7a087d9277a0db43a1908f020a3af400480051e06383492281a30e763262304c2cd068a0ca49e185230d711816111897a826312ac09844d18c1213443028453149d1816268840d08c619bc1438497096e1f643a1810505124ef43eb87c50c121c6c26c800d000a0c0c26a82ff252218cc3208809101e454439080ef08a6299c4ea86cd1406183c13a826f11fe32640b981751bd611441a544d188c619bc1438497096e1f643a181050f7e1f5c3e286090d4e1c6c26c830309aa0bfc32392910c8220248a8880109a2477c5248a41124e270a268c4d905fa0034002830309a203bc30284128c8f1c6c23182ff14ae1af452786dd0eb60efc30f8f4106da4552304c463092e0bf41818609096e1f643df86750c8e1c9c35e8a3b08261a244e3472788c619bc1438497096e1f6414487e30e261efc3eb87c506060bfc94886330e4e27bc4e1926505d24ad44cd472788c60bf4181862b0d9e104c4db89910d1317d42b9464788c61c6c509864714ad19d623184970ce218243378689096e1f5c3e2871b06060bfc3708a57252218cc33a468988c6074c17f861f28123d0233ac71b14922774367844b1361182623184970e4e18244fa86890c1d1826393840d0d4e118c18182ff0a6619bc3eb87d90fb61f8c14482870f8a1d0c38687132522041439989b705e6499433a8677131218243138e028e671c9c231866f05120a1c29987e30e261f643a1810505fe0c0c3eb87c525224ef4083939b0fba1ecc206802f0e664994319846304de11444f183e705fa0bfc4f187d506c619dc7764733810a18cc05582870512003400282ff132203bc179915104f619dc38c826f11b2326442881731bea37ac8ae80d88e4f118c38d866f0d9a1c9608f888e8d9b122c17e86e10d9a1074792471b88c60c0c180869b092a49c2384c11510dd1c162ec86c68253118c24981288dc74a4452945d58baa28b2094c46306060bfc0949290828b08fc0a246bd9476267c20ad1df01da1d143e084148d030fb4923446383a61af40e986e313fa1c243408a5f06020c0c34d877110624c9431984630eaa1ddc3c580b30e0a31d44ba80ab139e4d4c94c88fb04ea268a384c1d30d02297c24e86bd8d7a22ea382c1d30dc627f43408a5f05aa1a6c18183010ee2118c41887550f9d1b8e08f81d310f51a060e9868113fa047c43d46d388261b462fa930c8d9f0c0c20b46cd858e1b8435d46c9870e3762361c40512791af608a887a8d270d041c383e91df51a1e25586868d231b2c026441585fa0c0c20a468f879610da340c1d3045224ec111868110f517e611182290bf11a3613b89d91f0626aa2f3c2230bcd1a2613b89c7005e267a343c6f50dad1a0e11189808d034c6c4ba467384462262337c3030602125c938466789761ec43ed465385de0292326c30106061a649384647949218ae24982fd060612dc2f6860f0fb219d49e5460f86060c0425b860f0fae0a1c3bb44ff89fe43c230fc2fd06060c0479292708c1f0c0c180803d051249c2098c48b0261183625580ce8bfb12ac09845ed86060bfc948911d0a65074e09181d30242217a2d8c5530cf5074e22b85ed03a617f42d886710aa6132c307844d0c19183e17e82ff0a5e428c840853d100d18361c384cb0992131422b82fd0c1a496c84685150e7d183626584c508ae002c909908f1eda10c43ea8121202606e441f460989b20034004800509a203bc8a887050e322014034860904f61a022f3c95712de3e0c4a945b1824216c207fc16101fe02f401445b188b22202195c32b065200449fa41d38b621a6c18083030c1a12743bb87b703a620b42f3933a8b63115c2d885ed8242218a2d8c3e30c1a17b424d84410b6117b6265845705fa0c0c17f83010c1e1dbc3c187af0f7608a41d182230bba0d8c2f6460f89923d62306c119024220e22fec12110d100e617680388bf325a498d892c8bdb25944318a272636249220bc5ff082d179e17e83010ba617641d145d5906a24d22e7c2b5272516c609088748b33164c3b34597846e403c0bf92b4832f41bc7ee819720b1160e172816d243d15de6de8dc7251234ba088d0d7105204422b9c2372365074e18083030edd070e09681d3038515be1608a1680c7018c40a455f9a4e34ac6dc86031b85) (q (ReplayFast.packedGroup 6 0x7240f745018d420714280475585a61e1a399c73315b23b7239ac6f50b6642e456c87348e933edc0c9904c8e8b20ac8ad473f848613a40c2473d95f62c0c9908ad28e6b2cd4399cadf26422c8a393cb350c062b7a392cc7516091c862d2859f00651c1e383802a835f06bc0cb471b8c36410a384ce5b2742101421b43c79fa20f1c475907a8e0f04ac8fa4703880a17ca37fc14726b51bf61118b7a8df707140f446f7a6064d1c06046eb888a0fda373c66108951b8e1f084b28d9f0f9458c46cd83d207b428a90c28d7b02c47b8468d828e43b40f686b11c811a2629e81ba8d0705d4248467982da4afa33ac17b0499019e16680668ce70e841b4466f803a0d2a333d2af0331193625a887d074d192613382148c8f116c1fb464181f24784007436d8dba0db2315c5a30b3a00ca314c61b1a05187e17293328c1f0ad48e193928bdf09942f791268c0b0ae408345f98b4a18a22fbc4d109b1165e3a190d285cf0b2407d823705ce3a2c2cb41af835e45e22f6c2bf0091070e3519160800b00140e142ad800a0ab214ac0050529042e002810a8bcf001437e45d5800a17da2b7c005241514d600286fe801f00140074511800a1c1a276c0050ded136600287b489ab001491a44d1800a1c0a231c0050df510ae2a9867e882b113c95343eb857650e21eac7fd0fb10e8e11b87a686cb05b472b42ff847e0772144c4ab05110a9e36e92af05131b5c32482a683e70d140f9904280931c2c958403980722a040248afd0eb20e8a094c5350add012601c8117150100e617f8afd00920a24166812906ca00e41d1c223158d0db61b883d486cb1fd417fc04902520b8c96b8289809204a41448afd04462b1c11585cb15324ae457642898512125c17f428996560a2459480490252048c57e82d304462b1c1b682c10e9e435c3a190db0f163cec40f91290ece0bcc12880850b164a5c56d425b82aa096a144c04916560a24563812906ca2bf416984ed06db47dc087436585122b1c02482c50ffa204a18fc055060702b40e9428985ae01240e8887324ea435c087810d015e02b440981d38e86436c14440498092074c57e404986062ac409480491652125c0d1860d162d0c0e558830304522bf2181cab1165604a41818ab116560c7458b8129092e2ca4242917d07d616fc2ca836b010a4bfc1b74303843a2b1c1808b290dce44aa180c70b0f290a2600282c11e76041c6e580dd006e4a8a0c7c1f7051504a60948ac7165a04443eb849d04462bf409184b7165104a6596818f02522bf20e9c2291561063e0c78b2b06022b6c0e98a99116a1bac5948289044e2ac2180c0591562089c0e98a98831f47a455881f510e6063a17fc1231651059e63a816727c50a2616f81c50a224a7c1ef83e507ce1d0458b8b0b23be169c1c3831f163d074e9168aec834720443e8418f800a0af43ca8595103620941b590d70e22022c8d48c75020a037414a4167800a063c8674129845608a454c8ab1257a2bb207ac2991d45034600285fb00aa43c4731882501ba03a438880f9103e481439c4009905a1b14319844a800b00140b3836d140603443ac8604800b118c2f381d3034600140b3836d01a20bbc343863308c60c0c17f830124e212dc34c8289050e1f5c505803d0f8a1a3437140058012068c07a80050bf221a2002c009000a03443ac904302510bf60428f7a8253088c114890c81eb04a407a80d108c60bf4180839107ca12ec3ec87430f7220d41d1858b0e12002400284630916464c35f82cd0baa245424984d8825303d40688115087e21ba07ac00908c61b3c3158414801b1354700400981a20db408a885e800b17d4231830305fa17b425b87d90f7e104c1809271050e1d0c08287e30e261f5c3e2828902520034004800505fe0d9493280ef0e5e492407a842b09a10d960d180d10bea118c18182fd0bda12dc3ec87bf08261f5c3e2836d05fe27bc311861106ca078c4f18e01087618cc94889f48bdb118c2f3c4930bce1346068811510de10fc26845e78d9e118c249841581a2105406881a305de045442b8f8710a1068e068836d0e36068c50944d984ee183a0b3c36d0e36059c50980d103471d64111898682cf111c0d181670c66118c2f689c682cf03442318303060210f470086dd0c3e1a6416084d90eee1f5c40d8167097113661b68463092627d42e584d88347114c068836d08c637243288e010c3e068c2498a3b13ea172c94485e6834703446e486511c02068c30fc36d1416172c34144d9844625ba26ac3d1041513460688415822a21d2068c129082a22dc068836d0e3623140e984d111460ba4330868689a304a420a88b706da229c38d88c526ae19ca20ac12906da229c159871b118a118c26c80090606135417f8301092614cc93887d70fb21f8c14487c50e861c4c2159291219e18cc451927905d24ad439e889d101a499432040d1887e04a423182fd060622cc20a889d0596034425d87d90f7e104c2fa930d11450346094871b118a134436e88bf06ca22ac4598415113a0b2c23183df07ca22bc41c83410d260e1c039848d283e1a442df830501a2135c361803289a304a438d88c521e6228a1b6c129022e047c41c436588c60bf417f855307ce199c1b141a38c9a118a094c4630cde1a640d1888906ca118c337869903460db41438497096e1f643a182890c1e) (ReplayFast.packedGroup 6 0x8c02884a70dc2391c3f4815302ee45242b481e70f82021421f8707092e12dc3ec874325a2181457041dd950e4cf459c4081894e02020d8c023094a06ec0d883470a7a3c5a0d8c1bb0d2a1cd2040c1bb00a21ea2011c00d058a12c4375802305ba06c404081dd02ea01841028f0b0cda01fc010829d0386068431587b708861bb20eec1b3037648bc0a5856103ba1bb47ba865a81031bac0d8800d058a008c16e84b1001602040ba8061040a3c2c336807f00420a740e18265034218ac06084470dd9020601181b30376052c04042fb8e063d820eec4a51db219640f141b1888a12c41fb802303ba05d400682c505f64b3c0d891af0ac614548e986ed207a1afa0d8c2c505ba014433085690a2a06c217dc00b117a12c41fb802303ba05cc0ba800d058a0b7437581bd193a052c01087a10d1e099417d830b0b6a500c25c843f0fae1f6429688290e861b2c99d91df15c51b2e8ef8a7483bb008c0d981bb02960774040465b87e2196c019862b0ead0fc695f903f0f8507760dd85610366052c1be8341094a1e6c756913924c60b843658659061502061f8826e80471bac00682c50daa008c0408061040a3c2c336807f226e008487684e904860bd40ee40818376111437586d509620fdc34a8080865b0cb498a83c68dab111425883f7094a1b5487392630ffe44e41eb858707963d8236ac1bb0d2a1d242c045cd87ca2c720d6c5430c55067e0d6819f208d063687986f7032e1b540c6458187ee1e741eb41e98b0214f42e6407f80fe19b40f4470383923932347c2dd03851496286838b038a12941e692c30dda3b6418c43cd838a440496481710e06099a058c4a5079a02c204bd1d10a4a15240d78059038a12942758387087e1bb40f8848d25861d8c0b780968797129c365843685070b1402c81c505be0a0c25283cb09020f34286871d239e005498e868e8e3b032c252805905be071416281e90e7e099c38e92a902e24f92331c17b0cc51cfe00a81490e7d11ee0e282c508f51f262c58f788f8f4e8422544bf8d4212fa3e1c62b03dd1f0628a91e68f6f129c76c46638cc609ba399c7210e651d36785866d0b4e1d3437647b580461e4c336807f09d243b499a474d894a3b6448585bf053e08fc14e8216810312943ce808100c21d343a48e1f0e6902063ce8793010215243a447af802205243c981bd0a8606ca3d4cf0f0e691e7e3cf800b094a0e1c3769043091a169c329876324f64db404b81730e691e7e485879f053e4b223d0c29f039209b432d80328d7b09bc35e826c8f3f129c76c890b0e921af611e8173012d194e0a386bc82a7129c17a82c5037a06ec64e814b0fd2194c0bb825302a51e768738788836309bc13681b125991e6e1a087fe8f2f410c3764793a26e1cd23c4ce950e6b06ec39a81b28e9306ec0d9851b251d1cce095807c880f101c095828288f7443c39981ea82a7054c21b41918e9206a40c841af8d461c844be419b88f6054a0cbc197035e3ef40cd90528e9b01840dd471d838a0b1497d910e8e074aa401946eb822e00322eec74d0ecd0fd61fa85d30bba42b2345c1ed03d21c8414f87028be343240f64523a1ce4d049819347200d11e63cd9066832306447d542e18b0e1732155c1911f610a760f7852103d10a0e23c85f10555076e345843682a710142f88e8b006503de1f282f6819312c474e40c59a7234dc1878d3481631d8c13340a59d76025a034c2d1157900d631583be801b01a401a84b1001a10fc09384470de60d1407184a90592031405282970e1209641a4815303b501b654e8a97082a2a7a034c4b1024e003401a843f088e032201ac43f0069013e1948523053900d625886eb088e12c40938109001a108422288bd27b202c47ea906d20164074844804f006a037407b91e10e3a01b403490b1031215c2058c1270dea1bcc17080e30506054c73280b10c4a0c143588e3708323802329c6cb0f1117e616a8b9c88bf117c25b40c98ca6031606280c90592038c0158153013e399412c8cbb0476169c2fc4377891a0dda3c4c38b08311e0e18381368eff129c36e90208eef13b43914771883a4d823b4cd8f23be347239ecd3323be36fa39ac51b0ad11cce02191ce8e4f477c591405d95b20172321c4b90a1f1f643f187130c1d08b63218b26801b10fc006405d8e4e2c8a006c4450962049c006844700ba0d142f5822d0fb210f61f384ba845b1d0c86d873d0e662c948ef8ae080bb1d640848447001a12c445e83f700ba12ec1a384330fb210f486d900b064e14b439a86092112143c208822d21710cfe9448b34801b12c409384b1088e1bd400584a5001a07c419f400d888e12c437986f5117a0fdc25d87d90e861dc400686610ed1003616684a51c0200342e2843708ce10140f1862b0d7e4b3c29183c68ee32c248ef8ad48ed31f643a1876915d51dae8ef8ad28ed3477c568464395c64a2459c45eb96122b549448b108a5b2c9c17b8ac4864f2b0417b8b1283e3027c1c382cd0b4e410c24691111baa0c9c0f8862f054a17aa19fc387094a1bd4170848d0ec60a0a02ec44507ee111c210901d213e01748058fd501ba03dc8f087a9067e190c294852d06a642c4403908883b7076c04b47658e42027c1e183d107720e2c19380328ec703f485a470794ea29fc9448a86812f1c1c04b802a8ebb423c98581f08eaf)))) (q (q (ReplayFast.packedGroup 6 0x1d5e04682b30446021467b897316f233cc3ab827704f632dc3468bfa8eaf126c169939305c21e2c07890d7052a37723a6c27b18151d260d480ee825f04b409786448e3b1bcc38e81150e2e196c3a28c8b194e2d8c5f382d304f63dea3a2c2290e7f089c61447178e2e1cce10e822919a51c76379871d0cb6023c645873184562f9a38ec08f0e2f322c1cfc22318c50e4e1cf83932611156e16a855b25f91c26a0c8639105e1c342d8470787c61c0e2a985e28def16f401f430b8ca20c2a375d2c50b9d1b9e77591a918ea0374057864086870c241a146d5859a168c28b86be8d970b342d183dc8d7b06bc79d46b381ba042a352c5fb04ee0bfa351d1a90d3b06bc63a469581e20a52311c6110c46085a32cc23704160b2432c468b892a1d043a1874b10521f64413933b23ca12e2344c835190519e61148b528cdb0b3433641bf808606fa336c2371d16195a333d439191d198e1718365237d196e061816d0c9d05460a8830686230b2435086dd0c360efc957859d0621195e11b82e90cad196686d8e2a8417051c16482e9046e03ec7458155034a38043a2820a8caf1a740b4865f02ea456a32ac5a30d62167418b926b042d182e889902e85230a7c148825c8c13186c7c045f9838a138a2fbd0db056a3a322f5c8351551174631c8d3e834f18e40d341d583aa0aa409f459787ce35ba2c3c6e90ba10346878881b21ae46a40688c748b0318142abd3e701d2152607282948a5b0b948de452589da1c5a27dc0bb005513e614687fc899b030c00f44b5a53e4752227c44f0f290d061a084688953182c019415780be18ac0f781ed039204ac0ab803288f720d464044758aa607fc2f14469905212949b286c508ee3fca221c169127910ce1f38bae8047481c01144078dba199a1ffc2e50cf10e3e164931e854f12ac15341138d46044a1b9c2d30bf10c9e0068038828b192c0a24313838a11fa12ac2e504a90c4636e846885ff0acc23a42e185a613e209fc2c9027d0aae1f38da685070f9c6d1426585a20b541698b7e84a700345564243859605a435d4235906a32420f8c313062217da0edc08d035f037414a41a9a24a003a0c6c221168502c62a9830f06d1025e0b486b88103017c8764071963a16f45614023a3a608d2006c00d058a008c16f82f9001a008c0388663010206bc02c81c5096212941d6843f088e1bb404b848d258607c405892b8810301c4006802305be0b140e28193038606a433184b1088e1bb4315847b087e008c0e2847f001a045ca018059088a02043eb87d90fb61d0c386818d036347ac3658a7e831b2cdc5718aa104f206320d4c023075a01c603881a9001a008c02c81c5058a12c42528387088e1bb427d80970d3e123496180cb0ec601f2038c00d0352008c08b84b1088e1bb403881b115e901c634f82df038a11ec2c586b3005a0a0c03841b1804600348e885b5073a29da0d4c00d00a2008c02c84b10352025c02882df058a172c29241a9801a008c37084b1094e01640e282c523e2172c3d1847b0cae162c016850104864a94222829d07ee16a421990ca832700b43e49112831b2cdc5938ae3071e2a820c3c7d900ff436c0d84023887e008a036c2c12871008e011806d00fe09942238579001a0b142528523088a076c17082370e1101fe03f806d001a045c0118447030e11142b8819682c3058482981931f7905860d482aa80ff01b4879800d05c60144011818d152101b62228023001a045c036844705fe061ca0184b10dda15e42528571096e1f5c0ce908f02c2094c1c384fb091a4d9492d83df00fd094e25888bd07ee094a17fc02300da148c2238579001a045c37086e705fe11142d985eb0ae206742ab908f27f21fcc1108f951fb2094455d406d888a008c0068117088e01b40c385711e89061e5468aa1030e29ba036c44500d90bfe54e8a9f152e29bc1608497009101b600686e1088e008c2b88f4515260f9c03642e1845a17ac1f3852d05ee2b342668aba84cb129c879837284a70f1c19342058aaa19ea0edc3450962182445e83f72112427c7ea8353064d06c697c8596833716f439841878b7a0e720b0c221159d054e1f382f6810322f425a4023801a008c08b92d505c60b3c04080ab02a611149cd83e714f5054ea16807e81031114040409f8d4a0ffa040c00d058a008c9398081088e002c3ce800d00460b1417c82e3059e0a6c1a284a502c23c5c0a382fb261d0206223800d058a008c93984b105f20a6c171879d07ee12942c087ff2272474c90382e10b0e0334344407f94e60bdc5444023888a027c011800d0962054c08b807f058a0204030874c81031e24040407f858a0b740c3925100c205d4785866d00fe1c8488982fe830f1954816826f023a0a7c11e806102ea4b24399417787ce50b20a9c00b013e008c00682c509620bd4223879d0f5e020403081870f26490c2a187b5193a12a4203843681030bd40058081036606ec39a86ed028e14fc82182532499027e01180730046003425881b102a60b1416e8175013e195421f879e813f1af404f8149037a4b3c3454161894a18b4852816107be16d419c822c82a706c401184b102a605dc34a8543259e1e5a0bbc1530362439c01184b1037a32740a58177214a1bb48218f61087e4b620bbc00d05ea0b1487384a51e2e15240cd81da82a7003417a81b121ce) (q (ReplayFast.packedGroup 6 0x1d14645423181aa34f20c7c067011e334c10e8c8b0376334c08a8ba7267a20b43a1818f0462182468b4231a3be076e2298d88831f34f436086f3022a2e9c669849d05b64cf44188753021e20b42de869b03b6063c1cb8d16831f1d0c9f382b9048e063a0edc2cd20ee07ec8e9920720a63d840d0839709de448a033c06707e2027c266817f8456306207ac2b305aa1a6c059878d02d6090204fc2290e61020e9f181db219d019e047809f01ea17e416681150d3e05fc5cb86090bf2341c2fc89cb01861b2c0e881f50462021404180d900ce0fbc6ac83291a9203b418790088463127415982d50d36041c3a0874721ae20a43dd91a9021e4cec02a85bb0b6e174c2ec83a7074a0e0c05a872b0e5a1c0432282330462135418a85348107272c06182cd03ea021487a86fb010605241b885b5225e0e641098297005605c4315840925550dc6046849d05aa4cec755882d10621d0c3a990cf0a92043a120c49d05660b540598f7b05c212bc3c5808d01ba435c14a810e847f038c0ab417f8bf2045436086f313962e5c06185f903ea05fc1b89255052e4c5a0bfc49d05660b547bd8ffd095e076c170414584522d8a07ac22918fa035690c84e2813f023c04f80d50446330c08a8b7902961874314849102e603d4315817f028a119c97740f5996e0b348bf8ced23be1d04414933b0b6a176407a81ef03d6035c04c881707e903d614f80f482ff18a465b82cd0b3a18ac358817f047e0904935805f19da071c8ef802b0e8205242938ea2892318a465b84910e82477c2c7c45319d9027e36086f301aa045404f81bd84462de204fc223198633dc1668115037a05cc0ba83970146027c65b4397859a4c6204fccf7048a1e041cb8cf30916027c19e41bd89224c3c3c5929b196d052e2b1814b03790a9e36e82a684b708dc166865f034a05a412d458989161afc311857f83921622066c6dd0199137e17492da87570eac64e41518ca24df49a9816d242e06cc1ff856d016e054401544a9a67e09dc6264157838a055a23cc30f20a9108e17492b480a70d8c02983d988c61f7a188c2cd0622186c14b825c86e3071492a8e5f1cd2055e37f8080819b4084328863108de11942e385c1028a00cc30b86970d6d023e047815706e203346cd411d8582180c8ef90ff0d5d03360668115174e34f498d8cd305ae366416085931d120ba48798d971ce236446e5836b0b6a206c411808521ae1c3c6ee8707015635d41f780d8819b36642c986f506d6021469e84ab0ca20ba436d85bf04da09bc08e828f053e0a740664371811e055c1b8822b0446314467d80c3062635a21b8c42306e243cc1ec44238dea111c1b8d31b022a088c67c8cf312e62de42c9892f06d6126c169881b011a435c6ee86950219055e0ab832d9b320c74645415781aa0dc46f28214811f023c0ab832d1a7906ee0dd8cd2865b023c0ab832d07b235a2203c5bf060a078c20c86c287e308ac21141c7838e4caa1ecd31b042d0cb60478157042908f675d802a842b08a463e4157842a366c1d687b719a61ccc2e28c8b03761984485826f047a05cc02f8156842b0cb48798214865b0cb422384cd022a1bcc21f8f8304460e5e67b8b7919da32dc13b91df0eda4f420abc66105d20b341f8890b02e608fc0ab432d865a1dfc1b8c22919550cb637983ad01ab1ccc1cf408f811e03541968d3c86db08ac62842a7a55e0b341b882a706da0a5c1cb917709521ae21cbc4670b3a18ac35a84070be50e06231871919310cb66b4912b042f088c66140d5811e03547448d9b042b08a465584cd044633ea06ac08f01aa365c6c88d9b225606d466984dd09be087464582cd1e920cf468b87931b11035604780d5099a08541118cf2842b03542668217099a088c67d82cd225606d426e84df1e920cf465b879319d903561148cab22560e7a047c08f0dba35a436e8d9b045232ac115822318a217e467d408f81aa34f406a808f059a1bcc98d81151c4208547bd92550ca6397a10ac1150ead077e1c085b90b1e07042bf408f9a7a1bcc08a808f0e2e1e8c2e580c305da38847bd92551cbe0b2c327821502e20a7c1ec825c811f023c63e40d58de61c7498d80d503be365c10bc22319ed077e379931b065a364466981bb022a2e9c379931b19a60b5c16682e9095607dc68b86050f261d043a38d8921ae1c3c2458ddd01560e5c0ef80d907be0fbc0ff87971fde178c2df858b0c461afa0efc48b059a0ba406b838d0c461afc2c581df0b4600b40e18216872f154c2288d74865b4c6c08a839705664f8c3a1878d065a09ec211c22317f50e5e98d811503ee0acc9f187430f1a0cb413b8223196d0cb69c982f305a22de20fbc657046e072476041bb844230a206ac6f30e3a1e2406a8c290de64c6c1108cd281ab1bcc38e931b09561e2466989f91b22365c08a8ba70112023404282e903121a3468b82b90f26362424584790ce60414072824708a235d43cb83e30aa64a140dd81bd0faa052c822832d01aa07dc3f58f9a83ef126c16b80f308c61c6464c8f931bea3f2c7e181f708460e5c3c244798916365c17484ab08a235d42a98797037606f47dc87d5208a11e23cbcf0f0daa15a2339c49b05ae27e404287410e8e435c3d9870f1bba043405580af01e2036423183df07de1c648248d750aa619cc23a479387f6105a3c4c1152636) (ReplayFast.packedGroup 6 0x1f5c567815d1579020e5be8b7b04022dfc24a84b716da1f5c3ed88290e1a112c31980a70fca17d42eb867a810300dc3a4404d857a504c0438105006e0eea002c0fb000a02040268cd7198e08ac1148bfd0a16319a026c0830596125c02682d3025612dc9b3807b0fb21d0c05281f7039225e467490cf27c602242818037055a08ac3bc8280839312dc3ec874309ce08ac9f18085222605045ff8bf10a0a0ba40e4825b256907de143814724de3302052c497096e08a43ec874300f64d9c052890901e2433c2d093e282570e440fb809d2086184c31284b103421a7c095823705d2444c95a865f079d0a1e67a8bf904f6140a0fbc0a5056614cc9b3807b0fb208a407980f10e86242408390cf006e0ff403a8776814b08a4630404d8596125c66a8cd10a661f5c3ec87db10521d0c3df870d283232e466c8237005e0ba466783fb009a029466684c117e607dc0b986851d1608ce12d842283ef334466783fb0da505ce3a183a1072a041c143876e814b0d1482181f70bea2fcc2aa867b0c66108a026ccb9005e333c17482370596125c62d85b928261234042930d201e17d43098413061a26740168389077a46742cd804d0735020e07d916281032dbc5bb85330fb21d0c9f1822b010a2cf40a08678800b03ec040800519fa335c24b80e3010633ac3e887d90e86152411582c917fa051c64e93e3010a1b32041c2d3092e140c9b3827b045202ac6638bfd18ce08dc987817305920292002c233092e12dc3ec87430fae435c002897919aa33a49b38083219900161f88233092e10fc25b87d90e861f5c86b8421000a0e5c9b390cd0456015486793e301ba021401b807501f2050439c88cf08c50e5e24b84b70fae336416d8fa7197218cc234826f072e15e2002c497096e1f643a187d721ae16e41699367219a08a402a82b3219e4f8c6348c5d18be023c06e80eb01120e742be80048b7333340d18c5a846712c41f886f3059612340d091710d76166c0b4938d0466125c25b87d7045208ac1058c690d062f6a119ccd905b608ca1f8cf830b7208ac1058bf1035b3d947c0930f193a0fc430981ac8b733e0c65c412b8456082c2d3809d1da22fc2040c0e3084212c45b78b7d059608ac59e8b6d046e3e0c75d86f304522d4c1938f49028e04ac9ac80808b5b1f6416183a282bb0b740ae45a1806e0a522a2ccd70e1615122a4ccd70452319a2a2c79518b5082e1058cb884670e74119939a8a6b0f9c5b8420b8452316207dc115041603ec08b8abe89eb12342c3420b822a082c07d811715a511562738d188417045408b84f501f6115457282c9041514ae29980388a4f35049538d3889eb045c9c64455822a1152277c5d11a75138e394867e88fb0c9c9c64455822e03ec0cd8b04871311f41c442efa1b61d0c160881f0d5a02142c5845481f7045407d42e79d221f62105c20b24dd03ee1118abb044603ec17384ef05de138c1158abd0cda2a32277cacf0e3e18cc64f8abc85cf088c1738acb159a508c56784e3001a00e429987d90cb22af20d0c48d0b4e0682273c6391f4d0b9e271822315760b9c55e44e584462b32271c2f1271912fe896892e8953457c089872080c301841eb446d8abe41e21f8cf49028e0b3489186b9075e14ac232846d0c263a2c36c86d70a8a00ca05dc69f003e40bc05d80a283770fc40dd429982e205f60618309042504ae14c80e31e621e840be812a813f05cc02f4067813e124408f806689430ab49504491813a169c24684f088e702dc9ba4409846e4f5c2b58ea70a7e11ca06ace1b227e16b204fc09f01aa047c64543f387e60ee206ac409023e027c69e80d5013e1cfa204c11f013e0874669409f845231f41cf80d5013d0e7e114839e880f0c941db41a185965084273404d8596013489181a122b5008e1c38022871f08dc8d982cb05da18941c743f581ba0dde0758294846702ac27240238ec612941f681350c5a008c1a48232826f04dc2cd85a10f06106430986c2826f12349f88dd106ee18942e381368777039c32040478596129c246869f070e0fb41d28763017202f404a802b204e0edc26b859b008e101c20c848f0db61ac49e743a5894e123434f838707da491c3168763071a0d2404a83bb09ae078c20c840511b612fa1c7c613071e0c1c8ad84f502f605a21ccc3ed0c590dc61788370871f123434884f5034905fe25580c302fd0dc6254874d1a550cb62cd85a1034908ce04a902684631aec891851d036905fe2e5868082df0f8c2504145852e0a7c11d824e80b7016c17940df822a2e12047c69b10521914362863501bd019e0338d810446339c1148c9b099a3542033c14500ce04545d34067811e019c0a28d990582164c24e803f272a16d466980c302de44bc1728d3c82df0514033832c828b04540b781450456088c5a58b790bf22e5a0b7c08f00ce08c4119816f06e23a840bf4371903624bc194c22b189d05be11981f5093a0b5495e832902960dc4416874f267646a408782eb0b6a02ac0b785d31ace272c897836b051a021404685f1038e0a540a480db00550dc686d892f1acd0ca695e81f501ea49540abc38f02ad08ce1148ca9125e206c8f58c7c8463023c033849d05aa088c67c89730b2624bc1b5881b104a023486b871123521af4087418f8efa003a033c067031e08c411984cd1a790906386867e8467))) (q (ReplayFast.packedGroup 6 0x453c126929883574fe43f981ab1fb6130c7cd4185a75a00440c2424da3ae05ec986926f201e17a400080210499107620e8ed4809f2c040278b02846b08d46c345a182362bc22cbc53307f63aa22c3c5eb15f115f61f38b108a93124ca05817f00710c4616083108a8b0f9c25c452da7e631da221c3c10425081e11b82e505964374296817b040e09341e2846f088503062e3865d018114e631c8c1e8a6f472c3ec43bf8dba0efa293c6e508f1148e86090a3084e407a0cfc19f1be51416a128b1089b34074213909e88fb1d0c23e44c1853e08ec1838210897f05ec90a447d903e504c55b419d9e8a067488f87ed06fd11e616191be88e3089c55c4415838a0b249c24407896214e21f8c3e5097d02562448387017a02e404a840700550f6635084ab08e10f3e37080a88777155482743a587ce35e2129c04700e6047c01c407382ba011c0398253074a047c00643a5823e033e07b80ce84a701cc1298497008e080408f800d018f14dc1c880c70e86436c41a8767156d094e023815d01f6047c006821d14e101ce023811f02ba01cc10e82528503029c0864073808e0a040ae8073001a066c067c21d157101ce0ae8051094e033c21f83bb074a0b0400682d7092e44d4024810f156a02ac0928073161d0eee006821d156d0e9616b886d00d90c4634581048503011c0ae80fb0502047c188437797b2054c5db431180a20c160cd8a888503047c0cd8a7d1512129c0678445150e10fc5428a7f14f60f9c20a40ff8d4203fa036c2c10501013e55485ed15f5011e1bb804702ba03ec027839b060a088c24b8d7f00da364a182c2231afe0f9410e82f719120c446ca404f86ee011c0ae80fb0736088c4f983050e36013a1cbcd8700da36821bbc447008d0afe04e81c7070e0fb409a91591df600ac1a38764835b165415f86f6831b05040c64097859645dc04b404782ba11f41bb8047044627cc0d683059b260bee16b8497277a4e6c25b8055015a1f6486d82fa835b0b5c24b939b0156066c6ca83051afe068c64481ad0442309a182c4ab07da491c1829043009f0874644404782ba0ddc23e80470446013a140c497277a0a049cd42a99b0601b46ce410b80960aa407f404f82ba0b5c24b93bd273612dc0cd80ab015a1f6486d8397088a10fc0278d830b323672027c055092e12dc3ec83a521b61d0c02780dd0a4e3cec7c18da0809f12dc3ec8743009e27b40858d8c809f154c1d384b70fba1ecc3ec90db0e8612c437a92a7140e36140d18103061e02c464783d9009e06242b8908c872f0fb41cb80e3012a03621d2d0db1af2278417dc79503a5011e02381fb84460572011c4a50d3e12341d28022808f05741bb847d008e05740cd81fb1b3e3e0c69f41fb887e0b5c9cd8445092e12dc3ec8743033612c4110821d03fe07ec17d8d8f184a06b464342fb887e0b2c1dd86f31b0e08d46bd8c2f009e0c3c0a3930f05f6424a1ddc43f1f060eeca0681ad009e148c2b88c210aa611e2081c08d01d6040a1ddcc85035a308a1d3c3e50b2d0e763448d6e808f123434f82d7273602ac252804700450dde07d815d06ee0e6e1118ba486ef03ec0ae837704462ea45d5843f174610541f38445173d0dde0ae822301f605740cd8bad06ee06b40c64397894a0fb49a2439584460dde10e8b588503029c3a1874b0fb2209c25c820b8bbe1d9a0c7c2b305a6125c3e883e50fae1f643f193a921ae1d0c389822b219a4f8c179805501e20a0403a808d031d07de1d3859109b105760ae811f00f632c407d8b6b05a6254415981f70a664d9c9de87d901e21d0c08385a1020907de03d8cb101f62dac4a88187196610fc65a4187892e0dda0aecabb00f7001407d807b02ba047c0fb8187064e14cc2d68abc83ef07dc105811f05b612c49cd93011f4e02ac2da86330896331c2c384f50c8e40f2105cb7d0fe22db20fbc11f159d061e1058187023e0b0c0fb438987ca2b0a105c11f0416125c5668aa309ea068c561420b96fa2d4c5bf84f5092a068c5b9415d80f60014052c6e50c0d01fe2ec85df007d01ee052807b02ba082c07d80a500f62dfc24a807e8417001405280fb00f6082c1c483950f560ad424b9439197a08ac04e814117e10e563d58abc87131eac65c42e79d221e32105c44716ee04ae173853280ff0b24095407b814a03ec03d807e814b001407d80a50416335c07d8b7d059200141c48621261a331a1c4ccf1092e25fc1bbc4b703930b4c24b87d70fb2435c3a181c8850f1ddc1fe420b88a60c4438d861b04160a1c22383890fe2125c1bb87d10a6633921bbc69b05660b4c24b87d70fb2435c3a1816b197e3304866810f219e4f8c07883768393433408781c9219d0e261158f8117fd0a1e3f88cb88417186c5b7822b1f022cf2052c005014a15220e4c3f527c502963f8820a80ff19e45b74005814a047c00280a503920c9c29987d9058601fa0fbc497096e1f643d382371579072607d8005014a061c24b83011545061e08f8a7282bb0b2424b812b830e12da053c0550d660412052c0fb000a029424b84b70fb2436c03d85f7059244a42fa930d197101ee24b84b70fb2436c3ca87430d4e151448482b526ce01ec083805500ea074a052cb6f16f6508c5bf822916a60b245b682371f062ddc3d39416810710fc5bb400581f6001408f8083159a047c1008497096e) (q (ReplayFast.packedGroup 6 0xa5c11d8239029e0c24324408f8f2a3682026c08f0eb201340968b6904ba0dd45ac822b16ae435459d412d809a023c12e812d0eb21fc45ab4137888e2d82096c4950eb20134047825d05962d9425b87db16ae1c3498685f505ca08bc94c83bb167503066468c9119120b6c273408f892e013412e84b70fae023c30d83bf0fe21eb41488297253e3202047c04d04ba0b2c09b93670156023c096823726524c34937900f0c260302096c04d03ea24640c38c7a811f0acc24b84b70fb21d0c86793e3006e4d9c03a87d721ae433406e805505a607d4122808f084205c40ad408f81f21ce4231812d129a023c49f415b990224640ce413784ba013424b84b70fae05cc0ad8c7704ba01340b98497096e1f5c08f82df002e04dc55c415b859608dc172822f1d462fb40ad8c9082e7125c25b87db0e1a1f64026825d05961a7c1768375190e32340e68c8907f631dc11b838f261a4354642900f0bea2f842cb855502e619ec3428633040e09aa0e6c04d1f0631da026c229039a013412e87f10eb22e3427a818517210736114804d04ba07341678205092a12dc3ec8743106a1d641728237059612c4175811f0de62e848b8848d0b36090c0bd826885d70b941178016859f01343ac8a77023e2e32102c759175a047c54441cd8eb20dd40c28ba102fe29e20c2c3e50a1105ae3ec816b039105c611b82e5261a4a6425f8268809b08a402641379052435c94f82eb039a05c40b48290809b0df412e804d026e125c0d18185023e1fc469c418595f613d458a4137892e07d425b87d70fb2435c3a1941327e6022c09b811f1b1e27b43514137802e4354575404d84ba0df402682bd092e12dc3ec874328264fcc41a808b01ce1fc424b84b70fae435c3ec81f5026e047c6a1869b05b605ac0ce4137826e13d4582885b033904de58e88670339013624b84b70fb21d0c9f980e72826022c3eb90d706fa07d40268137023e367c500819c826f2cdc43f819c809b125c25b87d706fa09741658137023e01340c2823705ca3a8c86a8227185d013608f8497096e1f6c3868421009a0b3c16d8d43045e4a649868c2f0c6617d4102404d892e12dc3ec8743057a4e6c9de8055009a0f1c5074137892e12dc3eb8829002e04dc01c941921aa2bd209bc497096e1f643a19413011620d49f987d721ae435409b437d84520df21dfc2ed0dba186c3ad83bf1c7a119436c93b1060d0df612e8ecd092e12dc3ec874304ba0df408f83d327920e3c69f447184fa3eda1e9c7d90e8620d43ed870d023e0bb4165817f1a6e4c3495a90d50bea18cc1028c2286fb125c9b583750b0e0e3c57243758dc211e212ec37504ba1d64538811f16b22d9c1be8b69092a0b54094936f0e090df63ac8a71023e2d9c258837d092617945b0437d8eb20b04538943902fe2d7212ec25d03ea091420d837504ba0f4c160849703ea12dc3eb87d921ae1d0c86d8105020e1aac01b85f506fa047c648891f190e1076073819c87a709740fa824507a6106e16982c10d32125c25b9367277a1f643a1816b0392029a1e9c25d0582125c1ba84b70fb2436c35585f506fa047c333817f19090df655487e5154d09761ba8ab71946047c647825d195e25140fa81c90e6d09761ba825d0f5631fa12ec37504ba2ada1bac2bd06ea1d641be831d07a6047c11483e99742165402b817f17590f4e18e82bd14fa1e542ca882500ae1ef45448533087a172c01c869314f50df61ba875906f90f3e53583c78d3605aa1bac3a3092e12dc3ec87430fae435c0fa941327e6022c1ba8b25110a039c1148b030586067459c8527002e198c5794375823e0dd424b84b70fb21d0c9f980e7023e504c04587d721ae07d41e382291b42281c0ce43c7892e12dc3ec8743106a08a408f817f1b090e8e24b830086fb2a1c08f822917550dd61148d8c84bb047c203424d87463a8c657422f82da3cc2109c497096e1f6434c82c1009205ac03641ab880e2da209bc1f515d6215457480e7026e2bd40ced1a9052a31d20c8c43f007106166a184ef09a5056e16f869f046e4ca4986926f0812403c3098f45004219d2060c30705da1a8401086750425005e060824d0eb212c409382df02b610fc1e791930c4e122c2288799083a19a401c825f0522107c2b882a10476148423784770612005c8a283d307be12ec3ee87b3152206ac573415b89621d64093815b030a15442b8916506fa0dd41bd84451d4e466c12680c104021d64a0582df059606441088039053e0a4480085f524fa1b3c25b87d90fb61d0c386867b0c7211ec6aa41858962061422e824d01821d64093815b04023d1488f9403096e1f5c238846914ed061612680c109621d64093815b040211140ce803907be0fa425d87d70fb220a43a193cd08e25064578415b849a2a4200bc2cb045e056c86e801681831d64258914f01920b7c06086ed05f1030606482df09621d648a7824d018210fc22880390ae206144058f45223e16b421f80390926107422884b104ba400486e85f52262106c3b883f7117a0f1c2824185892612dc3ec90db098503063ac80c909620b7c8a784c1030a03042b585cb045d15ae9d087a2898345942b58ea709d2130472d41858eb2093401c8493096e1f6486d84c30962453c7a281850b5b0a7c18c418582b6061412e44c3983a1e545ef424d8eb212c411b932905ca) (ReplayFast.packedGroup 6 0x8a41f28b5c804704dc0cf80c1002e12c40e68497096e1f643a190db049a477c3028c87010a1e546c6848d0472008a126c497096e1f6486d8743002e12c463587952826346c042848d02fe008e25583ed0c5a0cec0119409241108e60bf819e839b2e0c5d19289019e2eac19d8ba8826f073409b82d3092e0e449b384b7277a1f6402a8743219e4f8c8ef80e901ca01d41148931050d04de0cf81cd0182081429984b7097609340678239026e2d92126cbc107ce11145d84239819e086c103844717320eb45bd42078a922dda102c7d90e86477c1148b5e839b073416984970722005c9b384b7277a1f6402a8743219e4f8c06e803700ea08a44888286839b03040b9419f833e030400b8207039a4d8c25b87d70fb2435c3a18769040a1a6c16d82b927ce1814097803701ca08be0cd819c839b0f7c1178497039a12da117c0c1045e0b542ec9300845f2f1c06783e717ae116c5dc4207802e03040cf83df040e2e0c68e82db26020f9c2da8d0f026a116c22a8d14840f03040b98497030612da0b9c01702e508168ef8ba2833f0fb40cf84bb039b1f640d5c74301b20214302419f89761f643a187d71052435c0608017033e2e0c68e8c6b131a46a499e93f32826022c34e419f8976060e3ec874303064f8a0b9c22916a905c621582510cf504b615b869b05aa464426340fd963a068c55c40c1822e045406040cfa3be1d0c3ec845f082d03063ac938c814f2b843ca8aa4810315a42748298809f0fb404a804d81fa100c1ec4017848a005c027804d01f60202052c2231745013e08f82c3009e4b1c0268245002e03ec182807a81030e5403d404d848a005c102804f01021eac040804d048a005c03d8253092612dc3eb882904461c54648404d809a091400b82530a660b7416182370fae09343ec40818102091400b807b02e602940274081848a005c040807a809b081c122801700f6013c02687cb0fe202060cd8c80809b091400b8253009a013c33887f118f224640c78c76809b047c040804f09ea091400b825325020132040c04f09ea091400b807b155a0804067404f814e091400b80fb0102013c129807b0a661f6486d821b01821e545d540c1823e091400b80fb0102013c1298171014f091400b80fb0102013c129807b16ce14cc3ec90db225217d4117804f048a005c07d87e516ad0206122804f002e03ec03d80c10729013e122801704a6124c25b87d90e8601ec16b93bd01e21f5c9cd80af015a067c096804f081a06ac10d9323014e4fcca098a07010106ae16b82452646029c0828107128a02020cfc11f048a005c1298493096e1f6c38687d921b61d0c03d82d7273602ac161804f025a1034210819f046e4c342258507201e17d430a86330a9a485401981ab282a2cd433d838d106a504c1ef8b1b010a154c364850483572adc421806c833f0b5c579885500d904b6122804f018200bc00b807b05ae10341298493273612dc05687d70fb2435c3a1812d043614b4a09808b039904b6027819f005e06aa060c11f0259013e122801701f6030403d804f072908be1118b5881830304103c245002e081610e807a809f047c02741cb846a12349cc40c1848a013c00b8253084206ac11b807b05ae4ef4078939b015e02b408f80c105d209b431981cb044632320e5c2230a661f6c38687dd0f661f643a187d70f8a02ac249891f190e0fec2558429066602c41cc8c8481631f1424983fb08520f9408184630e321dec3d28221209209f405884e28183088c06041ab848a005c03d811f02e7088c63b404f848a005c129849301f6067c0278173057a2a1453f8049150d013e0cf8245002e094c249807b035608dc0e5821b009e0b0c3e341cb8a661f645578ab526922ada0d5c2d715e2084c579419f848a005c07d84b1024e04b60968245002e094c2108507089608042a692150ae504b6122801704a603ec03d812d14ed05ce122801701f629c2096c2d7154e2bc4273804d15ea123410d85fd15c9013629987d9278a2ba200bc04d08a604b41148016825b05cc00b82f1025a1d645b38b65284606aa0b9c759009a00bc096801704522d5a00bc12d009a1d6400b811f16b20af40b98bab063a0fa20b9c11f005e2e320b8c533150e41043ec412d809a114c096414f9036209486b8711029d05363a180a6825b01340a6812d02e200bc1148497048a103425b82b30fae1f643f190d70e861c4c866817327a232b413d8bea82e70b4c24b80a724e905c6096814d0452072a096c497096e0134096811f029a05cc1028237005e0b940cf87d70fb23a8c86d840702e1067e25886f5092e2f840608c8f191245cc16085330cce1f6464287a705de095c0cf4205825a047c63b814d044e30420e6c10f021a015406e80ef0e5e26d427641cb84562f7a0a7c10d014f435c34c810f025e029a0a6c245009a04b408f81f50962053c05b81cd0452106c63f40b7846e05b490b9329029a00ac05b81cb08fd073624b8c77096e1f6486d87951a81053e08f86270152464c3cc826304be0a443798297047608e40a78307049e11cc27d4173887e0132096c04d08a6005e00b804d087e14aa00bc759096215d400b90d5025905c625886ed08f2023a096c1710fb204b486d879515e505c600b812d09622aa41618479154e198c376412d809a114c0268627002e098c3cc825f0522))))) (q (q (q (ReplayFast.packedGroup 6 0xcb40098017018229ec56a8201857a04ce07683048027008c028832d0182005c258820105d60b8c3708133094e123436b83f7117a004c3198fed21a24ee424b84b30fb61c340cf85ff0b610baea0182b7096e1f643a191df05f10ade53a80cf15090806258845c833f29d41758ad680a30cb40608051056e067c0769289060a2a1a053c0a70a65067e01180510182111c100940b096e029e94687d880a30cb401180c1002e067c053805114ea0be60c58ae2814f005c01c85330fb2436c053419f80460b1c37482f905be067a196c11f00450c965d78bb901ee2dc2183cd1f02ba03dc6914305892e14dc25b42efa53e49d2175c49703450b3e249849717490b2e1f2864c852347ac40d427d87c212ea01ec4950079093624984f684730b445be420588a22aaa0e5c6010a6500f616a803c835336340678d9c82ef36846c792891a3904b66c780cf1b3d013e9ed8d1c8047008c060812d009e09340618239092e02ac9d185b8809f013c09680230182081413e849702ee2aa45818125039505de13e80c1004604b40278205091202ac0618451012a47e40268c77050e05dc0d4427d8182008c096804f040a2d645d58795104a11443de843d173d081600b81cd040a31ac6479289190d0816055820501862c0c569928915f5081624b827d040a477c944874119ae435c736427d892e057489a8e6c839b2e0c5d192891755013e09680230182073413e8b5915521234027829084fb073421f848d070e04b401180ab057a0b2c13e804d012a00e42998ae527361f6416b8743157e041c3d18267010a0cb419283bc812b0fb404a427d804604b4060827c8597008c09680c104fa0a440c58b04852302ac0618287273509f653c80c30471073609680230156030400b81cd16b231ac64391df019e1d0464690d7067631d464841cd825a008c05580c1002e09f40e68a7915f61dac06787411602435c19d8724839b005c0608023025a02ac0618291039a125c9b593a304d50a6624b942d09720b5c3ec874304d50a469b18239050e043c3a78743043a09aa143c2db05ae336213ecad30186067a135c15d23be333a096c0c10962049c01180ab26ce04b2131d1df178904b601180c1018604b212ecb8b076a057212bd33b0b6a160a126caa914f2125c0d18af88397114457b4023818212c4011812681ff033c19f40ef85b6360c273824e819b4ea40ff93ec811f14c46704023811e033407f849701de008c00b81cb123e32146358c5b07ca1f4415c82d7285a1f6405780ad0e86041c082808d01ca15bc48f82d7190a0f94a1680ad015e003c8f084970fa21f643a1801718d6114c9e487d721ae04343ed870d0fba1c3c3d981df01f208d4228839c846b11d42a983a106c6109c19a85d50cf5072e24b81a3043a33320d4cccb1af606b46bc408f8722033407f80ef011e125c25b87d90e86005c48f8c6b18b618149f382d7006e4e6c9de8173815a1282047c0ff092e12dc3ec874300461224a098085011e0fb427884d709560e3492381730b55023e07f818b0046125c25b87d90e86504c042845121b603bc00b808f03960fb43e981a88317125c25b819b011506160458544819b08d40c580ff092e12dc3ed870d0fb21d0c0778017030a321463583eb191e03349e48c770f46196c319825717c103360668c76830b125c25b87db0e1a1f6486d81850f2a34446c2824d1b0634dc3d1865b0c66308c12bc55504f219fa127c43f1afd09360668d36846b05fc0c5c0ff092e12dc3ec87430fae435c0fa80ef002e062c11a91a918ea022c48f858118d5022e3eb90d723521f643a182bd27e6504c045824c8317008c07780ff092e12dc3ec87430fae07d400b824f031631aa127c3ed09121f643a187d721ae07d400b82bd27e6504c01b80850d9248243e981a92352093606e8136835335ec1f3892a83170ae430293e701d203946488137a1ae1a6c16d812f033903fe06080ef16b2008c09b848903162dbc0cd8bad09560fb407f9247174a16d429987d90fba1d0c3879413010a1b242788453173e162c5d483e70e05062e0bf80c116b24d8c25b87d90e86504c042818387da03620b9c1e30316044a0adc49703061f42077c02302b609341698497081a4d9c25b93bd0fb21f8c11482230e861c4c077878708a631920adc023049e125c25b87e30e261f643a182d3277a1f5c9b381f5081a08a40d480ef07e21e1c11590cf27c603a4072815b052a24fc4a289271231056e86b81f502b647ac0b9424f818208a45ab822b244a2cea126c0c1025906a624b84b70fb21d0c16993bd26ce08a4077822b219e4f8c074807507fa1c8c1568919244a2322077c055002e244486793e3006e03740778075035108e65ac821d16dd081610e8cce833f08740ae406b8a4a01aa0b9cbed19024894634412d872a19e2011c12d0046030400b8137092e12dc3ec874302e6321c8ef8c6a82e720d49f98d7d01da344209bcb59030a2e82096c137092e0b4c9b384b7277a1f643f187430e2605cc8ef87870c1e04b41148ca118f6328c11180cd18bd04b609b8023092e0b4c9b393bd02e612dc3ec8743055e041407280e9020e477c3f187130fae435c0968ca51262088c0ce412d8e860abc0838105106a04b46d94173896e1f643a180170452433c9f18c711222088c1fa4137804603040b982050976) (ReplayFast.packedGroup 6 0x9dc07a405189621bcc0188013022a0c941a282868063047c018801300a203346cf822b18aa17e46b540cd8062004c02883e7019a12ec3ec87e30e861c4c0698d4305a64f8c1158787010a307c0a08d0c81a70144009803107ce033425d87e30e261f6486d87430fae154c25886f3001617e4266857103ba3db4124902f1a3903360098115175a08ac5a885f9173900c608f8030810312541774031892a004c02881f500620f9c25c87d70fb2435c3a180491d420202043d1df1a3102068d48d3f13a6059a024c495002604545d4812917aa13345cc4031892a004c028811507ce154c25987d70fb21f8c41490db0e2600c40ee808105b63a84a0c86c50426342c6b0863301fa038c234842d0126012401540818412004a018c49509661f8c38987d71052435c25886f30026133406691a9010242c406b8fdd201a3fc4018810101ba021a040c5710d960202066c115171a4a6c251811b17022e5411f93a680a3047c0668283019a04f408a805119b2368450782fb175901460fd826504ee1a94281849700a1033609e80d3022a03340a98cd4819b096c0fd83e70199034e24a84b70fae034c08a815d0222094a069c495096e1f8c38987d921b64a6c87880d319ad04f609e825d0507367c1118cfe84bb004c25886f3068a04f409882cd09761f643ee87e30e861c3c3898115040a33646c38bad024a50b423a858b22461ae424585f50ed2363c0968047061e165a102c20503f504f600984b10de60d1409e811504ba0a0c17b815c8507125425c87d90e861f5c15c825b0c0a4f9c01b80e5010d09761f0828284b71bf45d4413d892a045425b87d70fb21d0c1298125277a4e6c09e882921ae1a6c15c860527ce04bc03a803701ca096a129c495096e1f8c38987d710520a5c102811b04a6097214bc19b16dd0a2e68794231a410a1e5cf9423176d033624a80cd0972143c67e425b8dce0a52124c1f527c6106c0428d6d0c1634ca118cbd91d322e2a104c20917563a645c14209a056508c3198b8925322e6a0eec11521e207746d0875517b107760098115253607747508baa840b09943c341dda53635020e3c2d10d49059616c869b02c904f60cd815c80ab1a6c02a842501e218f43b78383016a1cac38084d508c60a2c18a813d0492144a0d1c3ed034501fe15a849700fe151a0d1c09d01b10646166848b04621954166858883170a5c3d64185862e15fc12d4175846e403c0da417185ca4d3209dc2c3081104c61f282aa80473a04011404d89120132092c2d3050d03f604c841480e710840394005848a0012063c15d196d014e0e8805281830914129407b848a01ea049c093038d022e176836480470a7c2f740138182014c196801314e2125c063805301160cb4556401380a6008c009808b01824bdc24585fd065a29c455c80fd05b622f4367843b09ce00e207ec053065a008c009848b0bfa030453892f7087e00e424b84b90fae20a407e408b81160cb40098053040903f655c94191569022e045832d0322004a045c53300a60c0404587d921b60cb455a8ab721e20822045c013004612242fe85330fb61c343ec87430fae20a4180832d0182014c00b808b01fa506455c40fd865a014c55a408b96aa2da45b293e70c72154c0b8408785ee04da029c01308a20bac0098023002e0cb4029808715aa2c3c24b81a3160e022c58980fd162213fc0c840fd891217f2045c2db09ce0642043c013065a0bac011805325ee0e8c5884053824a0bac24b82bd065a008c0098017060203f44428ae101162cd40d1857d0aa60b8c58d84b9060a12243ec87dd01d2039423e87b30e1e021404381310312014c18693610b1644cc2f1841f043a16d42378acd22d60d945794131865a0c0407e8227153d03f60098023091617f401182eb065a0b1c0c580fd237e077207ec2eb092e0cb40c284b70fb21d0ca098087010a1f7438787b3002e008c009813b02620af418280e501d206241f38553031603f44468053061a05d40eec21d159d014e029836882eb008c17a8013058e103c24593610b161ac42cd85e3083e16d4200803315ea05d490f4185966e054c0c2413b8026122c01182c705d60cb400b9331026217f42b882eb065a04ea0c2c497030a2cda09dc1dd0276062c55041dd844e2a72098c13105f1022e1758497065a15f425c87d71052030459c81dd01150c062298012824b0bac24b8124827704ec2ac827920610bae009845105d60cb40608a7b065a03041f3844f150d0bae17580230262004a175c0c100460cb453d83e709760c443eb8829151229dc175855d06010c4624a8a88860303041968a89033629ca175c32d0182089c53742b7887e12dc25d849307ce2eca028c37716f9004e0098051065a2aba117c497096e1f5c86b822e8413005c552419fa1f60ed2073c49726de44d416083110e2a1a2c63a91a901ce03ac14a881e80a3004c028819f04030ae4099419f8046005c08f8aa480a30304009832d14e1004e009832d0182014453f849706022c92028c02300260cb40608a7f092e068c58a848d031617f45934013833e005c0098051092e0cb407f8ae10bda2b7a0cfc32d00a2080401180c1002e0be4306819e80a3004c19680c1002e0ada009c45b002501261a482088027004c028832d0182005c15e82eb092e04cc56f804915c10bae07f8a748027)) (q (ReplayFast.packedGroup 6 0x11c00280a30446111468a40a385ae00141f7834d002614cc109939b277a1f6405580af015a03c43a180d9010a02749f18d11131a340468d83e50322344c081822108c6179c3bd8470812f047c002803102ba004c08a804703f62e0c16480c10a661f643a180a304422d0c64e8f810ca61584309862b012d00c608f8031008e029416b800507de033c24b801300a2023c878811101de049404e86c909223632092c24f1af903be24b83e50fa203bca1641118a664e6c077c7d9015606aa052c051023e033c0098ccf087e334427f8cb90322335a047c81b104a435c388810f041a1812028c2d3011d00c608f8115019e014401880a5022a033c0288031087e0e6a028c0cf008e045415c801300a203bc0548ba303222e32077cb6f16ea064408840a985a20932028c1150a6613fc0288baa808f047c023406b87ca2dca023c00509621bcc02380ef02ba01ac060822303363472035c15d024a04241a6801309ce14cc9cd93bd0fb21f8c05780ad01e21d0c38982050252283c68e834501520fbc6c38d8f07ca040c0358fd481df011c092814d02a603bc096843f1b2903be0238125029a054c0678005002605d499e80f7105a03bc86d809d0d92124487881a881df03bc6be417599a210ec667414d808e0494002817509ce11440964083822a088c5c140478106057408a8223008d020e041814d030e0612041c14d0106061608a8b6f175a2eac0cf90f08107053435280cf022a020c21f8bc482eb0ae4126414d82ea061c0a682d90309061e08a826482eb033c00984b10de60d140ba81150062061c11180f71741061e5e6843f178d061608a8b6e82eb0ae4273824d029b04545d6412989ce084c6d0408f84ee0a8a044cb8928462e2a041c083175a2dbc0d38ba481070ae413286a5049a2f2a023c15d175a2e0c16c84e7018100c60418b74800b004c018931b000a011c66f8223023e35da023c089000a011c08f808f02ba07ec4f082fb1af1023e15c80cf011e0b5c094814d087e35c20a6c0cf0a6210fc6d44047823e02240028031002605340ae82d703f6278468780470a6612449cd93bd1a6a1f5c3ec87dd0fb635bc05780ad01e20ba40c887430f661c3495a8d710c6602c20a6c089000a00c400980cf029a05d46b881911a6905d604482d702a70ae424b84f6829b0ae424b896119960b4c3aa82770f1a0b847bd93a50e86155a09ec14d0f1904a6094853109fe35ca094cd79049a36aa047c08f1995022608f800502520014044811502ba088c5cf4089800a02240678245000a00c4009813d26a2054c08a8b9e82a7033c15c90df05e61e443de8115056e2ec209ec11503222ec2094c1151769022608a8b9f16e2071c5db40058062004c98d811f0062004c0448129027a00141118a011a7e0bec17492b5030a367209ec129092e0224018801300a604f466a8a011a320b5c1f3942d064212e405780ad1b161f5c3ec90d7021a074c6ce81911a7d04f6094808903f604f4111849719fa0f9c321413d82520acc0448031002604cc1118cc5032233ba094c089025204545d441298112045437e40c5822a2e1a044c031002612c404482450592011c03980050a661f643a180c50dea028c16b82130446046e0ba8d408147004c08a80a30446207c042818c818b14cc3ee870f0f66091400984b102520b5c9cd822307ce154c08d89b5092234dc23a858b232634e4062815306c504a608a8223171a12c408dc02f08b9022608a8089027a046c094815d131a0bec68d4129892e12dc3ed870d0fba1c3c3d987d921b61d0c3eb8053019e18149f390f11b1a00dc07283a519ae281c16b939b277a01d405782ad0a2210fc39181291b2504f621e87d921b604f45c190f1175504f602881fa811302240c3811b1a0202240c3811b092e12dc3ed870d0fba1c3c3d987d90e861f5c009860527ce0f9c2488cb905ae4e6c9de80af00ea039401b89b51a6e15bc00781df0279061e044811502222e320b3c43f174904461118b6c8113004c16680310222125c25b87d90fba1efc3d9870f023602240ae898d05ae0f9c2a9939b092206446888d1308ea0c3c2c583630666054c68a87b721e60f2c1fc846724a6104a0a9c2d7273602b405793bd092e12dc3ed870d0fba1ecc3ec87430fae03c421380b08113125c25b87db0e1a1f7438787b30fb21d0c3eb8013019e18149f3803701ca12440c88ccf1afa27b41f382d70112077c14c93bd015e15bc007813d846a4b72094c09103be08d208dc497096e1f8c38982b3272609dc0fd40f9884203e2088c013006204540888b83019e06445d1411183f600c400980cf0322034e1118b7481472eac9f1821f010a05045a740518fc61c4c3ec90db21e208e43c34031823e004c0288031014635ec61d85f91a99028e018801300a204540518d77176a01fc6d784cd1a95028e018801300a204540fa80d3014634d44dd818705b6139c6a2843f1a8d028e009811501a6071400582e50bf23a8476f84830f1605ec0bc83e501464b8c08892c305160b6c3c384b5074904466b7929b1a3d034e5c784cd050d014608f803100a235ec068c22319c50146018805119be088c6bb40518062442425886f30026014427380c101a60d1408889e11a1e03446bc4111a84604061118ce081a7442427380c1060e034c17b8223074d034e6658cdb019b) (q (ReplayFast.packedGroup 6 0x134000804f88b60f941f3822319b501360008013054e0acc24b93a909721f5c3ec90d70e8643349f190cf01ba00dc86b90cd044604dc4c2829480971f643a190cf02ba00ac0768cf080930b4c1598497275212e43eb87d90056435c3a190cd27c6433c03a803707fa1c8c1e782ac80570b4c023841a803f12ac04e83ed0912457c02684d70b3e02540cc92470b8a078c25482a122f5001600980050186068c0098115000a4c6c00f9363175a030c5d0802b07de036404287d10fae1f644148743103e18140838bab17060a142668157265900ae00f8013022a2e84002931b26c62e7c37187d921b616645d584cd1719007e00980050186068c00f802588b6000200fc0310026001498d8115003e118424a854f177e2ee413e87d90e861ee49f191df02de02147498b8a803f004c0028115009e00c4061931b09721f6400f802504620b5419c85b5225e0a3417280a2804b1f643a1802504c5007e0098001022a013c25c87d90e864f8c04280c3038a0b34266829d03de007c0a287ac803f2e043ec874323be2e4a002c013022a0014248801f00562eac00981cd02560302015c013022a0014248801f17560b0404e91130d92457c0258b9f0b160b3c050401f802600140158491022a007c024402b8026001404e911309220454364915f0096162c01584930446081a015c04925ea20943de84b9044614d2002c115000200145b78ba100562eac1f28599104a1ef422382cf096500ae009811500020a9c07b8bac800b04540028031003f034c94481fa800b04540248013022a00041538005092a088c5bf4005802604540188001054e00ac3ec80050e86124c2a780c123be007a027c3e508650016002822316e5001611183e5000a0572024c22316f900c62298000805712e4111806a804b004c08a9289172617e41158b46803f020c0ae40078fb2011c3a191df1ab5001613282b309721f5c3ec87e30e861c4c86791df05e62dd45e3824702c9000600980050062012424b801f000e0fbc98d80c301b2047c042809d004a00040ab914b0b6a0aa49f1874110524cec0274025800a012400f801307de00c406180d9013a047c0288013000a0fbc01880c301b2026408f8093003e01240e282e5041e05e401591f9004a040c68c40258026024c00283ef0062030c06c8099038a0b941078179005647e4042811f2636001c00f804927c61d040378ea1004a34c2027c22b18a900960128d9d2512362a012c2d304ea0a8a003c11f002600c498d804f002600c40e28025059a007c024800509621bcc1f780c301b2026402f8f4902ae001c8a585c90b8605a435c81e504c1017e1f780519a7e354c0528d08809f004c2668030803f047c00980312636007c0248497002600c4002804f00a20fbc06180d9013a0e5c0278005003e0144043804880a30124009803105a60144151827b00be055c60e807f183d021e16d84e7088a34ea02fcd0b28463432027c01f0092004c01881c505ca17e4000804f010e47e404483df00bd022624b84b909061f6468e90f91b41021e0408176809f0b4c02882a304f6303ca118c0c803f004c018931b002600c40e28025059a0014258808701121bcc00f804f01fa3d24198815707de030c06c914b000e17242e183092336090c0b4837f08ce04e42f9404f809200c400283ef018634040ad8d04803f021c0248013006202ec00f80ab26ce013a044c4510009021e0098031038a00940248005019e01440438d7d025a0b6c1f780ee810f00140098031059a12c424586f322461aec2d1859d0c220cf41f780c30685012608f801300624c6c0098031022a021c02480c500022e62024c087022a01245ea8ba917ae0b5402387368093004c0188115010e2f5c0e28025177a021c01883e50091021e0098031022a021c04b8b83171a04542fc8b43028604fa043c01300624c6c0438097002600c408a808901ce000616481c5027e00040fe803a810f004c018931b012e004c0188115000a13345c0808702ae4e9a073cb9d28462e6a051c7fd1735025e08a8097014609140e68097022a028c5d584ff02cd028e00980312636025c08a80a3019e2e8a051c0130062045404b81c5059a12c424586f32246168c2ce833d171a0b942fc817b168608448cd8196812f00c4009931b012e033c0098031022a071400280a301ce0b948fc83ef00bf030c06c820f02f2017a073c3730d4a2e6a051cbc728462f1204bc01300624c6c009803104ee0454002808787de030c26680d906e60bf2018c11f0146025c01881111402021c17d8d9c810f044401880e71b3e025c05182d7000a0fbc24b80130922360c3e883e50fb250b43a180ab071a34fc0c88233010e362a073c031022228040518097000a004c07b8d83013a12443648d9d01ce362a088c2230145040e15c81331b15028e00283ef012e00c4009815d020633a405280a28207027424886c919fa4a2467740a585a603ba051c11f19a9025e08f8031022a096a023c2b90fb237843f14031823e025c05180c10a661f643a1803102ba0b5c9de80f1273602b405780ab0426004c164800507de011c25880d9010a02749f180a50dea046a052c0c10a661f643a1808527c602ac1c687db0e1a1f743d987b90fae05740098451046634dc4da8d3907ca077c05881030c6e18ec26881f103ed028e04b803102ba) (ReplayFast.packedGroup 6 0x2ce2015c001005e2bd200cc0c100f6125c00c802587b61c5200cc07b048a01cc000888d164e2bd400c8025002e0004258871b208606843098507288a112a00cc00100f6223400c802585f62ce200cc001163a030403d82d7277a2bd4078939b015a02bc29987db0e1a1f743d987d90e861f5c4468017048a088c00c8507089618cc2a680b100561ba432580348047008c012804900022b3c16d884b02ba139c565801300962b3415d868b103e3cec07480e5045d012e0ae861904022b12012c19b00460004571804900a6000444682d707220ae4299939b277a0c143ec80ad01d20ab43a187230122041a011c497004600940ae83eb1585009624b8023004a003401c800100a6012c03888670e2a3aac41693db01e60c0a025c023092e03dc012c001163a0fac5714023801a00e424b800100462b3c4258ac307121a6c16d87d1285a133c19c87d70c7a18fc2db90d7235203cc078842524e20e0c05a872b08c613542c88315011a0b2a011c023004a00ac111801903364bdc0008ae304022c9a015c001166e03dc58c4023801a00e40008023159e0e2405f402580022ce407b8b1a80470b5c0068039000214cc273939b277a1f5c3ec87dd0fb62c74571888d0b9a02bc05681df0e861ecc387870d05720c1408382010ade2c9c11a8451162500660008b0515f203dc55f40018002009400b8e3b0099000600280010032009401184b11bca2b4200cc00500560094000801304562a3c00c8ad080570004011802b1706009471d801280570014011810922c50096002800101f6012a000c04d0056013c0098e3b004a114c011800100260c9c0e582231589013e0118001002600941538e3b09c900ae011800100260c9c01282a708a62c0c0e58afa804b001402880130056009402740518026009419383510e4d013e0c88af0804b0014009802b004a003401c804f055e013412681911c7601a2027c023004a00ac009819115c9009600280490a661f8c389804f00261e1c168804d1c760092027c0490046091429987d90e8600c2026c0050095006636580188097008c8b1400d801a004a018c76b15f500ae0158023080d00ae018802b00460004009800d007213fc2498acb05a2011c25b4031804600040158013001a00e427f8b008057004c0118001166a00c471d80230002003401c802b055e02a456640318046000459a802b004600040068039055e093416980308057008c0008b0280470014009802b1c7600ac009800d058a48443d185cb009614340c980230a01006695c816d0031012e0e282c505c61a8425584eb0f46172c065850d07160f3418c83c526f216940ac402b8026176c0154049864e004a015c117002601240158005001a00e40ae81cb09fe00145658453158900ae02480050026003401c802b009604ac53a404b800a072c018845314fd00ae0028013001a00e416b804d0426012c3728e8900562b42026c33709fe012e002887f05f501260028acd000a2a1c002801300922b8416b82c505c62bcc9cd8237015609b41348237095609648078147034a15e426d857e80930cdc15c82d7000a2214006803903a203fc59a8b250a661f5c3ec87dd0fb64e6c9de83050e861ecc387870d015a02bc07880e90c0a15bc276872301220f940ef823508a22c42018ca8709fe2a12015c2e31cfe0a22012cacb0f262b1200fc28f2821001608f80018026009406181a300260004012931b003e001424b8031072e116c00981c5074e120c01582e51a8100c6000845b00260094266931b003e0e9c0188d430002004c0128005038a062c2414031800a125c00f8013004a0e9c25c87d90e86133498d803103ea1da402483211a0101263ec87430fae435c4f68d7d1a2618149f380e5011a0672015c1c5092e12e424184f90fb1009600f8005092e004c0298025072200c4024802b0972012c16b83ed013a07e43a790db0415012e0ae9289199d0126002801f0026009424883ed013a335c16b81d9273500ae1608699092e1f5c3ec90d70e8609ac79d881f05ae00dc097810d02e6043a012c00108b6007c1d38005003e0124012802b1a81009602480250062007c0028497000200ac6c68da106421eac68d4049804a00c400f8005092e000400982cd054e363c09883211a3a186c9868d42804b007c00083a7088e007c002849709721f5c86b80248057125c1d384b90fb2436c2cc8ccd13ce0bea012d1a9092e12e43ec87430fae20a499e815d12b633449f3860501e203a4117401f800a004c00f80c30062068c000845b00264c6c0e281f5092e01240258025026212e40158a6b0391009624b869b00fe00943e8843d1b49012e1598497009636cca1c8dbe809701fc6d883e509060b946ad404980264c6c0fa84970092012c09884b904561f640e487431206477c0ab89ae809701240fa84970d36009425b40498026133498d8d5d002613340fa80010ce2014c0248447000101266a7869b05a60acc24b83e50fa203d49d48faf27da1f5c3ec87dd0b76175c2e985b721ae04bc6ab90cd00aa063a012c2d3056605aa00fc025003e004c0268491000a088c024849702ba012c94484b907ce3372024c223009610f4670401f802600040268491013a0e44002801f0d9201241f3810100fe0342024c05304460122026c0050002013c0268497097200c4111804a809b)))) (q (q (ReplayFast.packedGroup 6 0x35d206fc0011b2d034e0008c7281a3000469240cf80022b72065c0011a2d03260008d2c818b000469740c180022aca05fc001195102ee0008b62816b000464d40b38002322a058c001194d02a600088f6814f00045fd40a580022f9a051c001169502860008c2881330004627409780023142047c001188102260008a9a810f0004597408380022cc2040c00119cd01fe0008cf280fb0004669407b800233da03bc00117a101d60008d9a80e700045e94071800236da037c0011b8d01b60008dc480d700045994069800233ea030c0011955017e0008dac80b7000458640558002325a00dc01b0626485c133401ba572006c0b6814900aa07b200dc01b03c205b40d9401ba5720c4c0b681c50186006c95291cf00fa052402ad0390a2a06da025c0010242366201fc7350ae100f601a8115007a00046698ba7007e004c00082d71b2200041748d1700ce36646cb85fb09361a1c31990f110421c3402585b11ae9012e1f7808e807f000468b800100ce366494481da807b000401a8115174e334c6c8849b00ce366468b82b91b3616f438a9395035a00fc4168d811916162c86d932122be362201ac001006a0484033803d0096359c0008067044633e40a883288097012c090803d00aa4c6c02bc00104290156090804b0099014e00081bc8097000401e8121009608a41118c732636031a025c001007a00d408a812100ce379402580010956137c2e285bf00ce3794729865100a64a2402a8275044633b45fd832324d6052c185405583a20ad434c93d11ef60bfc5f1878b0f1a16342c987431e7603a4125864500ee024439182230df1014e00080671bca06f2025c001073d00f6000812100ce00f46968dc7055e0b5408a8bd10446008c67c805b04ea313c11485f9195100f60008121009608a401e822318e6031c2fc822b1815012e0008121006a0454025928908a63562028c001172d013600082168097000491d82b510664a24114804b01860b94026804f195617e41b6404f8002016c12b827500de2f9a026c00117922f4c5b184990d8e16d4897404b8002088c2c74047800235a201ec0011a0d00d61148001008e00f401a81211b8a088c6b28de519ed011e000803d006a011c0908ca91b8e088c98d8cf8808f011c01e8121022a000413b90f1104e1c4c11193d116c62f4c98d8b78808f00040238001006a0134000804b0002048406f800118e60b4c24d82231a0e031c2fc803121de0122026c1211a59012e0908d2880930b4c15993d105c204f43c5403d806a00f40248115000204845e78ca70446359467b85f91d4200c43c593d0809300043c0804902423702024c2d50d4900f601e8001008f0484695403d800200d416a81211a522684696863909324bf42ad882d10621d0c3a980df05820b5414091ec806b00040908066806700042d9846c806300041b88d971a2e09e4614402ba1ce018489b40238002359a00cc0011592088c57f4017893e1202009c0011a79003600082231591001e0008cfb283233da002cd5f000300643ac8001000a005c00c805922c50006002800700022b4400980190eb229d400c82e5038a0202000c00700022b8a003c005000e00340118019002601240e285330fae00c401982df00564a7c02a4033809214cc01887d915e613fc8e184a308a634fa018c049006213fc22980011ad500c60008d6c8057006419382c507aa14ca011c03500320b9400680130092071416281170a661f643fe802301022a1a011c00116710036006802300a6001c00680230092125425b87d710522b9422985a08047006400680070026012416681c50a661f643a18605010a008c22980130032012429987d7038a0b34172848b000212c437986bb22461844315817b043200ac3c08759150900ae00c875914f10036006800115e9003600c80070026012416681c50a661f643a18605010a0034011d10f22260a742ce868f006605ec2e4850c801b004c026801300321d6401140078032001c028800d092a12dc3ec87e30e861c4c15c860523be02146ad801300ae470c2c580b3221e34e2006c007000208b2003c00700d20122003c0490032001c2108035058e000400981c5095a410c2d3936d236e0f7490a83ff0c5d001e00c800d005600e424984b70fb21d0c025801300620abc16a803d260209d42da80472572001a023c0a7008e3122018c0190056003401c8493096e1f643a1804b002607143eb803105be013c162929f0ffa015608b8b9a809f1d0c027804b8002012c39e402b8056015416a871f260218cc2da804900be01a60538aea80bf00640b8817b05ca004c93b82cd038a064c0e1862b03de06fc0f540558056125425b87d90e86014401880538032004c0e28495096e1f5c16f929f022e29da028c0350056125425b87d90e861f5c027c019022e06c201ac0c9003100ae01a8048804b0e1c8e24023803200045828a890b9a4ea457a822b01560c4c55040198056009400c80fb00020124002804f08a6008a024c0050091013e012801901f600140538ac4809b000425881f2804b066c012404b80020014353822c804b088c01240358002029c593402b822e0062012c001000a006408b8b048033001400c4023959e2b2c3c08abe8033012400c8001280629cc0128a888033008c03d819b0032103403d82d7048a0004446802b00da) (q (ReplayFast.packedGroup 6 0x194c044406f807200b621f8124801b01bc096802d0eb20032037c117005b00b4037814300ee1b940ac4077844604b2037c02d2422049a016c0f5029201ac093806f02860144016808280df049c03580f5028a4a04041806f23d216540604051835a014200dc01b01dd01d62aa82790cf901ce2ca80b080e3121c033406f85221d9a00bc485070e005a034c6a702ba398a032c6ef0065014e0658111251203ba027c119003304543ac8117003100de160804f006d01462de933d1d56441c18f882c806f127434d8036809f12749ca404d88624eca024c1210001011e002822b044e02ca01dc03b0166088c09e403b843a08a403e40378b260252016c6e902b100ae242925a80530a94149802d0b16393a011d2390d51006e076831d0165001e03386f4800b028411480a48003013c08f8005263600043d5804d0025000608a80052636001c000804f0592047c03382b30046209c38982f3005249bc0aa801a80534c6c02782c9029a051c9878c9d21ce079c2a19137017a050412c80d70476078c1eb40238052019c0118005009e00a400382b3022a4c6c00091290ece17d42c58379029a0b9c1794029800a013c164811f00ce08dc807801b8dea06d2003c0052636013c1648115023e019c07d804b00fa0b5c0038f83046e0ba408086870936006c368912880370b04122814f081a4e82003c11f0025001602782c9022a047c04980670036001407d804b00ea037c00982db046e1e9c416874f0d8a4cec97e8c750c6616d408080ab253209bc80380e30af2019411e40058036013c08a802900ce0acc002814b00ee04c403781330046001c3c5878d21ae20a4750874318ea04e408390cf015a02343734007846e0b24033939304f64c5c04c4005822a013c00d82b302a60b2400280f700e6014411b87a7105a1e3497e82f3020609ec07180a3261e027c0a04005809e006c1648037000a01a40238237043e4c5c04b40058036045402780370566054c08f80670dde0b241228093093a001c14f82370056053417982ff1ef612bc0ca80490f1617d42088085000a10341a08e650eba4192015c237053e327498790ed075e150c06b81e90055001e3d3882d0e9e1e34362933b18ea173c31985b5015607fc03d800704f601fc05380e3200e0d2411e4037809e0b2406181570dd6053401d813e803701c402780670036088c09c81d50045006e038811502a6013c08f80370036014c0ea8050806f01c4027822302ca055c034401b8446013c164802900363a1473f8245006e162c03c83ab018643d40ea830901ae452a01bc49d0d320acc97a836b1036053c01b90d7025e1072038c115023e00a403380fb009603b403a82c10d320b6c24e8593272a0252036c8970e764e1a027c11f009e019c03680ef044604e2036c029023e013c03680ed04460202036c11f009e00f403680cb023a10fc088406d925e20941118711018e477c21f810880a7014c07d404f822a047c014806703a24c6c0618071009e01b403b80fb01ee03f40a986a480db07d403680ef00de04cc06680c880db023c0368074811f164c04e4071823e019c98d80c3022a00a40e8808f009e164c05c404f80ce03fc076813101a20acc03882db1066013c095408f823e019c98d81f5022a00a404780ff01da04c406882b300e21d9c18d836b103603a40728136811f047c033931b022a00a4229815b011e027405cc16b01dd027616d849d0d3607d404ac2c10b320c6c1b5881b006e435c097810d035e043a047c07701fa047408d40798b260202014c029011e02741f680d9023e030c01e8095088e0fb404e80d90186019c37a810b0b6605740b38ff721723f8c8088189006e01e43908529068e24a48544079813a01e41dc4095811e0fb404e811f01b2030c01e84a50052444c03384e109d2044c04a85b30dea05742b490bf0bc242e204ac08f07da027408f80d90186111c01e4029811e02741f68445023e036401a8028811f02740c180c3023e05040b34079a11e50a2014c029012a47e40094029817a00a4033804b0582030c03e811501f6027405c80ab018a01e404781ed00ea162c37b40c5822a03ec061807d05ae019c025809d07da0e1c1dc83b70b1616942cf846708ca17740558c751bba01d40808419086e111c1e886f5091d023e08a80fb02fe01f416b809d00ce012c1c384ab0d4201e40f6851f03020ec4968874f1bba04043b1840503c60afa03cc11100ce012c160807d05ae1a640e8839101e2423c8ab844501b6040401e849b07f637740a3874f0ea202843a1876f0ee60414083807901d60244391838509da15ec0e08163040501b6062853100d9006e0b580671e760c6c3a58151104e24bc1158223011e020400d812a82d7019c11480bf0456088c04c81390036008a000c0011ca5059e00081ba82cb00041b640678002019a0aec0010abd056e000857682b300049bf4153800248ea0a8c0011c7d05360008e5e8297000452e4149800221e20a2c00115dd050e0008ac8827b00046314139800233e2099c0011b8504c60008db4825b000457f412b80023542094c0011a9104960008b20823700045e1411180023622084c00119d9040e0008bc8820300046c840ff80022eea07ec001170903ee0008ba681ef00045e740f580022a0a078c00113f103be0008d9881db00046c040e78002) (ReplayFast.packedGroup 6 0x1240278005012e00bc95d80a2800f0024000800f0012001c0188055003200dc0d98033007a00d43e9934b007e009400d804307e500ce00780310012001c01b80b7006500de0b080048067059c987803a8063003c009402f809e028c05480a700a2025a012c0551fbe43f42c2861f0027002400080570025007e02a86f1001200042b3801f07da16bc0a8803b208a00dc0618442803f159c28d80090002007c3e9815f005a018c27e401f8a360024000803b018605f40488e84803311142208009023e111c005843f009e108409380950002019c0038033006208dc0178019003e006c21793a105260092018c5b300ca057401890231fc60624036401f803e002c11b802f256a396c00c829b080a009400d403380ce047c019801901be044477780ee806701a40198053026609dc064404b8002011a020c5710006440a016c0610059008e011808315f1008e574802315ae08a4556850b04562a52011c02314fa020c57c82d3008200243528b1b00962c5429d8793163a00e40358ae880970024020802314fa020c57c82d30d4a2c6c13b87550f161e3c02f870d163a1b7c57487750c661124037404181062c64004804b00822c72025caf91632012c27984531629012e0118a7d15f2088c5618275152a2ba495e809c80830ecc574402382320022006c571251e000e01185650006003428d85190a2a145c0c4804b2122431c825804125821d7c138805d20060f0c01b405d831241247f0404b80061324004806707da021a011c5650006003428c851520ca41d47de807720d20f042e990768007158c28b85150a36000c006802324ae42e4090844d04be0172011c51b000609fc00685150a2e002485b90b900ce075c0008023017d0036265800f0ac6001c006402d81264222011c5630046146c28b85950bf6097c069402380e604ca001c3df0a3214540018023077202142ef836a8047159402c804b004603b4114802c80470484011404b823e008e00185650a36146428a85170ac61544004804b0246016400483df01322c6412f8ad704ee17ec2ef8022809700241ef809a8007159402c83df0a32145428b804b013e0024001802b1635027e08f804b813e012600480670096012411480be813f159402c83df0a321454090809901362c6c24386d5013b08a4556409b8a321454015409980562be2044d0891faa00848584075811201d4040807f1f7102268308fb7004241aa03acfb300e2418a035c6df21e50186030807500f63f1a030cfcf0102420201bcfe1214e01dc848402f8882002401b802f01c202dc035402f888e00bc0444037805e11ac01b8447011100de0708167027e011a00cc2290012026404a801902a6027415980370e82206c40f91290d5a02142fa858b04be054401d83ed0772435404d4037812a018405d800921ae20a463a933b015616d409a80370169026604e80bf013e43541128098813f086c09c409d8002003204ac00d00ce00046f2803a80df01bc33f40939faa01dc84f4091851a492a047cfc500ea3f32046d087213a01dc7e9403f82da4dec01f853f0a7a15b2045c5391835022608f86f4810f00040a8402d805a2ab409080b48107048c004402186be0082040c35d004101fe1ad802080fb0d64010407b86ae008203cc355004101de1a9802080eb0d3c010407186c20082037c5530041016e1bd805a806b0bc401a404b80962c0a035c0010075016e226916880b30f8c010405580ce0022017c071090e0022016c00100110086016802115ee0084016812101cd00b6091800e80430154090910b0452008402a802d02422c4a016c059005e2aac0168054805f4c6c0178054804308ac02d8a9300aa1164010805b14f6016608c80548043016402d802122164af417290d502da01bc035878b10520864362829f04e501be13b822918d9016e090805580b60004114805480d74e4c94d82b118d9017e4149419087200e202ccb0f0242017a017c12121c500b60908021005a442c1158a93257a4ae42e58b12805b048453d402195ce0484094400f823e002600681590012003602781268013013c00681450012050c01080cf001e00e41d6800d009e051400481430042033c007803901ea033c03591eb0e82477c01640218012050c0a2800d046e4ca4161930d00b2030416e926f201e008486e802f039e09541138088805f1bb486a8169011204ec0bd8f44801f03d4043800f00d648b4a0c8639011220bc13c85550481003e04386e1010617ec87888210e1a022c0448eb500e9002602780f5001a021c0a482d70012033c15c800f0dc2020c34c92890bf643c40928e6310362084412843f01d2039486b87b10e1a1c4401c881f093637346ee80f3015a13b4391845100b6154c7628279070219ec10e8425084e02441c98366801f0034043804f01ea0024067806b093a1c54416882f0e861c348ef8125001e00bc037845100b501be31c870904a210aa017c49d0e2a20b43a193e6801f477c0374009828a08dc161800d00ee0024370800f2742108a007c04f01ea020c16b840d046e0b0c12287e5201e17d430a912903c61edc01c849b029d002602780f5028a01dc006814900d61bb42de8009220e3aac3a180af015a003c0178124801f0b7411b826904da153408280eb01ba1f94007921523c203e203bc2c305820af404180c10442))) (q (ReplayFast.packedGroup 4 0x3c00d802f001200e4016803701121f54137801f000e008403a8af10cee014484640218faa007c8478015008a008201bc02d006200bc01c8009001e0094025402d8012003c012801f001a000c0168035806e00f200ec435003a4ce2010c1b9202609bc0454015804200d40c0930b009e0054008804c80a7001c0444051810201fc7ee4013802642bc7ed807b2141013e1d493c2808b0a6c7214043801e013c021804500f63f72027d0b1213e01f47ea404b8a46004c26c804580f2010a01ac035002e011419784e109ba19bc2054049806600c4195401380263f34038909c808f0234047808100f641fa021d0a300e23f3a015c031003e1992001c541000500060158000807f495c000403d80b6000201dd3050001005e00b8000806f14bc000403586de0002019c44d000100c62208000805f0484000402588ae0002011c4c5000100862428000803f1164000401b897a000200cc01900363f4c03f8fda8037008404090ae8033422c7e28071210d004e03c807d1fa5003e265800080131324000400780b2008a002d1430003002408f801300120004023800526f600ea001c571000615a2002c0310012047c0028019007a059c285803a800b00c4002816d0012047c0254005800e00c4007805524a202543788161000a007c0d94005812a) (q (ReplayFast.packedGroup 3 0x14a005c01f00620094005800f0006001c0048033003a1f54020802f1f4a005c0248052800b007c01880250016003c0118003000e0024019801d001a152c1a580110faa00bc00d930b000a3e9400b8481202a0f24013802a800b386c89f85a90b56001400b81e5005100362a5800d002600ec14982cd1f76005c06a40138a3a17a490a81b50cd500362a59123007e3eec3b04007804a002400f80030082010a001c009004a007c00580330062001c009800d000600d402340138012006c00c8013065600547b48f5500e2381a003c031005e00e400d800f004a002c019802d006e001c010832a800f00c401980250016) (ReplayFast.packedGroup 1 0x25003e00cc018800f005e00240018041000e152c1a58011000a002c70d832f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38023 : (runProg 6 (evenMask 217) (s38023,get4 s38023 0) p38023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h27 h46 h56 h64 h76 h80 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3843,Z7165,(R u1 Z3 1)⟩,⟨Z1167,Z4541,Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R Z5340 u27 27),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2963,(R Z6018 u68 68),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z233 65),(R Z4039 u8 8),(R Z7740 u64 64),(R u65 Z233 65)⟩,⟨(R (R Z1437 u12 12) u27 27),(R Z4778 u8 8),(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u109 Z2328 109),(R Z5453 u27 27),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z6244 u75 75),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u14 Z688 14),Z4306,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4856 u8 8),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5587 u27 27),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R Z6528 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z984,Z4415,Z984,Z984⟩,⟨(R u45 Z1879 45),(R Z5235 u27 27),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2708 113),Z5720,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3589,Z6690,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R Z7390 u75 75),(R u65 Z27 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4580,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2189,Z5363,Z2189,Z2189⟩,⟨Z2988,Z6066,Z2988,Z2988⟩⟩,⟨⟨(R Z294 u78 78),(R Z4206 u27 27),Z7785,(R Z294 u78 78)⟩,⟨(R u93 Z1494 93),(R Z4798 u8 8),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),Z5491,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6362,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4326,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1751,(R Z4884 u8 8),Z1751,Z1751⟩,⟨(R u113 Z2555 113),Z5615,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,Z6564,Z3359,Z3359⟩⟩,⟨⟨(R u24 Z1002 24),Z4449,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1943,Z5259,Z1943,Z1943⟩,⟨Z2777,Z5752,Z2777,Z2777⟩,⟨Z3641,(R Z6800 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3988 u8 8),Z7543,(R u1 Z45 1)⟩,⟨(R u93 Z1299 93),Z4663,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5385,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3021 u27 27),Z6130,(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨(R u103 Z335 103),Z4244,(R Z7842 u64 64),(R u103 Z335 103)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z4816 u8 8),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u108 Z2472 108),(R Z5526 u27 27),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3211,(R Z6406 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z906,Z4358,Z906,Z906⟩,⟨(R u103 Z1796 103),(R Z5196 u27 27),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),(R Z5661 u27 27),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3451,(R Z6599 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4480 u27 27),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2009 103),Z5292,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2828,Z5855,Z2828,Z2828⟩,⟨Z3710,(R Z6840 u68 68),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4008 u8 8),(R Z7689 u92 92),(R u65 Z126 65)⟩,⟨(R Z1358 u74 74),Z4708,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2303 45),Z5425,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3044,(R Z6196 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R u1 Z421 1),Z4269,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1582 93),(R Z4836 u8 8),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z5549,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3294,(R Z6446 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z936,Z4381,Z936,Z936⟩,⟨Z1837,Z5216,Z1837,Z1837⟩,⟨Z2664,(R Z5696 u27 27),Z2664,Z2664⟩,⟨Z3496,Z6658,Z3496,Z3496⟩⟩,⟨⟨Z1138,Z4513,Z1138,Z1138⟩,⟨Z2041,Z5316,Z2041,Z2041⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z5986 u68 68) u92 92),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,⟨Z3763,(R (R Z6877 u64 64) u68 68),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3852,(R (R Z7256 u64 64) u74 74),(R u1 Z11 1)⟩,⟨Z1192,Z4546,Z1192,Z1192⟩,⟨(R u109 Z2128 109),Z5345,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2971,(R Z6024 u68 68),Z2971,Z2971⟩⟩,⟨⟨(R u14 Z256 14),(R Z4043 u8 8),(R Z7747 u64 64),(R u14 Z256 14)⟩,⟨(R u29 Z1476 29),(R Z4783 u8 8),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2360 109),Z5458,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3083,(R Z6258 u75 75),Z3083,Z3083⟩⟩,⟨⟨Z724,Z4313,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4861 u8 8),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z5595 u27 27),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,Z6536,Z3328,Z3328⟩⟩,⟨⟨Z989,(R Z4423 u27 27),Z989,Z989⟩,⟨(R u109 Z1905 109),Z5245,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z5733,Z2731,Z2731⟩,⟨Z3613,(R Z6700 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,Z7495,(R u65 Z32 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4588,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2210 u44 44),Z5368,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2993,Z6080,Z2993,Z2993⟩⟩,⟨⟨(R Z299 u78 78),Z4212,(R Z7795 u64 64),(R Z299 u78 78)⟩,⟨(R u93 Z1498 93),(R Z4802 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),Z5501,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6371,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4333,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1759,(R Z4889 u8 8),Z1759,Z1759⟩,⟨Z2575,Z5638,Z2575,Z2575⟩,⟨Z3382,Z6570,Z3382,Z3382⟩⟩,⟨⟨(R u24 Z1006 24),Z4460,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1956,Z5265,Z1956,Z1956⟩,⟨(R Z2781 u120 120),Z5772,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3647,(R Z6809 u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z3992 u8 8),Z7559,(R (R Z87 u68 68) u74 74)⟩,⟨Z1311,Z4671,Z1311,Z1311⟩,⟨(R u108 Z2279 108),Z5401,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3026,Z6146,Z3026,Z3026⟩⟩,⟨⟨(R u103 Z344 103),Z4253,(R Z7848 u64 64),(R u103 Z344 103)⟩,⟨(R u93 Z1531 93),(R Z4821 u8 8),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z5531 u27 27),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3237,Z6414,Z3237,Z3237⟩⟩,⟨⟨Z921,Z4363,Z921,Z921⟩,⟨(R u103 Z1809 103),Z5202,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),(R Z5667 u27 27),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3456,Z6610,Z3456,Z3456⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4492 u27 27),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2015 103),Z5298,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2832 103),(R Z5875 u68 68),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3733,(R Z6848 u68 68),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4015 u8 8),(R (R Z7704 u64 64) u92 92),(R (R Z162 u8 8) u12 12)⟩,⟨(R (R Z1407 u75 75) u92 92),Z4728,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2315 109),Z5430,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3048,(R Z6210 u74 74),Z3048,Z3048⟩⟩,⟨⟨(R u14 Z476 14),Z4274,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1592 93),(R (R Z4840 u8 8) u27 27),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),Z5556,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3303,(R Z6496 u92 92),Z3303,Z3303⟩⟩,⟨⟨(R Z960 u27 27),Z4387,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1844 u44 44),Z5221,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2675 u120 120),(R Z5701 u27 27),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3505,Z6666,Z3505,Z3505⟩⟩,⟨⟨(R Z1142 u88 88),Z4518,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2057 103),Z5324,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2921 113),(R Z5994 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3773,Z6996,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R (R Z7291 u64 64) u74 74),(R u65 Z19 65)⟩,⟨(R Z1196 u88 88),Z4550,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,(R Z5352 u27 27),Z2156,Z2156⟩,⟨Z2978,Z6030,Z2978,Z2978⟩⟩,⟨⟨(R Z270 u8 8),(R Z4048 u8 8),(R Z7762 u64 64),(R Z270 u8 8)⟩,⟨(R u93 Z1486 93),(R (R Z4787 u8 8) u27 27),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z5463,Z2382,Z2382⟩,⟨(R u108 Z3090 108),(R Z6274 u75 75),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u80 Z758 80),Z4317,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1729,(R Z4866 u8 8),Z1729,Z1729⟩,⟨(R u49 Z2532 49),Z5599,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3337,Z6548,Z3337,Z3337⟩⟩,⟨⟨(R u24 Z994 24),Z4427,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1924,(R Z5249 u27 27),Z1924,Z1924⟩,⟨(R u56 Z2746 56),Z5738,(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3618,(R Z6712 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R Z7516 u92 92),(R u1 Z37 1)⟩,⟨(R u29 Z1260 29),Z4602,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u108 Z2220 108),Z5373,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2998,Z6088,Z2998,Z2998⟩⟩,⟨⟨(R Z321 u8 8),Z4220,(R Z7807 u64 64),(R Z321 u8 8)⟩,⟨(R u29 Z1502 29),(R Z4807 u8 8),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z5510,Z2435,Z2435⟩,⟨Z3195,Z6382,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4341,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1763,(R Z4896 u8 8),Z1763,Z1763⟩,⟨(R u49 Z2586 49),Z5651,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3413,Z6582,Z3413,Z3413⟩⟩,⟨⟨Z1019,Z4467,Z1019,Z1019⟩,⟨Z1967,Z5270,Z1967,Z1967⟩,⟨Z2785,Z5800,Z2785,Z2785⟩,⟨Z3654,(R (R Z6817 u64 64) u68 68),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3999 u8 8),(R Z7583 u92 92),(R u1 Z91 1)⟩,⟨Z1323,Z4684,Z1323,Z1323⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5411,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3032,Z6156,Z3032,Z3032⟩⟩,⟨⟨(R u80 Z381 80),Z4258,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1555 29),(R (R Z4826 u8 8) u27 27),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),Z5536,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3255,Z6426,Z3255,Z3255⟩⟩,⟨⟨Z925,Z4369,Z925,Z925⟩,⟨Z1821,Z5207,Z1821,Z1821⟩,⟨Z2628,(R Z5675 u27 27),Z2628,Z2628⟩,⟨Z3464,Z6618,Z3464,Z3464⟩⟩,⟨⟨Z1095,(R Z4496 u27 27),Z1095,Z1095⟩,⟨(R u103 Z2022 103),Z5305,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2843 56),(R (R Z5962 u68 68) u74 74),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3739,(R Z6857 u68 68),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4024 u8 8),(R Z7724 u92 92),(R (R Z166 u8 8) u12 12)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z4769 u8 8),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2319 109),Z5436,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,(R Z6218 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z525,Z4279,Z525,Z525⟩,⟨Z1606,(R (R Z4846 u8 8) u27 27),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z5570,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3314 u120 120),(R Z6504 u92 92),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z969,Z4400,Z969,Z969⟩,⟨(R u108 Z1849 108),Z5225,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2679 u120 120),Z5710,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3521,Z6674,Z3521,Z3521⟩⟩,⟨⟨Z1146,Z4528,Z1146,Z1146⟩,⟨(R u103 Z2065 103),(R Z5328 u27 27),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u113 Z2939 113),(R Z6000 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3794,(R Z7026 u64 64),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R Z7364 u75 75),(R u65 Z23 65)⟩,⟨Z1200,Z4556,Z1200,Z1200⟩,⟨(R u108 Z2165 108),(R Z5358 u27 27),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2984,Z6048,Z2984,Z2984⟩⟩,⟨⟨Z285,Z4199,Z7772,Z285⟩,⟨(R u93 Z1490 93),(R Z4793 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z5474,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6350,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4321 u27 27),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1735,(R Z4873 u8 8),Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z5605,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3352,Z6556,Z3352,Z3352⟩⟩,⟨⟨Z998,Z4436,Z998,Z998⟩,⟨Z1934,(R Z5255 u27 27),Z1934,Z1934⟩,⟨Z2754,Z5745,Z2754,Z2754⟩,⟨Z3633,(R (R Z6770 u68 68) u75 75),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3983 u8 8),Z7531,(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),Z4620,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2269 108),Z5380,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3005,(R Z6100 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R u103 Z330 103),Z4232,(R Z7816 u64 64),(R u103 Z330 103)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z4812 u8 8),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5521 u27 27),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3206,Z6392,Z3206,Z3206⟩⟩,⟨⟨Z883,Z4350,Z883,Z883⟩,⟨(R Z1787 u39 39),(R Z4903 u8 8),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),(R Z5656 u27 27),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3424,Z6590,Z3424,Z3424⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4472 u27 27),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1973,Z5276,Z1973,Z1973⟩,⟨(R u56 Z2791 56),Z5844,(R u56 Z2791 56),(R u56 Z2791 56)⟩,⟨Z3672,(R (R Z6833 u68 68) u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4004 u8 8) u27 27),(R Z7622 u64 64),(R u1 Z101 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z4692,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5419 u27 27),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3038,(R Z6180 u74 74),Z3038,Z3038⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4263,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u29 Z1568 29),(R Z4831 u8 8),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2502 49),Z5541,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3261,Z6434,Z3261,Z3261⟩⟩,⟨⟨Z931,(R Z4376 u27 27),Z931,Z931⟩,⟨Z1828,Z5211,Z1828,Z1828⟩,⟨Z2648,(R Z5688 u27 27),Z2648,Z2648⟩,⟨Z3489,(R Z6627 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u24 Z1111 24),(R Z4507 u27 27),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2027 103),Z5312,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z5974 u68 68),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,⟨Z3759,(R Z6871 u68 68),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4029 u8 8),(R (R Z7731 u64 64) u92 92),(R u1 Z201 1)⟩,⟨Z1428,(R Z4773 u8 8),Z1428,Z1428⟩,⟨(R u109 Z2323 109),(R Z5445 u27 27),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,(R Z6228 u74 74),Z3067,Z3067⟩⟩,⟨⟨(R (R Z536 u12 12) u27 27),Z4294,(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z4850 u8 8),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2520 113),Z5579,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3318,(R Z6516 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z979,Z4409,Z979,Z979⟩,⟨Z1856,Z5230,Z1856,Z1856⟩,⟨(R u49 Z2687 49),Z5715,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3581,Z6682,Z3581,Z3581⟩⟩,⟨⟨(R u24 Z1152 24),Z4533,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2083,Z5334,Z2083,Z2083⟩,⟨Z2958,(R Z6010 u68 68),Z2958,Z2958⟩,⟨Z3823,Z7087,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R Z7166 u64 64),(R u1 Z4 1)⟩,⟨Z1174,Z4543,Z1174,Z1174⟩,⟨(R u109 Z2116 109),Z5341,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,(R Z6019 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z244,(R Z4040 u8 8),Z7742,Z244⟩,⟨(R (R Z1438 u12 12) u27 27),(R Z4779 u8 8),(R (R Z1438 u12 12) u27 27),(R (R Z1438 u12 12) u27 27)⟩,⟨(R u109 Z2356 109),Z5454,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3079,(R (R Z6252 u75 75) u92 92),Z3079,Z3079⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4309,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4857 u8 8),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z5588 u27 27),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3325,(R (R Z6531 u64 64) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z985,Z4416,Z985,Z985⟩,⟨(R u45 Z1880 45),Z5236,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2713 113),Z5722,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3591,Z6694,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R (R Z7396 u64 64) u75 75),(R u65 Z28 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4583,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2204,Z5364,Z2204,Z2204⟩,⟨Z2989,Z6068,Z2989,Z2989⟩⟩,⟨⟨(R Z295 u78 78),(R Z4207 u27 27),(R Z7786 u64 64),(R Z295 u78 78)⟩,⟨(R u93 Z1495 93),(R Z4799 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),Z5492,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6366,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4328,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1753,(R Z4886 u8 8),Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z5616,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3372,(R Z6566 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z1003,Z4451,Z1003,Z1003⟩,⟨(R Z1945 u46 46),Z5261,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2778,Z5758,Z2778,Z2778⟩,⟨Z3642,(R Z6801 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3989 u8 8),Z7544,(R u65 Z67 65)⟩,⟨Z1304,Z4664,Z1304,Z1304⟩,⟨(R u108 Z2276 108),Z5387,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z3022 u27 27),Z6134,(R Z3022 u27 27),(R Z3022 u27 27)⟩⟩,⟨⟨(R u103 Z336 103),Z4248,Z7844,(R u103 Z336 103)⟩,⟨(R u93 Z1527 93),(R Z4817 u8 8),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 Z2473 108),(R Z5527 u27 27),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R Z3232 u64 64),(R Z6408 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z907,Z4359,Z907,Z907⟩,⟨(R u103 Z1797 103),Z5197,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2605 113),(R Z5662 u27 27),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3452,(R Z6600 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z1065,(R Z4487 u27 27),Z1065,Z1065⟩,⟨(R u103 Z2010 103),Z5293,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2829 103),Z5866,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3715,(R Z6842 u68 68),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4011 u8 8),(R Z7691 u92 92),(R u65 Z127 65)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4723,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5426,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3045,(R Z6198 u74 74),Z3045,Z3045⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4270,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1583 93),(R Z4837 u8 8),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2509 113),Z5550,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3296,(R Z6448 u64 64),Z3296,Z3296⟩⟩,⟨⟨Z942,Z4382,Z942,Z942⟩,⟨(R Z1839 u44 44),Z5217,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2669,(R Z5697 u27 27),Z2669,Z2669⟩,⟨Z3498,Z6660,Z3498,Z3498⟩⟩,⟨⟨Z1139,Z4515,Z1139,Z1139⟩,⟨(R u56 Z2042 56),Z5317,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z5988 u68 68) u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,⟨Z3764,(R (R Z6882 u64 64) u68 68),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R (R Z7271 u64 64) u74 74),(R u1 Z15 1)⟩,⟨Z1193,Z4547,Z1193,Z1193⟩,⟨Z2133,Z5347,Z2133,Z2133⟩,⟨Z2973,(R (R Z6026 u64 64) u68 68),Z2973,Z2973⟩⟩,⟨⟨(R u14 Z264 14),(R Z4044 u8 8),Z7757,(R u14 Z264 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4784 u8 8),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2361 109),Z5459,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u108 Z3084 108),(R Z6262 u75 75),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z741,Z4314,Z741,Z741⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4862 u8 8),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R Z5596 u27 27),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3331,Z6538,Z3331,Z3331⟩⟩,⟨⟨(R u24 Z990 24),(R Z4424 u27 27),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 Z1906 109),Z5246,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z5735,Z2734,Z2734⟩,⟨Z3614,Z6704,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z7496,(R u65 Z34 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4596,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z2211 u44 44),Z5370,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2994,Z6082,Z2994,Z2994⟩⟩,⟨⟨Z300,Z4215,Z7803,Z300⟩,⟨(R u93 Z1499 93),(R Z4803 u8 8),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5502,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6372,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4334,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1760,(R Z4892 u8 8),Z1760,Z1760⟩,⟨(R u49 Z2577 49),Z5644,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3384,Z6572,Z3384,Z3384⟩⟩,⟨⟨(R u24 Z1007 24),Z4463,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1962,Z5266,Z1962,Z1962⟩,⟨(R Z2782 u120 120),Z5777,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3649,(R Z6810 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,(R Z3993 u8 8),(R Z7560 u64 64),Z88⟩,⟨Z1317,Z4672,Z1317,Z1317⟩,⟨(R u108 Z2280 108),Z5402,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3029,Z6148,Z3029,Z3029⟩⟩,⟨⟨(R u103 Z345 103),Z4254,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1533 93),(R Z4823 u8 8),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5532,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3242,Z6416,Z3242,Z3242⟩⟩,⟨⟨Z922,Z4364,Z922,Z922⟩,⟨Z1815,Z5203,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R Z5669 u27 27),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3458,Z6612,Z3458,Z3458⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4493 u27 27),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2016 103),Z5301,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2833 103),(R Z5954 u68 68),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3735,(R Z6850 u68 68),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4016 u8 8),(R Z7706 u92 92),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1408 u92 92),Z4729,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),Z5432,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3049,(R Z6212 u74 74),Z3049,Z3049⟩⟩,⟨⟨(R u14 Z477 14),Z4276,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1593 93),(R (R Z4842 u8 8) u27 27),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z5557,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3306,(R Z6498 u92 92),Z3306,Z3306⟩⟩,⟨⟨(R Z962 u27 27),Z4388,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1845,Z5222,Z1845,Z1845⟩,⟨(R Z2676 u120 120),(R Z5706 u27 27),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3506,Z6668,Z3506,Z3506⟩⟩,⟨⟨(R Z1143 u88 88),Z4520,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2058 103),Z5325,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2927 113),(R Z5995 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3774,(R Z7000 u64 64),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R Z7312 u75 75),(R u65 Z20 65)⟩,⟨(R Z1197 u88 88),Z4551,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5353 u27 27),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2979,(R Z6034 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z276,Z4192,(R Z7765 u64 64),Z276⟩,⟨(R u93 Z1487 93),(R Z4789 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z5464,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u108 Z3092 108),(R Z6278 u75 75),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R Z776 u75 75),Z4318,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1730,(R Z4867 u8 8),Z1730,Z1730⟩,⟨Z2548,Z5601,Z2548,Z2548⟩,⟨Z3339,Z6550,Z3339,Z3339⟩⟩,⟨⟨(R u24 Z995 24),Z4428,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1928,(R Z5251 u27 27),Z1928,Z1928⟩,⟨(R u56 Z2748 56),Z5741,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3619,(R Z6742 u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R Z7517 u92 92),(R u1 Z38 1)⟩,⟨(R u29 Z1261 29),Z4604,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u108 Z2223 108),Z5375,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2999,Z6090,Z2999,Z2999⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4227,Z7808,(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z4808 u8 8),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5514,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3198,Z6384,Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4344,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,(R Z4897 u8 8),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z5652,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3417,Z6584,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4468,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1969,Z5271,Z1969,Z1969⟩,⟨(R Z2786 u120 120),Z5801,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3656,(R (R Z6829 u68 68) u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4000 u8 8),(R (R Z7587 u64 64) u92 92),(R u1 Z92 1)⟩,⟨Z1327,Z4687,Z1327,Z1327⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5415,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3034,Z6158,Z3034,Z3034⟩⟩,⟨⟨Z383,Z4260,Z383,Z383⟩,⟨(R u29 Z1556 29),(R Z4827 u8 8),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),Z5537,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3258,Z6428,Z3258,Z3258⟩⟩,⟨⟨Z926,Z4371,Z926,Z926⟩,⟨Z1822,Z5208,Z1822,Z1822⟩,⟨(R u56 Z2645 56),(R Z5677 u27 27),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3465,Z6620,Z3465,Z3465⟩⟩,⟨⟨(R u24 Z1098 24),(R Z4501 u27 27),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u103 Z2024 103),Z5306,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z5964 u68 68) u74 74),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,⟨Z3741,(R Z6861 u68 68),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z4025 u8 8),(R Z7725 u92 92),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1412 u75 75),(R Z4770 u8 8),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2320 109),Z5438,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,(R Z6220 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z530,Z4280,Z530,Z530⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4847 u8 8) u27 27),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z5572,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3315 u120 120),(R Z6510 u92 92),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z970,Z4401,Z970,Z970⟩,⟨Z1850,Z5226,Z1850,Z1850⟩,⟨(R Z2680 u120 120),Z5711,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3540,Z6676,Z3540,Z3540⟩⟩,⟨⟨(R Z1147 u88 88),Z4529,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2069,Z5329,Z2069,Z2069⟩,⟨Z2942,(R Z6006 u68 68),Z2942,Z2942⟩,⟨Z3799,Z7029,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R Z7374 u75 75),(R u65 Z24 65)⟩,⟨(R u24 Z1203 24),Z4564,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u108 Z2174 108),(R Z5360 u27 27),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2985,Z6050,Z2985,Z2985⟩⟩,⟨⟨Z286,Z4200,Z7773,Z286⟩,⟨(R u93 Z1491 93),(R Z4794 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z5476,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6352,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z811 80),(R Z4322 u27 27),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1736,(R Z4874 u8 8),Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z5606,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3353,Z6558,Z3353,Z3353⟩⟩,⟨⟨Z999,Z4443,Z999,Z999⟩,⟨Z1936,(R Z5256 u27 27),Z1936,Z1936⟩,⟨Z2768,Z5746,Z2768,Z2768⟩,⟨Z3635,(R (R Z6773 u68 68) u75 75),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3984 u8 8),Z7540,(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),Z4651,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2270 108),Z5381,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3007,Z6114,Z3007,Z3007⟩⟩,⟨⟨Z332,Z4235,(R Z7817 u64 64),Z332⟩,⟨(R u29 Z1507 29),(R Z4813 u8 8),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z5522 u27 27),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3207,(R Z6398 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z894,Z4351,Z894,Z894⟩,⟨(R Z1788 u39 39),Z5193,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),(R Z5657 u27 27),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3427,Z6594,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z4473 u27 27),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1974,Z5280,Z1974,Z1974⟩,⟨(R u56 Z2792 56),Z5845,(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3675,(R (R Z6834 u68 68) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4005 u8 8),Z7625,(R u1 Z102 1)⟩,⟨(R Z1355 u92 92),Z4700,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5420,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3041,(R Z6182 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z406,(R Z4265 u27 27),Z406,Z406⟩,⟨(R u29 Z1569 29),(R Z4832 u8 8),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2505 49),Z5542,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,Z6436,Z3263,Z3263⟩⟩,⟨⟨Z932,Z4377,Z932,Z932⟩,⟨Z1830,Z5212,Z1830,Z1830⟩,⟨Z2652,(R Z5691 u27 27),Z2652,Z2652⟩,⟨Z3491,(R Z6628 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z1114,(R Z4508 u27 27),Z1114,Z1114⟩,⟨(R u103 Z2028 103),Z5313,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u56 Z2852 56),(R Z5976 u68 68),(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z3760,(R Z6872 u68 68),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4031 u8 8),Z7733,(R u1 Z207 1)⟩,⟨Z1431,(R Z4774 u8 8),Z1431,Z1431⟩,⟨(R u109 Z2324 109),(R Z5447 u27 27),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z6230 u64 64) u74 74),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4295,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1659,(R Z4852 u8 8),Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z5580,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3319,(R Z6518 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z980,Z4411,Z980,Z980⟩,⟨(R u108 Z1858 108),Z5232,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2693 49),Z5716,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3582,Z6684,Z3582,Z3582⟩⟩,⟨⟨(R u24 Z1154 24),Z4534,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2084 45),Z5335,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2959,(R Z6012 u68 68),Z2959,Z2959⟩,⟨Z3827,(R Z7106 u64 64),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3848,(R Z7169 u64 64),(R u1 Z7 1)⟩,⟨Z1186,Z4544,Z1186,Z1186⟩,⟨(R u109 Z2121 109),Z5342,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2968,(R Z6020 u68 68),Z2968,Z2968⟩⟩,⟨⟨Z247,(R Z4041 u8 8),Z7745,Z247⟩,⟨(R u29 Z1468 29),(R Z4781 u8 8),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),Z5455,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3080,(R Z6254 u75 75),Z3080,Z3080⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4310,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4858 u8 8),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z5589 u27 27),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3326,(R (R Z6532 u64 64) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z986,Z4417,Z986,Z986⟩,⟨(R Z1894 u39 39),Z5242,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2714 113),Z5723,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3595,Z6696,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R Z7490 u92 92),(R u65 Z29 65)⟩,⟨(R u24 Z1212 24),Z4584,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2205,Z5366,Z2205,Z2205⟩,⟨Z2990,Z6070,Z2990,Z2990⟩⟩,⟨⟨(R Z297 u78 78),(R Z4208 u27 27),Z7789,(R Z297 u78 78)⟩,⟨(R u93 Z1496 93),(R Z4800 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5493,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6368,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z823 80),Z4331,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1756,(R Z4887 u8 8),Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z5620,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,(R Z6567 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z1004,Z4452,Z1004,Z1004⟩,⟨(R Z1948 u46 46),Z5262,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2779,Z5759,Z2779,Z2779⟩,⟨Z3644,(R (R Z6805 u64 64) u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3990 u8 8),(R Z7545 u64 64),(R u65 Z68 65)⟩,⟨Z1307,Z4667,Z1307,Z1307⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5388,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R Z3023 u27 27),Z6136,(R Z3023 u27 27),(R Z3023 u27 27)⟩⟩,⟨⟨(R u103 Z341 103),Z4251,Z7846,(R u103 Z341 103)⟩,⟨(R u93 Z1528 93),(R Z4819 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z5529 u27 27),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R Z3234 u64 64),Z6410,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z908,Z4361,Z908,Z908⟩,⟨(R u103 Z1798 103),Z5199,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),(R Z5665 u27 27),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3454,Z6606,Z3454,Z3454⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4488 u27 27),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2011 103),Z5296,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2830 103),Z5867,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3716,(R Z6846 u68 68),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u8 8),(R (R Z7696 u64 64) u92 92),(R u65 Z130 65)⟩,⟨Z1401,Z4724,Z1401,Z1401⟩,⟨(R u109 Z2313 109),Z5428,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3046,(R Z6202 u74 74),Z3046,Z3046⟩⟩,⟨⟨(R u14 Z465 14),Z4271,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1590 93),(R (R Z4838 u8 8) u27 27),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z5553,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3297,(R Z6494 u92 92),Z3297,Z3297⟩⟩,⟨⟨(R Z957 u27 27),Z4383,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1842 u44 44),Z5219,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2670,(R Z5699 u27 27),Z2670,Z2670⟩,⟨Z3500,Z6662,Z3500,Z3500⟩⟩,⟨⟨Z1140,Z4516,Z1140,Z1140⟩,⟨(R u56 Z2044 56),Z5318,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2893,(R Z5990 u68 68),Z2893,Z2893⟩,⟨Z3765,Z6946,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3856,(R (R Z7282 u64 64) u74 74),(R u1 Z16 1)⟩,⟨Z1194,Z4548,Z1194,Z1194⟩,⟨Z2136,Z5350,Z2136,Z2136⟩,⟨Z2975,(R (R Z6027 u64 64) u68 68),Z2975,Z2975⟩⟩,⟨⟨(R u14 Z265 14),(R Z4045 u8 8),(R Z7758 u64 64),(R u14 Z265 14)⟩,⟨(R u93 Z1484 93),(R Z4785 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z5461,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u108 Z3086 108),(R Z6270 u75 75),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4315,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1712,(R Z4863 u8 8),Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z5597 u27 27),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3333,Z6540,Z3333,Z3333⟩⟩,⟨⟨Z991,Z4425,Z991,Z991⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5247 u27 27),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2736 56),Z5736,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3615,(R Z6706 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3882,(R Z7500 u64 64),Z35⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4599,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u108 Z2217 108),Z5371,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2995,Z6084,Z2995,Z2995⟩⟩,⟨⟨Z314,Z4216,Z7804,Z314⟩,⟨Z1500,(R Z4804 u8 8),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5506,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6378,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4335,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1761,(R Z4893 u8 8),Z1761,Z1761⟩,⟨(R u49 Z2578 49),Z5645,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3385,Z6578,Z3385,Z3385⟩⟩,⟨⟨(R u24 Z1008 24),Z4464,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1963,Z5267,Z1963,Z1963⟩,⟨(R Z2783 u120 120),Z5780,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3651,(R Z6812 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3994 u8 8),(R Z7580 u92 92),(R u1 Z89 1)⟩,⟨Z1321,Z4676,Z1321,Z1321⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5409,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3030,Z6150,Z3030,Z3030⟩⟩,⟨⟨(R u103 Z346 103),Z4256,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1535 93),(R Z4824 u8 8),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2481 80),Z5533,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3245,Z6418,Z3245,Z3245⟩⟩,⟨⟨Z923,Z4365,Z923,Z923⟩,⟨Z1818,Z5205,Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R Z5671 u27 27),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3460,Z6614,Z3460,Z3460⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4494 u27 27),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2019 103),Z5302,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2835 u120 120),(R Z5958 u68 68),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3737,(R Z6854 u68 68),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4021 u8 8),(R (R Z7711 u64 64) u92 92),(R Z164 u8 8)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4732,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2317 109),Z5433,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3050,(R Z6214 u74 74),Z3050,Z3050⟩⟩,⟨⟨(R u14 Z478 14),Z4277,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1594 93),(R (R Z4843 u8 8) u27 27),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z5567,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3311 u120 120),(R Z6499 u92 92),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z967,Z4396,Z967,Z967⟩,⟨(R u108 Z1846 108),(R Z5223 u27 27),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2677 u120 120),(R Z5707 u27 27),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3517,(R Z6670 u64 64),Z3517,Z3517⟩⟩,⟨⟨(R Z1144 u88 88),Z4525,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2060 103),Z5326,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u113 Z2933 113),(R Z5996 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3780,(R Z7015 u64 64),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R Z7323 u75 75),(R u65 Z21 65)⟩,⟨(R Z1198 u88 88),Z4552,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5354 u27 27),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2982,(R Z6036 u74 74),Z2982,Z2982⟩⟩,⟨⟨Z277,Z4196,(R Z7767 u64 64),Z277⟩,⟨(R u93 Z1488 93),(R Z4790 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z5466,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u108 Z3095 108),(R Z6280 u75 75),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4319,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1731,(R Z4869 u8 8),Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z5602,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3341,Z6552,Z3341,Z3341⟩⟩,⟨⟨(R u24 Z996 24),Z4431,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1930,(R Z5252 u27 27),Z1930,Z1930⟩,⟨(R u56 Z2749 56),Z5742,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3620,(R (R Z6758 u68 68) u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3922,(R (R Z7521 u64 64) u92 92),(R u1 Z39 1)⟩,⟨(R Z1278 u27 27),Z4612,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2229,Z5377,Z2229,Z2229⟩,⟨Z3000,Z6092,Z3000,Z3000⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4228,Z7810,(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1504 29),(R Z4810 u8 8),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5515,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3201,Z6386,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4347,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1773,(R Z4901 u8 8),Z1773,Z1773⟩,⟨(R u49 Z2588 49),(R Z5653 u27 27),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3418,Z6586,Z3418,Z3418⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4469 u27 27),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1971,Z5274,Z1971,Z1971⟩,⟨Z2787,Z5809,Z2787,Z2787⟩,⟨Z3661,(R (R Z6830 u68 68) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4001 u8 8) u27 27),Z7591,(R u1 Z99 1)⟩,⟨Z1342,Z4688,Z1342,Z1342⟩,⟨(R u108 Z2285 108),Z5416,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3035,(R Z6168 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u80 Z388 80),Z4261,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1557 29),(R Z4828 u8 8),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),Z5539,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3259,Z6430,Z3259,Z3259⟩⟩,⟨⟨Z927,(R Z4374 u27 27),Z927,Z927⟩,⟨Z1824,Z5209,Z1824,Z1824⟩,⟨(R u56 Z2646 56),(R Z5679 u27 27),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3467,Z6622,Z3467,Z3467⟩⟩,⟨⟨(R u24 Z1107 24),(R Z4503 u27 27),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2025 103),Z5310,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 Z2846 56),(R (R Z5966 u68 68) u75 75),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3756,(R (R Z6862 u64 64) u68 68),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4027 u8 8),(R (R Z7726 u64 64) u92 92),(R u1 Z195 1)⟩,⟨Z1424,(R Z4771 u8 8),Z1424,Z1424⟩,⟨(R u109 Z2321 109),Z5441,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3056,(R Z6222 u74 74),Z3056,Z3056⟩⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4292,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,⟨(R u80 Z1642 80),(R (R Z4848 u8 8) u27 27),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2518 113),Z5574,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3316 u120 120),(R Z6512 u92 92),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z971,Z4403,Z971,Z971⟩,⟨(R u108 Z1852 108),Z5228,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2681,Z5712,Z2681,Z2681⟩,⟨Z3547,Z6678,Z3547,Z3547⟩⟩,⟨⟨Z1148,Z4531,Z1148,Z1148⟩,⟨Z2071,Z5330,Z2071,Z2071⟩,⟨Z2946,(R Z6007 u68 68),Z2946,Z2946⟩,⟨Z3800,(R Z7030 u64 64),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R (R Z7376 u64 64) u75 75),(R u65 Z25 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4568,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u108 Z2176 108),(R Z5361 u27 27),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2986,(R Z6058 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z289,Z4203,Z7774,Z289⟩,⟨(R u93 Z1492 93),(R Z4796 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),Z5478,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6358 u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 Z812 80),(R Z4324 u27 27),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1737,(R Z4875 u8 8),Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z5607,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3355,Z6560,Z3355,Z3355⟩⟩,⟨⟨(R u24 Z1000 24),Z4444,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1937,(R Z5257 u27 27),Z1937,Z1937⟩,⟨Z2769,Z5750,Z2769,Z2769⟩,⟨Z3637,(R (R Z6795 u68 68) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3986 u8 8),Z7541,(R u1 Z43 1)⟩,⟨(R u93 Z1292 93),Z4652,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2271 108),Z5383,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3011,Z6118,Z3011,Z3011⟩⟩,⟨⟨(R u103 Z333 103),Z4236,Z7835,(R u103 Z333 103)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z4814 u8 8) u27 27),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5523 u27 27),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3208,(R Z6399 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z903,Z4352,Z903,Z903⟩,⟨Z1789,Z5194,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z5658 u27 27),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3428,Z6596,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z4475 u27 27),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1975,Z5282,Z1975,Z1975⟩,⟨(R u56 Z2796 56),Z5846,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3677,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4006 u8 8),(R Z7629 u64 64),(R u1 Z103 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4701,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2289 108),Z5422,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3042,(R (R Z6192 u74 74) u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u1 Z408 1),(R Z4266 u27 27),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1580 93),(R Z4833 u8 8),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z5544,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3291,Z6438,Z3291,Z3291⟩⟩,⟨⟨Z933,Z4378,Z933,Z933⟩,⟨Z1831,Z5213,Z1831,Z1831⟩,⟨Z2662,(R Z5692 u27 27),Z2662,Z2662⟩,⟨Z3493,Z6654,Z3493,Z3493⟩⟩,⟨⟨Z1128,(R Z4511 u27 27),Z1128,Z1128⟩,⟨(R u103 Z2029 103),Z5314,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z5978 u68 68),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,⟨Z3761,(R (R Z6873 u64 64) u68 68),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4032 u8 8),Z7735,(R u65 Z221 65)⟩,⟨(R (R Z1434 u12 12) u27 27),(R Z4775 u8 8),(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R u109 Z2325 109),(R Z5449 u27 27),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3074 u64 64),(R (R Z6232 u64 64) u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4296,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4853 u8 8),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z5584,Z2522,Z2522⟩,⟨Z3320,(R Z6520 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z982,Z4412,Z982,Z982⟩,⟨(R u108 Z1861 108),Z5233,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2694 49),Z5718,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3585,(R Z6686 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u24 Z1155 24),Z4535,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2090 45),Z5338,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2961,(R Z6014 u68 68),Z2961,Z2961⟩,⟨Z3829,(R (R Z7127 u64 64) u92 92),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3850,(R Z7207 u74 74),(R u1 Z8 1)⟩,⟨Z1187,Z4545,Z1187,Z1187⟩,⟨(R u109 Z2122 109),Z5343,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2970,(R Z6022 u68 68),Z2970,Z2970⟩⟩,⟨⟨(R u14 Z255 14),(R Z4042 u8 8),Z7746,(R u14 Z255 14)⟩,⟨(R u29 Z1472 29),(R Z4782 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),Z5457,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u108 Z3081 108),(R Z6256 u75 75),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4312,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4859 u8 8),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R Z5593 u27 27),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3327,Z6534,Z3327,Z3327⟩⟩,⟨⟨Z988,Z4419,Z988,Z988⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5244,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2719 113),Z5724,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3596,(R Z6698 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,Z7493,(R u65 Z30 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4587,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2209,Z5367,Z2209,Z2209⟩,⟨Z2991,Z6078,Z2991,Z2991⟩⟩,⟨⟨(R Z298 u78 78),Z4211,(R Z7790 u64 64),(R Z298 u78 78)⟩,⟨(R u93 Z1497 93),(R (R Z4801 u8 8) u27 27),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),Z5500,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3158,Z6370,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4332,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1757,(R Z4888 u8 8),Z1757,Z1757⟩,⟨(R u113 Z2558 113),Z5633,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,(R Z6568 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z1005,Z4459,Z1005,Z1005⟩,⟨(R Z1950 u46 46),Z5263,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2780,Z5760,Z2780,Z2780⟩,⟨Z3645,(R (R Z6807 u68 68) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3991 u8 8),(R Z7556 u64 64),(R u65 Z71 65)⟩,⟨Z1310,Z4668,Z1310,Z1310⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5389,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3025 u27 27),Z6138,(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨(R u103 Z342 103),Z4252,(R Z7847 u64 64),(R u103 Z342 103)⟩,⟨(R u93 Z1530 93),(R Z4820 u8 8),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 Z2478 108),(R Z5530 u27 27),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R Z3235 u64 64),Z6412,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z920,Z4362,Z920,Z920⟩,⟨(R u103 Z1808 103),Z5201,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),(R Z5666 u27 27),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3455,Z6608,Z3455,Z3455⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4491 u27 27),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2013 103),Z5297,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2831,Z5868,Z2831,Z2831⟩,⟨Z3719,(R (R Z6847 u64 64) u68 68),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4013 u8 8),(R Z7699 u92 92),(R (R Z139 u68 68) u75 75)⟩,⟨Z1404,Z4727,Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z5429,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3047,(R Z6204 u74 74),Z3047,Z3047⟩⟩,⟨⟨(R u14 Z466 14),Z4272,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1591 93),(R (R Z4839 u8 8) u27 27),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z5554,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3300,(R Z6495 u92 92),Z3300,Z3300⟩⟩,⟨⟨Z959,Z4384,Z959,Z959⟩,⟨(R Z1843 u44 44),Z5220,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2674,(R Z5700 u27 27),Z2674,Z2674⟩,⟨Z3501,Z6664,Z3501,Z3501⟩⟩,⟨⟨Z1141,Z4517,Z1141,Z1141⟩,⟨(R u56 Z2047 56),Z5322,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u49 Z2895 49),(R Z5992 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3767,Z6951,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3857,(R Z7285 u74 74),(R u1 Z18 1)⟩,⟨(R Z1195 u88 88),Z4549,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2146,Z5351,Z2146,Z2146⟩,⟨Z2976,(R (R Z6028 u64 64) u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u14 Z267 14),(R Z4047 u8 8),Z7761,(R u14 Z267 14)⟩,⟨(R u93 Z1485 93),(R Z4786 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2381 u78 78),Z5462,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3089,(R Z6272 u75 75),Z3089,Z3089⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4316,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1723,(R Z4865 u8 8),Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z5598,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3335,Z6546,Z3335,Z3335⟩⟩,⟨⟨Z992,Z4426,Z992,Z992⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5248 u27 27),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2737 56),Z5737,(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3616,(R Z6708 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R Z7514 u92 92),(R u1 Z36 1)⟩,⟨Z1254,Z4600,Z1254,Z1254⟩,⟨(R u108 Z2218 108),Z5372,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2996,Z6086,Z2996,Z2996⟩⟩,⟨⟨Z317,Z4219,Z7806,Z317⟩,⟨(R u29 Z1501 29),(R Z4806 u8 8),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),Z5508,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3183 u46 46),Z6380,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4336,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1762,(R Z4895 u8 8),Z1762,Z1762⟩,⟨(R u49 Z2579 49),Z5646,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3412,Z6580,Z3412,Z3412⟩⟩,⟨⟨Z1009,Z4465,Z1009,Z1009⟩,⟨Z1966,Z5268,Z1966,Z1966⟩,⟨(R Z2784 u120 120),Z5786,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3653,(R Z6813 u68 68),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3996 u8 8),(R Z7582 u92 92),(R u1 Z90 1)⟩,⟨Z1322,Z4683,Z1322,Z1322⟩,⟨(R u108 Z2282 108),Z5410,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3031,Z6154,Z3031,Z3031⟩⟩,⟨⟨Z347,Z4257,Z347,Z347⟩,⟨Z1553,(R Z4825 u8 8),Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z5535,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3246,Z6420,Z3246,Z3246⟩⟩,⟨⟨Z924,Z4368,Z924,Z924⟩,⟨Z1819,Z5206,Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R Z5673 u27 27),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3462,Z6616,Z3462,Z3462⟩⟩,⟨⟨Z1091,(R Z4495 u27 27),Z1091,Z1091⟩,⟨(R u103 Z2021 103),Z5304,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2841 56),(R Z5960 u68 68),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3738,(R (R Z6855 u64 64) u68 68),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4023 u8 8),(R (R Z7722 u64 64) u92 92),(R Z165 u12 12)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z4768 u8 8),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2318 109),Z5434,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,(R Z6216 u74 74),Z3051,Z3051⟩⟩,⟨⟨(R Z483 u12 12),Z4278,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1595 93),(R (R Z4844 u8 8) u27 27),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),Z5569,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3313,(R Z6502 u92 92),Z3313,Z3313⟩⟩,⟨⟨Z968,Z4399,Z968,Z968⟩,⟨Z1847,Z5224,Z1847,Z1847⟩,⟨Z2678,Z5708,Z2678,Z2678⟩,⟨Z3519,(R Z6672 u64 64),Z3519,Z3519⟩⟩,⟨⟨(R Z1145 u88 88),Z4527,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2063 103),Z5327,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u113 Z2934 113),(R Z5998 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3793,Z7023,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7356 u75 75),(R u65 Z22 65)⟩,⟨(R Z1199 u88 88),Z4553,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5357 u27 27),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2983,Z6046,Z2983,Z2983⟩⟩,⟨⟨Z283,Z4197,Z7770,Z283⟩,⟨(R u93 Z1489 93),(R Z4792 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z5468,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3100 u92 92),(R (R Z6292 u64 64) u75 75),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4320,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1734,(R Z4870 u8 8),Z1734,Z1734⟩,⟨(R u113 Z2550 113),Z5603,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3351,Z6554,Z3351,Z3351⟩⟩,⟨⟨Z997,Z4432,Z997,Z997⟩,⟨Z1931,(R Z5253 u27 27),Z1931,Z1931⟩,⟨(R u56 Z2750 56),Z5744,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3632,(R (R Z6766 u68 68) u75 75),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3962,Z7523,(R u1 Z40 1)⟩,⟨(R u93 Z1281 93),Z4616,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2241 u75 75),Z5379,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3002,(R Z6098 u64 64),Z3002,Z3002⟩⟩,⟨⟨Z329,Z4231,(R Z7811 u64 64),Z329⟩,⟨(R u29 Z1505 29),(R Z4811 u8 8),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5516,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3205,Z6390,Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4348,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1786 u39 39),(R Z4902 u8 8),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),(R Z5654 u27 27),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3422,Z6588,Z3422,Z3422⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4471 u27 27),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1972,Z5275,Z1972,Z1972⟩,⟨(R u56 Z2789 56),Z5810,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3671,(R (R Z6831 u68 68) u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4003 u8 8) u27 27),(R Z7596 u64 64),(R u1 Z100 1)⟩,⟨Z1351,Z4691,Z1351,Z1351⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5417,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3037,(R Z6178 u74 74),Z3037,Z3037⟩⟩,⟨⟨(R u80 Z394 80),Z4262,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1567 29),(R Z4829 u8 8),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2498 49),Z5540,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3260,Z6432,Z3260,Z3260⟩⟩,⟨⟨Z928,(R Z4375 u27 27),Z928,Z928⟩,⟨Z1825,(R Z5210 u27 27),Z1825,Z1825⟩,⟨(R u56 Z2647 56),(R Z5687 u27 27),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3488,(R Z6626 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u24 Z1108 24),(R Z4504 u27 27),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2026 103),Z5311,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z5968 u68 68) u75 75),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,⟨Z3758,(R Z6869 u68 68),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4028 u8 8),(R (R Z7729 u64 64) u92 92),(R u1 Z200 1)⟩,⟨Z1426,(R (R Z4772 u8 8) u27 27),Z1426,Z1426⟩,⟨(R u109 Z2322 109),(R Z5443 u27 27),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3061,(R Z6224 u74 74),Z3061,Z3061⟩⟩,⟨⟨(R Z534 u12 12),Z4293,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u80 Z1648 80),(R Z4849 u8 8),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2519 113),Z5578,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,(R Z6514 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z972,Z4404,Z972,Z972⟩,⟨(R u108 Z1855 108),Z5229,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2682 49),Z5714,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3555,Z6680,Z3555,Z3555⟩⟩,⟨⟨(R u24 Z1151 24),Z4532,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2082 u120 120),Z5331,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2950,(R Z6008 u68 68),Z2950,Z2950⟩,⟨Z3801,(R Z7035 u64 64),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R (R Z7387 u64 64) u75 75),(R u65 Z26 65)⟩,⟨(R u24 Z1206 24),Z4572,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2187 u74 74),(R Z5362 u27 27),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2987,Z6062,Z2987,Z2987⟩⟩,⟨⟨Z292,Z4204,(R Z7775 u64 64),Z292⟩,⟨(R u93 Z1493 93),(R Z4797 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5479,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6360 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4325,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1749,(R Z4883 u8 8),Z1749,Z1749⟩,⟨(R u113 Z2554 113),Z5608,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,Z6562,Z3357,Z3357⟩⟩,⟨⟨(R u24 Z1001 24),Z4447,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1940,Z5258,Z1940,Z1940⟩,⟨Z2770,Z5751,Z2770,Z2770⟩,⟨Z3639,(R Z6798 u68 68),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3987 u8 8),Z7542,(R u1 Z44 1)⟩,⟨(R u93 Z1293 93),Z4656,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5384,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3016,(R Z6126 u92 92),Z3016,Z3016⟩⟩,⟨⟨Z334,Z4243,(R Z7841 u64 64),Z334⟩,⟨(R u29 Z1509 29),(R Z4815 u8 8),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2470 80),(R Z5525 u27 27),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3209,(R Z6400 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z904,Z4357,Z904,Z904⟩,⟨(R Z1791 u39 39),Z5195,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),(R Z5660 u27 27),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3430,(R Z6598 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4476 u27 27),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1976,Z5284,Z1976,Z1976⟩,⟨(R u103 Z2827 103),Z5852,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3708,(R Z6839 u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4007 u8 8),(R Z7688 u92 92),(R u1 Z104 1)⟩,⟨(R (R Z1357 u74 74) u92 92),Z4707,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2302 45),Z5424,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3043,(R Z6194 u74 74),Z3043,Z3043⟩⟩,⟨⟨(R u1 Z420 1),(R Z4268 u27 27),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1581 93),(R Z4835 u8 8),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z5548,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3293,Z6442,Z3293,Z3293⟩⟩,⟨⟨Z934,Z4380,Z934,Z934⟩,⟨Z1834,Z5215,Z1834,Z1834⟩,⟨Z2663,(R Z5693 u27 27),Z2663,Z2663⟩,⟨Z3495,Z6656,Z3495,Z3495⟩⟩,⟨⟨Z1131,(R Z4512 u27 27),Z1131,Z1131⟩,⟨Z2030,(R Z5315 u27 27),Z2030,Z2030⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z5980 u68 68),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,⟨Z3762,(R Z6876 u68 68),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4037 u8 8),Z7739,(R u65 Z232 65)⟩,⟨(R (R Z1436 u12 12) u27 27),(R Z4777 u8 8),(R (R Z1436 u12 12) u27 27),(R (R Z1436 u12 12) u27 27)⟩,⟨(R u109 Z2326 109),(R Z5452 u27 27),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6238 u75 75),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4303,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4854 u8 8),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z5585,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,(R Z6524 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z983,Z4413,Z983,Z983⟩,⟨(R Z1867 u68 68),Z5234,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2705,Z5719,Z2705,Z2705⟩,⟨Z3586,(R Z6688 u64 64),Z3586,Z3586⟩⟩,⟨⟨(R u24 Z1158 24),Z4536,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2110 109),Z5339,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2962,(R Z6016 u68 68),Z2962,Z2962⟩,⟨Z3830,(R Z7162 u64 64),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38023 ok38023)
