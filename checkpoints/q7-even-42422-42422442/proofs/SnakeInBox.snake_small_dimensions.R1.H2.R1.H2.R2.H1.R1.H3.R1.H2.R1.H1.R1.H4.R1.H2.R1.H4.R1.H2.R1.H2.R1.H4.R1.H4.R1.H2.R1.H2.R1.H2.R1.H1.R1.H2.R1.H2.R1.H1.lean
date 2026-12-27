import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s29333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213658587176) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 7895918118056491204636) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 9371909855430677545006) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852679219) (lf 118759604551736) (lf 7852679219) (lf 7852679219))) (node (node (lf 79791760605869319544422404) (lf 14228414548) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532857727317475340) (lf 10469998620) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834406036) (lf 116561118134336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3514795)) (node (node (lf 46732801155093) (lf 783720896249823248) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 10604216350) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820701) (lf 134149546344456) (lf 6241820701) (lf 6241820701)) (lf 3293509)) (node (node (lf 48929945329673) (lf 86871619387416) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074925) (lf 864785694777147436) (lf 4094074925) (lf 4094074925)) (node (lf 7449927719) (lf 127553416003606) (lf 7449927719) (lf 7449927719)) (lf 3359103))) (node (node (node (lf 1597587) (lf 95668450983982) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 7895981168451274506268) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 98964368588852) (lf 1663051) (lf 1663051)) (node (lf 134706416615636) (lf 9445840952411284226104) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1155085) (lf 17046683683) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 94568603549726) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110881943) (lf 1144030862041055304) (lf 122610110881943) (lf 122610110881943)) (lf 3522841)) (node (node (lf 117110136316053) (lf 1144009971319816208) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 819747497601056808) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2089183) (lf 7969822176946659196936) (lf 2089183) (lf 2089183)) (lf 3539287)) (node (node (lf 119309428007049) (lf 7822203197156533583896) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592287) (lf 963864884700430380) (lf 4362592287) (lf 4362592287)) (node (lf 15638257833) (lf 1605700) (lf 15638257833) (lf 15638257833)) (lf 1335312))) (node (node (node (lf 11074117765) (lf 864791188510081078) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 9371756723147742019612) (lf 57727112224777) (lf 57727112224777)) (node (lf 1826959) (lf 7822284278442500816950) (lf 1826959) (lf 1826959)) (lf 1144050111280365782)) (node (node (lf 1171471) (lf 83571205406736) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 810734802667208734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106603545) (lf 139646433230924) (lf 48934106603545) (lf 48934106603545)) (lf 3309861)) (node (node (lf 47830836371475) (lf 5100863504) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107974313) (lf 11275075624) (lf 101717107974313) (lf 101717107974313)) (node (lf 1925351) (lf 101164465455116) (lf 1925351) (lf 1925351)) (lf 3342691)) (node (node (lf 990895282651824268) (lf 100065759117336) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17114325167) (lf 9371756733043346669614) (lf 17114325167) (lf 17114325167)) (node (lf 15906726061) (lf 118760409858116) (lf 15906726061) (lf 15906726061)) (lf 10939990040))) (node (node (node (lf 9597689991) (lf 1335368) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962452104) (lf 963856087936237596) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933972254741) (lf 1144014369366736950) (lf 48933972254741) (lf 48933972254741)) (lf 1153061708849987774)) (node (node (lf 1224988445433233416) (lf 810734797835190288) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 6936804533563976614036) (lf 1144001175227007006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778323) (lf 1015904) (lf 778323) (lf 778323)) (lf 3359031)) (node (node (lf 118208171532435) (lf 17046683664) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 98967589650476) (lf 499755) (lf 499755)) (node (lf 7852564517) (lf 127552879132686) (lf 7852564517) (lf 7852564517)) (lf 3211639)) (node (node (lf 1368227) (lf 954846692208443416) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 95662612480046) (lf 565315) (lf 565315)) (node (lf 17114718443) (lf 9445480653445977653284) (lf 17114718443) (lf 17114718443)) (lf 13087506460)))) (node (node (node (node (lf 1138821) (lf 819749701120606252) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 9371657643955939688476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430036103) (lf 11677958190) (lf 14430036103) (lf 14430036103)) (node (lf 16443662515) (lf 108864805060676) (lf 16443662515) (lf 16443662515))) (node (node (lf 83572078723204) (lf 14362632278) (lf 83572078723204) (lf 83572078723204)) (node (lf 95119232770189) (lf 6420223629252828135454) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 963875881695756352) (lf 1761367) (lf 1761367)) (lf 3408145)) (node (node (lf 83418980840614172431630340) (lf 94562832187408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 6715389554328785485864) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832803997) (lf 6789140484234552836104) (lf 14832803997) (lf 14832803997)) (lf 3342663)) (node (node (lf 10330573028832560988180) (lf 7822176175558769311768) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8389107757) (lf 94566322077740) (lf 8389107757) (lf 8389107757)) (node (lf 16040927463) (lf 134150485868566) (lf 16040927463) (lf 16040927463)) (lf 3539327))) (node (node (node (lf 2483101701) (lf 11678277678) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 9371720694350722990108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551661581) (lf 98964368621620) (lf 59928551661581) (lf 59928551661581)) (node (lf 134705476960436) (lf 8560262135479863541828) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 24740957921293) (lf 139648916504700) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071952929991475342) (lf 6715398556030482104350) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 1015880) (lf 118211661586583) (lf 118211661586583)) (lf 3473693)) (node (node (lf 117110136283269) (lf 1144013269854748688) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 864783493874843688) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348696) (lf 8560172030501967134728) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3318163)) (node (node (lf 972878684850667656) (lf 783709906368053272) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8523341879) (lf 11543511084) (lf 8523341879) (lf 8523341879)) (node (lf 7315742763) (lf 1933420) (lf 7315742763) (lf 7315742763)) (lf 8322048016))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 819740902410338332) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728595) (lf 9371810780636921724982) (lf 1728595) (lf 1728595)) (lf 1144050110474928310)) (node (node (lf 25840603750411) (lf 774704900767711248) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987412517) (lf 819742000042917918) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287332425) (lf 117661971955796) (lf 53332287332425) (lf 53332287332425)) (lf 3326247)) (node (node (lf 84023517438318590189256710) (lf 116553870311440) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107875993) (lf 139649252048936) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990891) (lf 91268860657676) (lf 1990891) (lf 1990891)) (lf 3178861)) (node (node (lf 1288081174635470870) (lf 864774697781821464) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 11806492703664705601592) (lf 7896026214343152943150) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 69826438291503) (lf 140750776959046) (lf 69826438291503) (lf 69826438291503)) (lf 107212585271320))) (node (node (node (lf 10134610055) (lf 10939531340) (lf 10134610055) (lf 10134610055)) (node (lf 7181033515) (lf 1144000075715411996) (lf 7181033515) (lf 7181033515)) (node (lf 102762089264516544363790356) (lf 105558217130048) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 70927023841377)) (node (node (lf 1543675923) (lf 954849988058529808) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 10603823134) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 76974940848136) (lf 1810643) (lf 1810643)) (lf 3473723)) (node (node (lf 6715326495144419672198) (lf 6641530511643681980440) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 819749695013699628) (lf 1564861) (lf 1564861)) (node (lf 15906676933) (lf 82473304375316) (lf 15906676933) (lf 15906676933)) (lf 3309943)) (node (node (lf 29140078370853) (lf 10201333784) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 954858784151928878) (lf 1614019) (lf 1614019)) (node (lf 16040911023) (lf 140748495257636) (lf 16040911023) (lf 16040911023)) (lf 783715955963707422)))) (node (node (node (node (lf 1138823) (lf 11544059948) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 756690505747988508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 100067638165556) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108019665060905138) (lf 127556637229126) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 92369178402948) (lf 1335392) (lf 92369178402948) (lf 92369178402948)) (node (lf 1062952877763674252) (lf 756691605259616286) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426781003799) (lf 1144019866924875840) (lf 65426781003799) (lf 65426781003799)) (lf 3178773)) (node (node (lf 99516339626131) (lf 1144008871808172048) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 774711503206318120) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620447) (lf 6789149491433807593480) (lf 8523620447) (lf 8523620447)) (lf 3391821)) (node (node (lf 101715094462613) (lf 6641602569237720039448) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559197) (lf 11543347244) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 1343524) (lf 16040911015) (lf 16040911015)) (lf 94560953065488))) (node (node (node (lf 2483200005) (lf 864790095440904244) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 783712103512260636) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939107644646129676) (lf 963869284625989684) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826975031351) (lf 9445705852119044259910) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 42334217805837) (lf 774702701744422928) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 783713203023888414) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 116556554731596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408159)) (node (node (lf 7822230218758660702340) (lf 100062001020944) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558569) (lf 92365419773992) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585337444088905816) (lf 9445624753240890982408) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3473761)) (node (node (lf 1279072873654419468) (lf 810731500911099928) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953575607) (lf 139649520484396) (lf 12953575607) (lf 12953575607)) (node (lf 1941613) (lf 2097280) (lf 1941613) (lf 1941613)) (lf 878287699444989976))) (node (node (node (lf 2617319431) (lf 107215269396544) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 864776896805077020) (lf 101716168319113) (lf 101716168319113)) (node (lf 16309199059) (lf 100063880249398) (lf 16309199059) (lf 16309199059)) (lf 14020088509751603462204)) (node (node (lf 11745222795) (lf 85766739034128) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 864777994974527518) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441764505) (lf 139652204838996) (lf 119311441764505) (lf 119311441764505)) (lf 3391789)) (node (node (lf 118207768879251) (lf 116554675683344) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288604825) (lf 7895990184446622285868) (lf 106115288604825) (lf 106115288604825)) (node (lf 8929278100447367282850) (lf 1163278) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211631)) (node (node (lf 122058542669974) (lf 10201137176) (lf 122058542669974) (lf 122058542669974)) (node (lf 1441222253865304120) (lf 9371765740242601426990) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1648386740300070958) (lf 129757942218856) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 107212853280796))) (node (node (node (lf 13355901063) (lf 1335372) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 9371900838335818137628) (lf 15772000427) (lf 15772000427)) (node (lf 121510599237829) (lf 105561438355520) (lf 121510599237829) (lf 121510599237829)) (lf 17249067201)) (node (node (lf 12013723795) (lf 774711497837576208) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 9371900839435329765406) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 82472499068936) (lf 1728715) (lf 1728715)) (lf 3408193)) (node (node (lf 7896026205551489900678) (lf 85772107743256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564843) (lf 100067101294636) (lf 1564843) (lf 1564843)) (node (lf 15369543845) (lf 127553281785876) (lf 15369543845) (lf 15369543845)) (lf 3219847)) (node (node (lf 88255274414891845003001860) (lf 139648178307096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1144009971320061998) (lf 1613893) (lf 1613893)) (node (lf 1958121) (lf 118758396592166) (lf 1958121) (lf 1958121)) (lf 89620801650718)))) (node (node (node (node (lf 1204363) (lf 94566322036780) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 6715389547731715719196) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745221) (lf 105565196386356) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727329169461) (lf 140753461313646) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9597722763) (lf 8322285635) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 6420241643651337650206) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748167) (lf 622664) (lf 119311441748167) (lf 119311441748167)) (lf 3326231)) (node (node (lf 99516339658901) (lf 954858784151683088) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505322663) (lf 9371729708147047514152) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523603999) (lf 108860778528776) (lf 8523603999) (lf 8523603999)) (lf 3391829)) (node (node (lf 119309428007063) (lf 774702707113295896) (lf 119309428007063) (lf 119309428007063)) (node (lf 864795044384964764) (lf 954857685445673004) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9076870068535266164902) (lf 118758396592166) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 107215269134352))) (node (node (node (lf 10000343173) (lf 12080930868) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 810733699934355484) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663119) (lf 12080611380) (lf 1663119) (lf 1663119)) (node (lf 140204310323415) (lf 9445840985396633059444) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 85771370446980) (lf 864774695634010128) (lf 85771370446980) (lf 85771370446980)) (node (lf 12148170899) (lf 7084360459103108497438) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 117656066375756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522847)) (node (node (lf 30238650343447) (lf 105558217064464) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953542169) (lf 92365419806760) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925349) (lf 9445777875628221857800) (lf 1925349) (lf 1925349)) (lf 3195235)) (node (node (lf 103364630315148) (lf 9371756720948718764056) (lf 103364630315148) (lf 103364630315148)) (node (lf 12819292335) (lf 7896017207143898185774) (lf 12819292335) (lf 12819292335)) (node (lf 68726792429613) (lf 130854232637496) (lf 68726792429613) (lf 68726792429613)) (lf 819738698689306648))) (node (node (node (lf 4764852231) (lf 105561438289955) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468516) (lf 85767007830044) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16309182611) (lf 963870384137617462) (lf 16309182611) (lf 16309182611)) (lf 14093884494345342271550)) (node (node (lf 11745353871) (lf 1144000075715018768) (lf 11745353871) (lf 11745353871)) (node (lf 103916265447589) (lf 9371810767442782191646) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564360344) (lf 1144031961552781398) (lf 14564360344) (lf 14564360344)) (lf 3277107)) (node (node (lf 100615582834823) (lf 786448) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495894168) (lf 9371729710346070769708) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 7852630117) (lf 127552879132686) (lf 7852630117) (lf 7852630117)) (lf 3309935)) (node (node (lf 319523) (lf 83571205832728) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 864786792409727022) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911023) (lf 140753998184566) (lf 16040911023) (lf 16040911023)) (lf 107212853477404))) (node (node (node (lf 22541666230281) (lf 8322121795) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 9371909845535072895004) (lf 1417261) (lf 1417261)) (node (lf 134704738771093) (lf 105559559340096) (lf 134704738771093) (lf 134704738771093)) (lf 3293443)) (node (node (lf 15944596496403) (lf 954855485616750608) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633258023) (lf 9371909846634584522782) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321741) (lf 101164197019656) (lf 6510321741) (lf 6510321741)) (lf 3522881)) (node (node (lf 31337759301653) (lf 6641539518842936737816) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 7822284272944942678060) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 9002983966861419020308) (lf 7047274567) (lf 7047274567)) (lf 3441021)) (node (node (lf 125905692598437) (lf 6641539521041959993372) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377182341) (lf 9371900848231422787630) (lf 125908377182341) (lf 125908377182341)) (node (lf 2105581) (lf 140748629475366) (lf 2105581) (lf 2105581)) (lf 89620801880094))))) (node (node (node (node (node (lf 286739) (lf 92365419733032) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 711654509474201628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736542807803314182) (lf 11677728814) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986896947) (lf 134152767569976) (lf 7986896947) (lf 7986896947))) (node (node (lf 92919001325703) (lf 14227767363) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532865973856059404) (lf 139648446742556) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9002984002601856041108) (lf 954868682440998976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3547567)) (node (node (lf 29139004465157) (lf 810742494416699408) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 139648580960286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369933) (lf 140746616209416) (lf 8389369933) (lf 8389369933)) (lf 3162439)) (node (node (lf 48932092846101) (lf 711652312329994264) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074909) (lf 9371810775139363586092) (lf 4094074909) (lf 4094074909)) (node (lf 7986798663) (lf 140747555733526) (lf 7986798663) (lf 7986798663)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 954858784151683107) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338427527) (lf 774704904257503260) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175328511995280900106) (lf 1144013269854912564) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 134706416615604) (lf 7969885260326791331908) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 15944059559947) (lf 17046986878) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971431) (lf 774706005648179230) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415303) (lf 14362001480) (lf 135804250415303) (lf 135804250415303)) (lf 3375389)) (node (node (lf 99516339626117) (lf 98962489376784) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 100066832859176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826975) (lf 8560117987306438590472) (lf 1826975) (lf 1826975)) (lf 3359067)) (node (node (lf 828746454143238280) (lf 7895990173451506008088) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523358271) (lf 117659287601196) (lf 8523358271) (lf 8523358271)) (node (lf 15638241449) (lf 1622086) (lf 15638241449) (lf 15638241449)) (lf 548880))) (node (node (node (lf 13221601413) (lf 954863182198366262) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 7084369465202851627036) (lf 57728185999369) (lf 57728185999369)) (node (lf 1958031) (lf 864791190456238134) (lf 1958031) (lf 1958031)) (lf 1144050111280365750)) (node (node (lf 17043571204107) (lf 1143997876691730448) (lf 17043571204107) (lf 17043571204107)) (node (lf 1482805) (lf 9371756724247253647390) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 1015884) (lf 53332287348809) (lf 53332287348809)) (lf 3162407)) (node (node (lf 47830836371463) (lf 116553870278672) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717107974297) (lf 92367299018792) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990887) (lf 108861046964236) (lf 1990887) (lf 1990887)) (lf 3178857)) (node (node (lf 1302559) (lf 819738703387082776) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 7084369475098456277038) (lf 17114325151) (lf 17114325151)) (node (lf 15906676909) (lf 140750642741316) (lf 15906676909) (lf 15906676909)) (lf 10201096216))) (node (node (node (lf 10134560903) (lf 589891) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 85768350040092) (lf 1400875) (lf 1400875)) (node (lf 64327403610133) (lf 12214829110) (lf 64327403610133) (lf 64327403610133)) (lf 1153061708313116862)) (node (node (lf 149534722342924) (lf 819741997224149008) (lf 149534722342924) (lf 149534722342924)) (node (lf 9002857885867424759972) (lf 954849988058906654) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778315) (lf 17046683744) (lf 778315) (lf 778315)) (lf 3424567)) (node (node (lf 100615985488007) (lf 139646433460240) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 810742499248603180) (lf 516139) (lf 516139)) (node (lf 6778560549) (lf 135249460641806) (lf 6778560549) (lf 6778560549)) (lf 3228023)) (node (node (lf 1400995) (lf 9371900836136794882072) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 11677532206) (lf 581699) (lf 581699)) (node (lf 16040943791) (lf 118758262374436) (lf 16040943791) (lf 16040943791)) (lf 85770229014556)))) (node (node (node (node (lf 1204357) (lf 878307491996762156) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 6346436651858344083484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 139649654702126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577880275) (lf 118760409858116) (lf 16577880275) (lf 16577880275))) (node (node (lf 92368171745412) (lf 14362001475) (lf 92368171745412) (lf 92368171745412)) (node (lf 846771849111306380) (lf 7084306415907579953182) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426915254355) (lf 9371909865326282195008) (lf 65426915254355) (lf 65426915254355)) (lf 3457297)) (node (node (lf 86321931657363) (lf 954857684640038928) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091751) (lf 774711499985092648) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832795804) (lf 8560027915313891016712) (lf 14832795804) (lf 14832795804)) (lf 3162443)) (node (node (lf 10330573028832560988168) (lf 756688306724732952) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389107741) (lf 954857684640301100) (lf 8389107741) (lf 8389107741)) (node (lf 16577798375) (lf 135249997512726) (lf 16577798375) (lf 16577798375)) (lf 107212584452112))) (node (node (node (lf 1409392645) (lf 13087653934) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 7084333436405832597532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249052438445024641036) (lf 954862083492184116) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2023543) (lf 9445705851019532632132) (lf 2023543) (lf 2023543))) (node (node (lf 42333143965709) (lf 139651063988348) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260750) (lf 7084333437505344225310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164759) (lf 17046683720) (lf 135804116164759) (lf 135804116164759)) (lf 3490077)) (node (node (lf 6641530511650192507012) (lf 864791188308672528) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558581) (lf 105564391079976) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450695256) (lf 9445615746041636225032) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3375457)) (node (node (lf 972878684850651272) (lf 9371729699350954491928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228243487) (lf 94566322274348) (lf 4228243487) (lf 4228243487)) (node (lf 7449960523) (lf 1949806) (lf 7449960523) (lf 7449960523)) (lf 13087244304))) (node (node (node (lf 7231862348606289805445) (lf 105558217064483) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168335497) (lf 9371765730346996776988) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839167571) (lf 12214403126) (lf 5839167571) (lf 5839167571)) (lf 14020102025498824900668)) (node (node (lf 25840603750407) (lf 783712100156669968) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638464533) (lf 100066161770526) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332377) (lf 9371909876321398472788) (lf 53332287332377) (lf 53332287332377)) (lf 3457321)) (node (node (lf 84023517546404981246148614) (lf 622608) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288703145) (lf 1144006672785571880) (lf 106115288703145) (lf 106115288703145)) (node (lf 1925315) (lf 118756651761676) (lf 1925315) (lf 1925315)) (lf 3244397)) (node (node (lf 1288081174635470862) (lf 105563317338136) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 11806492703664705601592) (lf 819750796135940142) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1648386740300103782) (lf 127557845188696) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 711654507528044572))) (node (node (node (lf 11208351879) (lf 6443073603) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 954848889352650780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632852) (lf 954868679756546112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70927023841345)) (node (node (lf 3422740499) (lf 10603446288) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424645268) (lf 86869740716062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 7969624018563054534664) (lf 1810635) (lf 1810635)) (lf 3506491)) (node (node (lf 7895918115861830975622) (lf 7084252369413516525592) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 7822239236948668891180) (lf 1548467) (lf 1548467)) (node (lf 15906676901) (lf 1212436) (lf 15906676901) (lf 15906676901)) (lf 3342711)) (node (node (lf 88253503491431971867082756) (lf 83571205996568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 95663954690094) (lf 1630403) (lf 1630403)) (node (lf 17114718383) (lf 8560118002699601379364) (lf 17114718383) (lf 17114718383)) (lf 864780749256523806)))) (node (node (node (node (lf 1204359) (lf 11543273516) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 92369446043676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 864790089333997620) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007157) (lf 129756868477016) (lf 2007157) (lf 2007157))) (node (node (lf 1006739467) (lf 786499) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 92369580261406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426780905495) (lf 12885917760) (lf 65426780905495) (lf 65426780905495)) (lf 3195157)) (node (node (lf 117108525670547) (lf 819750793317302288) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 783718700582027304) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338079) (lf 8560036922513145774088) (lf 6510338079) (lf 6510338079)) (lf 3457357)) (node (node (lf 119307280507029) (lf 7084324427007554584600) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058221) (lf 94566322110508) (lf 12685058221) (lf 12685058221)) (node (lf 16577781959) (lf 140748495257636) (lf 16577781959) (lf 16577781959)) (lf 100059182293008))) (node (node (node (lf 4630683653) (lf 98962489499700) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 95667980976156) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601103884) (lf 9371909858729212428340) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13798700558169410289718) (lf 9445777909713082318918) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 95118293049483) (lf 783709901133381648) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691421747) (lf 95668115193886) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 1144030862041055308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440927)) (node (node (lf 7822230220957683957892) (lf 12214255632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558553) (lf 11274879016) (lf 35737953558553) (lf 35737953558553)) (node (lf 876647) (lf 8560262102494514708488) (lf 876647) (lf 876647)) (lf 3490145)) (node (node (lf 1279072875734867988) (lf 810731502253277208) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12953575599) (lf 1144008871808827436) (lf 12953575599) (lf 12953575599)) (node (lf 68726792478797) (lf 108863999754296) (lf 68726792478797) (lf 68726792478797)) (lf 878294296514854936))) (node (node (node (lf 4764803079) (lf 12886237248) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 105563585773596) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295916691) (lf 1144014369366573110) (lf 14295916691) (lf 14295916691)) (lf 2089087)) (node (node (lf 96217938911367) (lf 954848888546885648) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 864777996316704798) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564376788) (lf 1144030862041382996) (lf 14564376788) (lf 14564376788)) (lf 3457325)) (node (node (lf 87421443301511) (lf 14227767312) (lf 87421443301511) (lf 87421443301511)) (node (lf 864792845495992488) (lf 783720899605282860) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 7315726437) (lf 101164599672846) (lf 7315726437) (lf 7315726437)) (lf 3244399)) (node (node (lf 122058542669966) (lf 954846689524023320) (lf 122058542669966) (lf 122058542669966)) (node (lf 141300197744825) (lf 864786791067549742) (lf 141300197744825) (lf 141300197744825)) (node (lf 1958123) (lf 140753058660456) (lf 1958123) (lf 1958123)) (lf 85767007526940))) (node (node (node (lf 13356032135) (lf 622659) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 963856088607408156) (lf 11745452171) (lf 11745452171)) (node (lf 134705007239381) (lf 1144019866924679232) (lf 134705007239381) (lf 134705007239381)) (lf 17249059008)) (node (node (lf 14161207443) (lf 819747494782369808) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 963857188119035934) (lf 65424767508519) (lf 65424767508519)) (node (lf 122060556353738) (lf 90169080578056) (lf 122060556353738) (lf 122060556353738)) (lf 3440961)) (node (node (lf 7896026205551422750854) (lf 702645113075236888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 819749698503360556) (lf 1466539) (lf 1466539)) (node (lf 9003074085041038983332) (lf 140747421515796) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375485)) (node (node (lf 88255274414894044026257412) (lf 1143997876692549656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 954858784957300782) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105583) (lf 127554489745446) (lf 2105583) (lf 2105583)) (lf 10940039198)))) (node (node (node (node (lf 1335435) (lf 107213927448620) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 7084324429206577840156) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 864790092823658548) (lf 48933166948361) (lf 48933166948361)) (node (lf 13724904574675183108148) (lf 135256305746036) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13624254603) (lf 1335420) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810447) (lf 7084324430306089467934) (lf 61026049810447) (lf 61026049810447)) (node (lf 135804250415315) (lf 8322121800) (lf 135804250415315) (lf 135804250415315)) (lf 3408153)) (node (node (lf 117108525703317) (lf 95663954444304) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 810740297004122152) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 118756383326216) (lf 1827031) (lf 1827031)) (lf 3424597)) (node (node (lf 101715094446217) (lf 6641611576436974796824) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 1621353597059760200) (lf 127554489745446) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 6442999824))) (node (node (node (lf 11074084997) (lf 12080144436) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 810733701276532764) (lf 57727112241161) (lf 57727112241161)) (node (lf 1827015) (lf 139650057355316) (lf 1827015) (lf 1827015)) (lf 140204310323383)) (node (node (lf 94567463469188) (lf 83567984181264) (lf 94567463469188) (lf 94567463469188)) (node (lf 16308936883) (lf 810734799177547806) (lf 16308936883) (lf 16308936883)) (node (lf 1777753) (lf 1144031961552699468) (lf 1777753) (lf 1777753)) (lf 3178789)) (node (node (lf 47830836387863) (lf 12885426192) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638497305) (lf 11274911784) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990885) (lf 81373255860236) (lf 1990885) (lf 1990885)) (lf 3228003)) (node (node (lf 120956816359564) (lf 7084369463003828371480) (lf 120956816359564) (lf 120956816359564)) (node (lf 12819292319) (lf 810743596881182766) (lf 12819292319) (lf 12819292319)) (node (lf 68726792233005) (lf 134152767569976) (lf 68726792233005) (lf 68726792233005)) (lf 819744752580083736))) (node (node (node (lf 2617434119) (lf 105561438314560) (lf 2617434119) (lf 2617434119)) (node (lf 1044928033423917192) (lf 10469572636) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929188018558074372242) (lf 9371909859828724056118) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141304358953199)) (node (node (lf 783713206178758790) (lf 756691601501437968) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 954849988058873886) (lf 101716973625493) (lf 101716973625493)) (node (lf 778333) (lf 14362312790) (lf 778333) (lf 778333)) (lf 3375413)) (node (node (lf 118207768879239) (lf 8322285584) (lf 118207768879239) (lf 118207768879239)) (node (lf 864792845361676440) (lf 6715425585324827770924) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 7315693637) (lf 140747018862606) (lf 7315693637) (lf 7315693637)) (lf 3342703)) (node (node (lf 352291) (lf 1143997876692156440) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 105564793733166) (lf 140750441922748) (lf 140750441922748)) (node (lf 2089199) (lf 91270471270436) (lf 2089199) (lf 2089199)) (lf 10469269532))) (node (node (node (lf 40133852274697) (lf 13087244364) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964965) (lf 10469769244) (lf 59926403964965) (lf 59926403964965)) (node (lf 134705007206549) (lf 12885524544) (lf 134705007206549) (lf 134705007206549)) (lf 3326211)) (node (node (lf 29139004465171) (lf 92365419511824) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258007) (lf 10603986974) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389402717) (lf 107761266884616) (lf 8389402717) (lf 8389402717)) (lf 3547567)) (node (node (lf 48929945346069) (lf 7084261376612771282968) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575917) (lf 7896071249239915102252) (lf 4362575917) (lf 4362575917)) (node (lf 7047274535) (lf 1228822) (lf 7047274535) (lf 7047274535)) (lf 3473789)) (node (node (lf 99517145063557) (lf 6715326497336932417564) (lf 99517145063557) (lf 99517145063557)) (node (lf 125358554259650) (lf 963865984212058158) (lf 125358554259650) (lf 125358554259650)) (node (lf 2105577) (lf 8560118003799113007142) (lf 2105577) (lf 2105577)) (lf 1144003926154002462))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11275624488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 86871887822876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504384708614) (lf 95665833902126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577896691) (lf 135252279214136) (lf 16577896691) (lf 16577896691))) (node (node (lf 92919001325701) (lf 14228676692) (lf 92919001325701) (lf 92919001325701)) (node (lf 90673421238057828838834188) (lf 1144000075715805212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9003002017000365523092) (lf 9371900858127027437632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260681)) (node (node (lf 46732801187861) (lf 819749693805658128) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 1144001175227432990) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241755165) (lf 6125057697579801018376) (lf 6241755165) (lf 6241755165)) (lf 3260743)) (node (node (lf 48932092846089) (lf 9371657641756916432920) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107765) (lf 94563100852268) (lf 8389107765) (lf 8389107765)) (node (lf 7986798631) (lf 91269531746326) (lf 7986798631) (lf 7986798631)) (lf 3408255))) (node (node (node (lf 1089541) (lf 95663954444323) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 94568469331996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1925323) (lf 98962489573428) (lf 1925323) (lf 1925323)) (node (lf 134706416484532) (lf 8560181070686570725444) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 42333143932939) (lf 17046683715) (lf 42333143932939) (lf 42333143932939)) (node (lf 855780147877691534) (lf 9371720695450234617886) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 786504) (lf 119311441649815) (lf 119311441649815)) (lf 3391773)) (node (node (lf 117108525670533) (lf 12080021520) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 864783492532666408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587295) (lf 7305793433487435923464) (lf 17114587295) (lf 17114587295)) (lf 3391835)) (node (node (lf 972861642219094152) (lf 783709904489005080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309039) (lf 963864886579478572) (lf 4228309039) (lf 4228309039)) (node (lf 128108541542568) (lf 1769560) (lf 128108541542568) (lf 128108541542568)) (lf 1597456))) (node (node (node (lf 11074183301) (lf 12215148598) (lf 11074183301) (lf 11074183301)) (node (lf 10920724715757726105608) (lf 819740900531290140) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16040648847) (lf 105565330604086) (lf 16040648847) (lf 16040648847)) (lf 1144050111280234678)) (node (node (lf 17043571204103) (lf 711654505045000208) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339638579237) (lf 819741998432305182) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348761) (lf 17046683724) (lf 53332287348761) (lf 53332287348761)) (lf 3211559)) (node (node (lf 47832447049751) (lf 589840) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719529) (lf 1144006672785342504) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892547) (lf 127552744914956) (lf 1892547) (lf 1892547)) (lf 3211625)) (node (node (lf 1288063580368977934) (lf 864774696439644184) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581121) (lf 819750794525327406) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 118760544075846) (lf 1957999) (lf 1957999)) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 1597512) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 10469605404) (lf 3154485291) (lf 3154485291)) (node (lf 64327135043605) (lf 139650191573046) (lf 64327135043605) (lf 64327135043605)) (lf 1148553160883421374)) (node (node (lf 149534722342920) (lf 864777994168942608) (lf 149534722342920) (lf 149534722342920)) (node (lf 9002857885867424759956) (lf 963857187447865374) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558297154291384394) (lf 139646433460320) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3359035)) (node (node (lf 118208171532423) (lf 6198808653873847435288) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 9371756731943835041836) (lf 417835) (lf 417835)) (node (lf 15906709733) (lf 140747018862606) (lf 15906709733) (lf 15906709733)) (lf 3252619)) (node (node (lf 1466531) (lf 117657945423896) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 95665833705518) (lf 614467) (lf 614467)) (node (lf 17114718439) (lf 127554355527716) (lf 17114718439) (lf 17114718439)) (lf 107212853706780)))) (node (node (node (node (lf 1335429) (lf 94568939520044) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 756690504137375772) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1144009971320455214) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577880243) (lf 127556503011396) (lf 16577880243) (lf 16577880243))) (node (node (lf 756688309476966532) (lf 14362894422) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062952877763674276) (lf 756691603649003550) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426915254295) (lf 12885688384) (lf 65426915254295) (lf 65426915254295)) (lf 3490065)) (node (node (lf 99516071190675) (lf 11543085072) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505339063) (lf 774711501327269928) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 9445471630853560107016) (lf 1826911) (lf 1826911)) (lf 3244363)) (node (node (lf 10330573028832560971784) (lf 92369177608216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559221) (lf 963864884029259820) (lf 12953559221) (lf 12953559221)) (node (lf 15638257831) (lf 140747555733526) (lf 15638257831) (lf 15638257831)) (lf 107212852920336))) (node (node (node (lf 2483134469) (lf 95668451377198) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 7822203199355556839452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124496039062568972) (lf 116560312827956) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826975260759) (lf 9445777908613570691140) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 42334217707533) (lf 702645106632753168) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664227982) (lf 783713201681711134) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 139646433460296) (lf 135804116066455) (lf 135804116066455)) (lf 3522845)) (node (node (lf 7822122132367603810436) (lf 100060658843664) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772813353) (lf 92364077596712) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585337444088922204) (lf 7969885227341442498568) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3408225)) (node (node (lf 1286173) (lf 7084360455804573614104) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 1144008871808598060) (lf 8523341871) (lf 8523341871)) (node (lf 16040960235) (lf 1998964) (lf 16040960235) (lf 16040960235)) (lf 139648916504592))) (node (node (node (lf 1105927) (lf 107215269232704) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 864776895194464284) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438002440724053245970) (lf 100062001201206) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 14020102025498824769596)) (node (node (lf 96217938911371) (lf 819740897712504848) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 819742001921966110) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972287513) (lf 14227865684) (lf 48933972287513) (lf 48933972287513)) (lf 3326251)) (node (node (lf 87421443301523) (lf 8322121744) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288703129) (lf 7084333445201925619756) (lf 106115288703129) (lf 106115288703129)) (node (lf 1990851) (lf 81373390077966) (lf 1990851) (lf 1990851)) (lf 3342701)) (node (node (lf 104464276177038) (lf 864774699660869656) (lf 104464276177038) (lf 104464276177038)) (node (lf 1441222253865320508) (lf 100067235512366) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1648378493627318318) (lf 134154915053656) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 819744752848519196))) (node (node (node (lf 13355835527) (lf 13087014988) (lf 13355835527) (lf 13355835527)) (node (lf 11745468587) (lf 116558702215196) (lf 11745468587) (lf 11745468587)) (node (lf 134704738771155) (lf 105559559307328) (lf 134704738771155) (lf 134704738771155)) (lf 70927023611969)) (node (node (lf 10134659219) (lf 86869740339216) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1144001175227039774) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 78074452492296) (lf 1827027) (lf 1827027)) (lf 3350935)) (node (node (lf 7896026205551489900690) (lf 7895909108658213191704) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548459) (lf 7896026213243641315372) (lf 1548459) (lf 1548459)) (node (lf 16443547845) (lf 101165002326036) (lf 16443547845) (lf 16443547845)) (lf 3449251)) (node (node (lf 88255274414894044227608610) (lf 1143997876692320280) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 11677564974) (lf 1663171) (lf 1663171)) (node (lf 17248936173) (lf 9445777891021384646692) (lf 17248936173) (lf 17248936173)) (lf 864777994370547742)))) (node (node (node (node (lf 1335431) (lf 13087637548) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 6420241642551826022428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 864790089602433076) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727329415221) (lf 134154915053656) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2885787659) (lf 1597536) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763625100) (lf 756691607138664478) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 103366625961301253300994070) (lf 139650862661696) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3277077)) (node (node (lf 117110136283283) (lf 864786790262095888) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418983) (lf 95668786282536) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523604055) (lf 9445480638052814864392) (lf 8523604055) (lf 8523604055)) (lf 3162451)) (node (node (lf 101715094462601) (lf 774702705234247704) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058205) (lf 1144008871808434220) (lf 12685058205) (lf 12685058205)) (node (lf 16577781927) (lf 1359910) (lf 16577781927) (lf 16577781927)) (lf 100066497314832))) (node (node (node (lf 4630814725) (lf 107214464090164) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 783712105391308828) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663175) (lf 12080382004) (lf 1663175) (lf 1663175)) (node (lf 140204310421719) (lf 9445804941206451241048) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 95118293049477) (lf 810731499300257808) (lf 95118293049477) (lf 95118293049477)) (node (lf 92487031301390908245950482) (lf 783713204902936606) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076770979996205891734) (lf 117654187327564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3473695)) (node (node (lf 7822230220957885309060) (lf 100063880069136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772715033) (lf 92367298822184) (lf 31339772715033) (lf 31339772715033)) (node (lf 106994141370981130044981282) (lf 9002983960264349253640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795)) (node (node (lf 1279072875734867980) (lf 98966247473176) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953575583) (lf 6715425586424339398702) (lf 12953575583) (lf 12953575583)) (node (lf 68726792478765) (lf 118759604551736) (lf 68726792478765) (lf 68726792478765)) (lf 783715955561054232))) (node (node (node (lf 1543626759) (lf 12885450816) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160329) (lf 864776898684125212) (lf 128105521160329) (lf 128105521160329)) (node (lf 16309215443) (lf 116560447045686) (lf 16309215443) (lf 16309215443)) (lf 14093889002893308837950)) (node (node (lf 10671480967) (lf 10469212176) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 105563719991326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311374647448) (lf 14362083414) (lf 119311374647448) (lf 119311374647448)) (lf 3359023)) (node (node (lf 100615985504407) (lf 1144030862041055248) (lf 100615985504407) (lf 100615985504407)) (node (lf 864792845495992472) (lf 95669054717996) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7852597349) (lf 107761669537806) (lf 7852597349) (lf 7852597349)) (lf 3260783)) (node (node (lf 999903581552427150) (lf 963853888912982040) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115624304824) (lf 7822284274044454305838) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040943791) (lf 140753461313646) (lf 16040943791) (lf 16040943791)) (lf 954870333855924252))) (node (node (node (lf 1122313) (lf 1597516) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 121510599237781) (lf 954868679756578880) (lf 121510599237781) (lf 121510599237781)) (lf 3162371)) (node (node (lf 945853788350218387) (lf 92363808899088) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65424767508503) (lf 117658348077086) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 91268592222216) (lf 1810525) (lf 1810525)) (lf 3473729)) (node (node (lf 1253401) (lf 9371648634557661675544) (lf 1253401) (lf 1253401)) (node (lf 104466222563498) (lf 9371765739143089799212) (lf 104466222563498) (lf 104466222563498)) (node (lf 7449944167) (lf 118757188632596) (lf 7449944167) (lf 7449944167)) (lf 3391869)) (node (node (lf 99517413531813) (lf 6198817663272125448220) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 116559910174766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248919785) (lf 134151559610406) (lf 17248919785) (lf 17248919785)) (lf 10603749406)))) (node (node (node (node (lf 1597579) (lf 819750800632234030) (lf 1597579) (lf 1597579)) (node (lf 100616656707719) (lf 774704902646890524) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 9371810779537410097204) (lf 57729259970569) (lf 57729259970569)) (node (lf 134706483601589) (lf 140753863966836) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11476787339) (lf 1015875) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 7895981169550786134046) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748119) (lf 139646433067080) (lf 119311441748119) (lf 119311441748119)) (lf 3424537)) (node (node (lf 99516071190661) (lf 11677319184) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 98967321215016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587351) (lf 127552476479496) (lf 17114587351) (lf 17114587351)) (lf 3408215)) (node (node (lf 119307280490633) (lf 7084333434206809341976) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592311) (lf 954857687324721196) (lf 4362592311) (lf 4362592311)) (node (lf 1621353597059760168) (lf 140748629475366) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 13087014928))) (node (node (node (lf 13221568645) (lf 13087703092) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 98966515908636) (lf 31338833158153) (lf 31338833158153)) (node (lf 1958087) (lf 864791188845625398) (lf 1958087) (lf 1958087)) (lf 140204310192311)) (node (node (lf 94568470126730) (lf 954846689523597328) (lf 94568470126730) (lf 94568470126730)) (node (lf 12282388627) (lf 810734799445983262) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 786508) (lf 53332287348821) (lf 53332287348821)) (lf 3195173)) (node (node (lf 47832447000599) (lf 105561438289936) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953443865) (lf 117659019165736) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876163) (lf 7969660049559096819724) (lf 1876163) (lf 1876163)) (lf 3260771)) (node (node (lf 120958896808084) (lf 819738700165857304) (lf 120958896808084) (lf 120958896808084)) (node (lf 17114325175) (lf 98967723868206) (lf 17114325175) (lf 17114325175)) (node (lf 13429788191944845590572) (lf 140749837434936) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 864780748853870616))) (node (node (node (lf 4764917767) (lf 107215269625920) (lf 4764917767) (lf 4764917767)) (node (lf 8560118005452542083208) (lf 85770229055516) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1744981) (lf 12214599734) (lf 1744981) (lf 1744981)) (lf 1153061708850118878)) (node (node (lf 9346855575561) (lf 774706000279355408) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 10603790366) (lf 134702591025317) (lf 134702591025317)) (node (lf 761939) (lf 139652339056726) (lf 761939) (lf 761939)) (lf 3391797)) (node (node (lf 118209782161559) (lf 139646433230864) (lf 118209782161559) (lf 118209782161559)) (node (lf 516157) (lf 7084360466799689891884) (lf 516157) (lf 516157)) (node (lf 7315693605) (lf 91268994875406) (lf 7315693605) (lf 7315693605)) (lf 3482023)) (node (node (lf 417827) (lf 954846690329395224) (lf 417827) (lf 417827)) (node (lf 140750441922744) (lf 864786794288775214) (lf 140750441922744) (lf 140750441922744)) (node (lf 17114718383) (lf 6789149506826970382372) (lf 17114718383) (lf 17114718383)) (lf 10940022812))) (node (node (node (lf 40134926016521) (lf 139646433067075) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403915789) (lf 85770229252124) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002018649834406084) (lf 105561438388288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3416479)) (node (node (lf 29139004497941) (lf 11274616848) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 86869740879902) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 118756383326216) (lf 6510321693) (lf 6510321693)) (lf 3195205)) (node (node (lf 48932092846103) (lf 711652309108768792) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575901) (lf 864785692898099244) (lf 4362575901) (lf 4362575901)) (node (lf 7986864231) (lf 101165136543766) (lf 7986864231) (lf 7986864231)) (lf 3506557)) (node (node (lf 125906229469349) (lf 7084261378811794538524) (lf 125906229469349) (lf 125906229469349)) (node (lf 116561454579844) (lf 117659421818926) (lf 116561454579844) (lf 116561454579844)) (node (lf 140753462198504) (lf 9445705834526858215462) (lf 140753462198504) (lf 140753462198504)) (lf 1144021518340046878))))) (node (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 711654511353249820) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503909063) (lf 1144009971320225838) (lf 15503909063) (lf 15503909063)) (node (lf 16443662547) (lf 140749837434936) (lf 16443662547) (lf 16443662547))) (node (node (lf 756688309476966532) (lf 116556554731587) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11068532865973856010252) (lf 6346436652957855711262) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 9003002018649834291348) (lf 117660629778496) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3375377)) (node (node (lf 83417800140907063963435012) (lf 864785690750451728) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957911) (lf 6641602578033813061672) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369885) (lf 90169080578056) (lf 8389369885) (lf 8389369885)) (lf 3293511)) (node (node (lf 10330428896601853558792) (lf 756688305114120216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094009373) (lf 11543314476) (lf 4094009373) (lf 4094009373)) (node (lf 6912794663) (lf 101165136543766) (lf 6912794663) (lf 6912794663)) (lf 3506559))) (node (node (node (lf 1409359877) (lf 95668451147822) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 774704906136551452) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663115) (lf 12080218164) (lf 1663115) (lf 1663115)) (node (lf 1103514964915290292) (lf 9445624786226239815748) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 15944059559941) (lf 17047249022) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 6641611579735509680158) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415255) (lf 139646433230920) (lf 135804250415255) (lf 135804250415255)) (lf 3440925)) (node (node (lf 117110136348821) (lf 98964368424976) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 7822284270745919422504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695256) (lf 7969876220142187741192) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3440987)) (node (node (lf 972878684850667668) (lf 95667712540696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228309023) (lf 9371909854331165917228) (lf 4228309023) (lf 4228309023)) (node (lf 7449976939) (lf 1900648) (lf 7449976939) (lf 7449976939)) (lf 10939760656))) (node (node (node (lf 13221666949) (lf 12214362166) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335525) (lf 100066027552796) (lf 101716168335525) (lf 101716168335525)) (node (lf 1071978770662473870) (lf 864791192335286326) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1112522164304265398)) (node (node (lf 25840603766799) (lf 756690501989793808) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579221) (lf 7896026205547059920926) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106505241) (lf 139646433460300) (lf 48934106505241) (lf 48934106505241)) (lf 3260711)) (node (node (lf 84022336846697872777953286) (lf 139646433034256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719513) (lf 11275305000) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892515) (lf 140746884644876) (lf 1892515) (lf 1892515)) (lf 3228009)) (node (node (lf 1288081172555022350) (lf 7896071238244798824472) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1441187619047702584) (lf 7822239238048180518958) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 69826438324271) (lf 127556637229126) (lf 69826438324271) (lf 69826438324271)) (lf 89620399226904))) (node (node (node (lf 13355786375) (lf 13087244360) (lf 13355786375) (lf 13355786375)) (node (lf 3154468875) (lf 85770229088284) (lf 3154468875) (lf 3154468875)) (node (lf 102762974726248130400632900) (lf 1144014369366966326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2105473)) (node (node (lf 149534722326536) (lf 86866519113744) (lf 149534722326536) (lf 149534722326536)) (node (lf 9002839869819446395028) (lf 86867861667870) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 17046683772) (lf 1827037) (lf 1827037)) (lf 3391803)) (node (node (lf 118209782210711) (lf 6420169582758764707864) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414164371881738282) (lf 7084369473998944649260) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15638241445) (lf 9445705821332718682126) (lf 15638241445) (lf 15638241445)) (lf 3277175)) (node (node (lf 1351717) (lf 9371909843336049639448) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1144009971320029230) (lf 680003) (lf 680003)) (node (lf 140203773452463) (lf 134151425392676) (lf 140203773452463) (lf 140203773452463)) (lf 1144021518205829148)))) (node (node (node (node (lf 1597573) (lf 11543085091) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 756690504405811228) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 819754094670823476) (lf 57729259987013) (lf 57729259987013)) (node (lf 16309182643) (lf 140750642741316) (lf 16309182643) (lf 16309182643))) (node (node (lf 92369178402950) (lf 1144031966183538774) (lf 92369178402950) (lf 92369178402950)) (node (lf 1062944631225090188) (lf 756691603917439006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 47834326425623) (lf 105561438552128) (lf 47834326425623) (lf 47834326425623)) (lf 3522833)) (node (node (lf 117108257235091) (lf 94566321848336) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 94569274638376) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 91268592222216) (lf 6510338135) (lf 6510338135)) (lf 3293515)) (node (node (lf 84122774184073) (lf 756688308603781144) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 94564443062316) (lf 12953559213) (lf 12953559213)) (node (lf 16577847527) (lf 91270471270436) (lf 16577847527) (lf 16577847527)) (lf 107213658325008))) (node (node (node (lf 4630618117) (lf 819754099167117364) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 7895990175650529263644) (lf 1384489) (lf 1384489)) (node (lf 12249124504285601153036) (lf 117659824472116) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826975162455) (lf 8560262136579375169606) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 42333143932933) (lf 711652306021711888) (lf 42333143932933) (lf 42333143932933)) (node (lf 8781505959233624260750) (lf 7822203200455068467230) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 14227767372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359007)) (node (node (lf 7822230220957885309074) (lf 954863182198259728) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813337) (lf 954855485617012776) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585337444088922200) (lf 8560181037701221892104) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3440993)) (node (node (lf 1279055281468375052) (lf 810731500642664472) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8523341855) (lf 11543740460) (lf 8523341855) (lf 8523341855)) (node (lf 1071986469458493610) (lf 2015350) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 139646432993296))) (node (node (node (lf 1543577607) (lf 105564055797824) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402121) (lf 7896071240443822080028) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430150867) (lf 12214435894) (lf 14430150867) (lf 14430150867)) (lf 14020102025498287898684)) (node (node (lf 10671480971) (lf 864776894657298448) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 864777994706092062) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287234073) (lf 14228095060) (lf 53332287234073) (lf 53332287234073)) (lf 3375405)) (node (node (lf 100615582834835) (lf 139646433067024) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973658265) (lf 7822203208151649861676) (lf 101716973658265) (lf 101716973658265)) (node (lf 1990819) (lf 82472901722126) (lf 1990819) (lf 1990819)) (lf 3162479)) (node (node (lf 122056462221454) (lf 9371810764144247308312) (lf 122056462221454) (lf 122056462221454)) (node (lf 1441222253865320504) (lf 819750798014988334) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1648386740300103726) (lf 140751984918616) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 819740898585133084))) (node (node (node (lf 11208417415) (lf 622627) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 954848891231698972) (lf 11611234443) (lf 11611234443)) (node (lf 119311307530389) (lf 12885491776) (lf 119311307530389) (lf 119311307530389)) (lf 70926889394241)) (node (node (lf 12013707411) (lf 1144001175226662928) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 116558836432926) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827019) (lf 81372987424776) (lf 1827019) (lf 1827019)) (lf 3375425)) (node (node (lf 7896026202252887867526) (lf 702645111196188696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 819749696624312364) (lf 1564851) (lf 1564851)) (node (lf 16443547813) (lf 118757188632596) (lf 16443547813) (lf 16443547813)) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 10201563160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 95665833738286) (lf 1728707) (lf 1728707)) (node (lf 1958125) (lf 101166210285606) (lf 1958125) (lf 1958125)) (lf 954849988058832926)))) (node (node (node (node (lf 1597575) (lf 94566321848355) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 6641602571436743295004) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 864790090944610356) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727329300533) (lf 135254426697816) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5033287691) (lf 10939760736) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 9371702681051725103134) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 1144019866925105216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277079)) (node (node (lf 86321931657349) (lf 95662612267024) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418967) (lf 783718702461075496) (lf 135801968418967) (lf 135801968418967)) (node (lf 6376054815) (lf 107761266884616) (lf 6376054815) (lf 6376054815)) (lf 3375445)) (node (node (lf 119307280507017) (lf 94568200896536) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 7896161321232462676012) (lf 12684992669) (lf 12684992669)) (node (lf 15503777959) (lf 101166210285606) (lf 15503777959) (lf 15503777959)) (lf 105564055535632))) (node (node (node (lf 9463472261) (lf 12080021539) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 9371729701549977747484) (lf 31338833174537) (lf 31338833174537)) (node (lf 1958091) (lf 98964368785460) (lf 1958091) (lf 1958091)) (node (lf 140204310421687) (lf 9445831962804215513176) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 774704907278172292) (lf 819738698689216528) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282405043) (lf 9371729702649489375262) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061472918) (lf 14362001484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490079)) (node (node (lf 1237015) (lf 1144014369366392848) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 1144006672785145896) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892581) (lf 9445705818034183798792) (lf 1892581) (lf 1892581)) (lf 3539297)) (node (node (lf 10478164998020038557708) (lf 810731504132325400) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114341567) (lf 7084360467899201519662) (lf 17114341567) (lf 17114341567)) (node (lf 68726792429645) (lf 127555697705016) (lf 68726792429645) (lf 68726792429645)) (lf 810737553325326360))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 828755251310133384) (lf 9371810766343270563868) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430134419) (lf 963870382258569270) (lf 14430134419) (lf 14430134419)) (lf 14093889002892771967038)) (node (node (lf 11745222791) (lf 85770228695056) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740197) (lf 864777998195752990) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564376728) (lf 117656066457686) (lf 14564376728) (lf 14564376728)) (lf 3457327)) (node (node (lf 118208171548823) (lf 14362001424) (lf 118208171548823) (lf 118208171548823)) (node (lf 833265998702641304) (lf 783720901484331052) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 7047258181) (lf 118756785979406) (lf 7047258181) (lf 7047258181)) (lf 3285391)) (node (node (lf 303139) (lf 10201169944) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 7896071250339426730030) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1958119) (lf 140753863966836) (lf 1958119) (lf 1958119)) (lf 89620667432988))) (node (node (node (lf 40133315338247) (lf 10939760716) (lf 40133315338247) (lf 40133315338247)) (node (lf 8633859947400709554314) (lf 963856090486456348) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307415701) (lf 963875879145537600) (lf 119311307415701) (lf 119311307415701)) (lf 3260675)) (node (node (lf 1220629) (lf 92364077334544) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 963857189998084126) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321749) (lf 1114120) (lf 6510321749) (lf 6510321749)) (lf 3506497)) (node (node (lf 13745439023113) (lf 6420178589958019465240) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 864785691555921964) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 140747421515796) (lf 7986815079) (lf 7986815079)) (lf 3416479)) (node (node (lf 95119098552453) (lf 6346391615862070296604) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943859833552900) (lf 954858786836348974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941737) (lf 135251071254566) (lf 1941737) (lf 1941737)) (lf 13087522846)))) (node (node (node (node (lf 1335443) (lf 878307492130979886) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 774704902915325980) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 12080185396) (lf 57730333745161) (lf 57730333745161)) (node (lf 134705544077493) (lf 9002983986652628320312) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 909820592747806859) (lf 1597564) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11142112669538808283150) (lf 774706003769131038) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 122610110881991) (lf 14227767368) (lf 122610110881991) (lf 122610110881991)) (lf 3490073)) (node (node (lf 117108257235077) (lf 95665833492496) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 810740300225347624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038111) (lf 140746616209416) (lf 14967038111) (lf 14967038111)) (lf 3424599)) (node (node (lf 119309428007061) (lf 783709903146827800) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592303) (lf 9371900847131911159852) (lf 4362592303) (lf 4362592303)) (node (lf 13282128667113555558440) (lf 1507384) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 286736))) (node (node (node (lf 10000375941) (lf 864791194952532022) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 810733703155580956) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630351) (lf 864791189114060854) (lf 1630351) (lf 1630351)) (lf 135805189939383)) (node (node (lf 94568470126724) (lf 10200743952) (lf 94568470126724) (lf 94568470126724)) (node (lf 16308953267) (lf 98966650126366) (lf 16308953267) (lf 16308953267)) (node (lf 48934106603593) (lf 8322285644) (lf 48934106603593) (lf 48934106603593)) (lf 3227941)) (node (node (lf 30238650327059) (lf 1144019866924613648) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719541) (lf 963862687556223016) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876131) (lf 1146892) (lf 1876131) (lf 1876131)) (lf 3309923)) (node (node (lf 120958896808076) (lf 819738701508034584) (lf 120958896808076) (lf 120958896808076)) (node (lf 12819226783) (lf 810743598760230958) (lf 12819226783) (lf 12819226783)) (node (lf 13429720636300764741676) (lf 108864805060676) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 10200834072))) (node (node (node (lf 4765048839) (lf 1144021520621748288) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 1144000075715379228) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327403610181) (lf 100063880413238) (lf 64327403610181) (lf 64327403610181)) (lf 1153061708850118846)) (node (node (lf 1224988445433233416) (lf 783713199668314128) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 86869740683294) (lf 134702591025301) (lf 134702591025301)) (node (lf 761931) (lf 1144031961553010774) (lf 761931) (lf 761931)) (lf 3424565)) (node (node (lf 100615985488019) (lf 1015824) (lf 100615985488019) (lf 100615985488019)) (node (lf 499763) (lf 7896017206044386557996) (lf 499763) (lf 499763)) (node (lf 7852564549) (lf 118756785979406) (lf 7852564549) (lf 7852564549)) (lf 3277173)) (node (node (lf 1351843) (lf 116558433779736) (lf 1351843) (lf 1351843)) (node (lf 140750441906360) (lf 9371810776238875213870) (lf 140750441906360) (lf 140750441906360)) (node (lf 1958063) (lf 8560036937906308562980) (lf 1958063) (lf 1958063)) (lf 10469531676))) (node (node (node (lf 40134926082057) (lf 14227767331) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068316684945203691532) (lf 1144000075715575836) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8117540287063797563540) (lf 1144019866924712000) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3449251)) (node (node (lf 46731190542357) (lf 92367298560016) (lf 46731190542357) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 1144001175227203614) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369941) (lf 127552476479496) (lf 8389369941) (lf 8389369941)) (lf 3260741)) (node (node (lf 31337759285257) (lf 711652310450946072) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389140541) (lf 105564659515436) (lf 8389140541) (lf 8389140541)) (node (lf 7449927751) (lf 118757322850326) (lf 7449927751) (lf 7449927751)) (lf 3539325)) (node (node (lf 99517413499013) (lf 7822131141761518780444) (lf 99517413499013) (lf 99517413499013)) (node (lf 125357547602052) (lf 963865986091106350) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986913395) (lf 9445777892120896274470) (lf 7986913395) (lf 7986913395)) (lf 819747502097350696))))))
set_option maxRecDepth 524288 in
private def p29333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee473b46c98dda1b227b2c30506e93afe0f0831b1d7d3d8e0f0822d03993d8627884b8862307841888595044d1d8e0f087628e331cb43bb87188e0b0f842ab87049e9739fc1e34f1383b20a7410843f587c20fd2109c1d904253b7e03781e106363c4a2bcc57908051dc606880228ed7026c27947638b2a3d2a3b0c5eb1db111be23784f28ea30fac03884ad08151ce62e685350ea21dc439c47538b4e17343a987650ec618ca34cc5111dbd052e26489de800715f42d386330ec21dac3b886ed0e721a6429a800302953cde3b287528dcb0bf42498f371e8d1a5e3c186e506cd1a1634b87570d093d7e1db867107b53d7629281d29eb718143204f59833a3d5e01c80889d3b078474e4487831e0232241c48309d2121a7aac38f05153d4e28481ba9ea313c42574f4f87d2010c1ff476985ea1c1c3b486329e0f07647834f4d8b4e16fa18cc60d06e90c1e1838374862b0c5418c83748ed31ca43b4422b83c208aa783c5851e0d3d2e188822a8e9f06443a74f498d4a1ac27a3c1d90b0e084a7a2c4e50e4a1ddc25bc72d0a5112861e1852503a11276250849d09e512d625a84ed096d3d0e2688f41889e12ca382c46107e90c96175870486470c8c1b783249e7f00dc3244f3d8c420aec3124f3b82de002c0444f398016001c0b44f3782961b1c175c7570d2d0b9e175836b05cd3cd628883af1e671954798ce5303913a760398e9c9e5f055c28f84b29d4b046c284848096bb14842ed865c830b0f04752418182fe306c1c48b5c82ff0dfc1bc837b16c505c60b88d6d030236d20b8c17f030a35ba0b6c171002605b2796cdd71b260b446b94d7f83be01041014d698742144c26f46298c5235bc6da81791afd18a63148d6d02fa35a2314c18302f635f2312c6290a761892795c503015a3bac2dd82831e531dec369c75d0da53c9e30286229e4b033c011430d82be03c4174835486130c341848374845b0eec1df822c9e470ee418e4f2181da05aa78fc0ad14c507be0eb802d04fa07ba78ec0ed02613c6e09382e49e33026406d4f178a3613ca324c0990175191632285430c9103ce07984f29e1f044c7874f1583c23c4e2ca822c9e230ecc757476d86da0dc41ed46e38eda1b8a2c7c58f0cb6190a787c50903793c36146829504de02e2753c3bf1d4d3c2e04c80b888a311443084f0983c609bc0114f0785e6084a782c3b307a93c0e00a85509e03161c201c3e308051d7e3ab875e9dff0adc1ba4efd83c216442a84efb84da0a92233c4670ef21c6e3b6871a8eeb0e7c1e4467d8eea19f4396852a9df31aec381c76f0e053bde6c88da7046a365277ac1d703dd3bce03180888c0f181c2794ef184da027406d40bf8a4a0f0c33140bd817a002405f4e5f8776397a26fc4df0a553bbe28e863d0cc13bb61d3813903913b3e1cf8ece9dd70e242dd864e9dd30dfc27d850f1dcf14b426fc3cd08671ccc39a86f6885b10b426f84328bc30edc33143df892e0f7633f86b2826b109429085e10cc60dc42d7412f825e002c09a409187be0da41ee408f8122001c0474ee5808e0ff2771c43f09613b8604d80ba9dbf14b476ec6571db71e04395469d8eda1a7276cc3c10cc93b5e04e82a101b53b562c986050626191a769c2bf06e93b4615b831e9d9f0dfc1e64ecd9c8229940568a248e9f03b40b7440187d21002349c7710d2512a63b7874e887710d421d84a909e53b2e2b8804907fd1af63b886bc8e3f181432340ef81de0dd2357c71f0d5d3b260fb80229d8f10fc21e82aa8d071ae429686830e6d3b161b682aa9d673acc3574ec38b8a0aaa760c22d0b2216543324ebf8b2a08aa75ec1e104593aee07881689d7303b40b44eb781b20aaa75ac3971c7d3ace3c1872a9d6304940898022823f043c08f80229d5f09b41554e3f8a1238fa756ce990a593aae1a88e889d53354421f8da29d4f148c06c81d29d4b14842f586629d4707842cb822c9d430e441ed4e9f93e20d445a446ff82121bfc34ac7570d291d2e3b2874a8dfb1dc437e4e9d8b2e08aa74dc6a50e591b463bb86d09d333964396471f8f061dca33fc67f0e3d1c061c881be8d831c0439486c08dbf0e3c74046a78dbe1db43534e978dfa1dc43a24e9584da0a9a749c5370c853a46355877c9d1f02842d88e809d1b163c3214e8b80f233da744c38f07a93a1e1a883d49d0b0d34727435f86be0c0a741c1e303ca0dd2740c26d052139961ce8e649cff1bc4352c7770d491a3673683c88d031a043464e7d83ea0e4c14540f381e6074236ec7770db939ee1f683ef09e539e622584969cef0adc7394e7586fe0df452e4e7384da0e4c1ba4e718a0e06ca737c0f7031139b672c86f09cd70e54734c11903792f161cf839d1789399e1078d949ccb0acc1814e638a0e1932730c1210355397e0aa81d08d871dbc3614e5d8142038a37cc6830df11b5e3ae86d68dab1e0c36a4e5b81da008a72cc7770ee9395e3778e558f061aba729c7870d6f1cd435b47818f061e02728c34b1c9f0e341ea4e4d87260a32725c7810f061bba724c39f1c8f0df41e680a90dee06d4355c6810d55391605481b51c87038c344c6a50eee1a22720ce41172202ac4864e41815202c44a54e3f823606f21e8c5490a8207440ab81550c8d0f3e1e8835d079d38f627e837d036514c628983a1039114be29884db0a5d38ee199839d079d) (ReplayFast.packedGroup 6 0x390446a473d8e7a0422484c34b011d23de01e83fe91e3250446880b11211231e46388f7016223c2838c34f04ad16b62d68efc970b07fc1454a1d943a02ac5c2506f8e0e1d62836c51306c141ae1f58446a0d30e841e550678276071a832c0b10369418e10b834904bd41862648944a0bf0fbc1f584b0a0bb1b8c379505b89fa3f0a82cc16102ca008a82bc51109fa1ba282ac4b50972113c26c505384e60aaa828c07901cd413e1dd851f02ce0742826c50f0a22322a825c4fd206541261dd81550399411e28f8157039d411628f815703a1410e27e903320833a6c295503f89fa40cc81ece9b0a5940ee29780e30d1f1a3c39b503980fa039a1b0c1cb050f3acc2954281850e0d84140502789a2409a81bc7811caa0ebc80781cb0b8a40d606084469ec3146c7b084469e6b18ac09b8f34a0670e1c05481b495b314442898ad8a063085c154502f82320b9a816c56f04150ab628d8409088d0aa61568371055140ae08d8f52a0130e548044eeb89f219f47755029842e0c8a810c5dd2041404631e90109897307c1958c4aa04f046c23f5025842e408e7b682a6a0430f04331501f9c96195280ec6d5053d406e2ca8226a033099439142d58c320b5280bc45701e940561d98e86a0270e341a683d88ef301ac112446b88d61de2808c15d0641403e1d785190cad403628e85e0a017109c04f5009823206e27e8c0f71fa1401e10c821f06ad4016187806f1d71400e1c683d89d87030476142058ad60812800c20f053d3ffe10b82a68db70b5434b86da8ca316ec28186509ffb140c775471b89fe1932235c71b08d53fee10f8f229c6f189471b4ff98c6e18ec7fbc5c30b8215427fac3a30ca93dce1d88f729fe70e1430c864c9fe30d141ea4fef83ea0b827f6ce6d0c993fae346864c9fd3087418e4fe79cda193a7f2c6e30d653f8e2b683fe9fc316441134fdf8bba0f04153806b05553f7622980f49be708cc6f94fdb86a2020c0d44fd982320b927ebc1f505c53f561c78fb89fa7113c2584fd18c260b927e7c20f06013f361b782e49f9704841724fc980d6008a7e3c3af0caa394c0e54fc5814216c41484fc381fa06ca7e0c2e91f7f0dcc1464fbd86e20a327ddc12703793ee61d983da9f6f0ecc155446d88da13ca7dac6310ca91a6e7da842a830f1a6c0c34fb58e261aa2217c77b0e2610ba34dc6a50d35393e1d8833f1c9d080e02282029f6704dc31583209f63085c1524faf8ace08127d6c3b1068e0f627d5c0ad018e072c7d4c0e31f4f1a2c35a4fa58076081a72dc0691cb53e8e34b86cf05053e8602082069f3f147c0e94f9d80860ff22b8c571009210027c5c435093e12642794f7d853a3df22e8c2491f15173e1668f9c8a67173c29985d09f3b15840f84f9b856e0c827ccc06f1f15165e2cb82289f2f065c7794f9580660b2c0f84f93891210127c8c4e709653e3e1c98e809f1b054407a4f17889e3c5a1fac5631dea1b041fa4f8b8b1a159c7c4c22b0452082473b82069f0f15c41044f85871e0f541b882908b3715c410345578aae166a7c1c063032a021a7c0c52303a13dfe01e808a9efb15ec11d82109ef7255c4ac8f79897a254a7bbc02302be036a7bac4590c1a03d2237c47508dd3dce1a383d49ee30ec41eb46cd8da61b327adc52b0dd21cb279dc59504513a5e26289568df709d42a8459b8df63a5c2cd4f2b876e0f6a774c3b507b51cd61da87349d830ef41ba4e658d4a38f2722c11501e91e0e1c881bc8eef0ed40e6476f877607323b3c09b01711d9615c80f48ebb162c7ad47578a4a0752193c373064d1bf629181ce8b3f167c2ab80330e8a1bf41fa459f8aae167a3a0cf010e121b24108473f8a460f0c0e9473d8d2a001239dc16b02de0eec39ac52303a51cce2cb840a861b03b4186472980d23cea393c66f1dd11c961c38e448dcb017c372472387123caa0f6c1e11d81075e0eb81ec83e7075c0f941eb83ae07aa0f8c1d703e10fde1f083f68e0b0cac732421583b20852108c1d9042110161f184048df7106438246b98df61ae2356c6fb0d591a8637d86a08d1f1bec34746ed8e6a1cca34fc7350d3d09ae376826a8cf71bb433d46d98e521b6233cc7290cf11c1e39487068e271d7438946cb8eba1b2a345c75d0d151ba63bb86e88cef1ddc33b47118eee1c42375c7830dd51b863c186e0856b1d5c15a47158eae1d9a211c765084511363b7844c8dcf1dbc37346758ede19d229ac7410a691c3e39f85348e1b1cf429a470b8e7614d2272c72709c91bae39184e48dd31c94272444d8e2a1132211c70d08451b9e38584228db31c3c21143678dd60d9a366c6e906cd19de3738366856b1b6415a426b8d9a09aa002c677000919d633a80048cf319e4002467b8cf600127a3c05f1e8d08b60f0822c83df15740f74f0180be3c02772c3e91dc93a261d98e889daf01ac76b427783c609da114c1e10451089e0f082268417077c105420983be0822102c1df0409081e0ef8206844b078411243fd87d20ff2205c3eb08150b060f282c088b70fbc22d420383be080a731c38b1cc50ffe1f483fe87f70fa41fd4ebf80de3afa7b7c5210ec11d462c987509ddf0ef47774ea380e63a8a765c3e91d953db61b98371063d3dae22784ae9dab05340114295895a3b52147c28f06da0a52382c0330e093da60958019016d3d9e2b48f4e9cef)) (q (ReplayFast.packedGroup 6 0x99c62e42699cba4022133c37f079a464c53d80a784ce09a41b281db0b621bc472c86a50dde1b8413c837f0a0e398c0d9908120fa184c2ac80f7014e432c2df91810e920c0c7e7830100b603a440186748b53141c327426b8b5209ac3a685bea3270dfc1e6839314f6464637886ef1fa20ac434b518f86ca0a64180518d8756072a8b1c1d3008219223b8c0d70ee1453615c8e72a273141c1c591870365034e069914c9eeb0e5415c811101ea0b947ba84530c413b6615b839502323f5c170856f2272081c76c804122c5462e0f382e0a1b7031c1d590da9ebb42240aa8f5d045146266a987791b2d461e7488e62a30b1b4c3545183a19229128c0cb41066231728bfcfcf06ca0a7a8beca4520fa31328bdca3120fa2faa8bcc1ff1e150d7e88c8b5d0c56300c62e89e915f604e41af90d4a2ef3c640038648a2eb08042a8517387260ef415b81191fae0dd417081f504020a240e085090c42150c31b831f064201bc11451718a4a397a80ec39f1d9e099480e86eea2df1304666516d98062ea453d85071c9145ae37c8ecea2d3188417251678222048c0114f89a17a3e228b2c62105cd458e27381c0a2b72ea41bf8c5d14f60e748ad5109872a0464867900903a641148b0864900820b8417382bb22123cf28b0ce951ce6165415d8646a2bf317419989e8a2bb0dcc153515ba192456673f83cca2af055439951559cae0f328a9c2e70b36120a78dc3951e3545461cf83a11561453e07b8e7114f53d76035875683db07b40358f5c8df70dcc1b686faa29b0334011506b87da41aa34fc69f0ded298e281850714c5452e1e080d91d5d452621285ae9f1309b41c98e9505563e3c14681e1013201ac0fa81ff1f1239cc2a291478572008a8a2c3931ce63a0c15d8550a2870a7c17b81c4a2830e2428390c91d22193a89fc0a1038144de1bf913507961bbc3788e551cb2193c26d8507226e2912871c63b21c51a0634086f6a25b0a9c89682aaa27b1bc43689132a277432453d5139878218ec31b86faa25706f489581be8df73a0c37d8374a26f25bc7768a02a26b0e841ce8ac8a267300c5d48cbd04ca430a88cc39f223144c65d490d3197944be0358762a25b01ac115512b807e02ea894c1bf037a00fc32451279cfe0f3a511ce590d4a3ff483e8a22a24b44846a851238bb614841de8ff90cc944865948bd918861de4733511f8a0632f288ec06b04b5446e7788f191cf944661ce8bcaa22f0f04757511585760dd2889c0c70395444657d8c5d19aa443e0a281c4a21b300c0638afaa21714ec884c5370c8d0a4e14982e8a20f0dd474182710aa143a61c990e8a20b2d04881c07913d144067208eeca1ff0e4c1e0826d051a0b5c73950fd9cae0f1a87dc01902dd43e63058550a1ef030409b81cca1eb01843ab50f38142039a878ccf71b2a43be0328224a1db199c0c250eb813a09da874c28d21cf0b5c1ba475f8a4a0f0c332461b8c361d7c38650e5824e0702254c4a90a65438e31b8550a163142485850c38b76430a870c39d0d19437e37c83caa1bb0c4c0e850db8a2e072a86cc3a10395435e06081d2a1ab031c09c81c4a1a70dfc7fe87230efe0d8c37c83cca1a30e7c1ce8c071cee3182867c3951f7543360a285170391432e1c981f5210a0ba2864c5072065431e19e83cea18b07f42a8429386e60a4a861c0ad0505174e2e985d70aa143061ca81bca17f07d413050bd87260804833c26d05193eae2ea85d90aa13e661d58faa849309247cc4e798ada0fea201c50f1cf1014e0298402a0230ef48085027889e409a7ecc51720cd3f1e28c8fc69faf0e547ec4fc387063f0a7bec3931fad01460288f7c87eb00d41fa444d87ce113215ac1dd056909ae0ed826a88470f9421146d987ca1b62373c3e50dcd42ee1c39064a15b14648564fb587523ed2840c38b210140160338a0e9fe713fc7f9419183224012328c3890ca13eee2848fbaa1470e4471f47338a46428a2cdc0490b3501ce0398732a16f0ebc72a8781216d42e61da9044a16f146485681c90c5604dc25950b589f214b2832c50520c942ce2828f4b20c93d9e7658f67051542c60de81bf01323ac2857c125038142b61d786549fa30e2c28386a51cb206cc7e88e62a15713fc07f838b03653c8e10b8f229f6b14547da50a986f60f1a853c5012065429628c8e550f02072417a8654a0fb141483e50a3877e03640ea50a18cda1444295509fa136154415d8e72a13b0ae47e4509b8436176474a45e18ce2178284cc1390a61425e28784fd0a551dbe0b3876e87bf0f7c0e4509586620f3a849c1cb1f4e039239ec3951c7d024e049802b0e79424628b813b0391423e262852e86bf395437786b30dc60ccc1af83c6a11b14ac76dcedb0ca939e625e8e789f630ee47d846618a4a0f0c330508b886614b2844c15507760c72843c5db017d42161b9836b03ea0a327e4c2a7055602647e4508387263efc17150818a0e06d283fc06b1e2941f605581b48cbf0f042ee865e8eaf0f0c3ab42ef86ca0e7417783c6a0f70e7413283c706ce0bbe177829e845b08b40e85079894619123a0c05f0e8141de01a85631de93c0e00b8f028e83161c3a04f958ac63e52046c03701192c2e020828c880710442014a0f806e022a463c8c7161602a450750758a32072a839c5070716193a720ce570795165e03985969283) (ReplayFast.packedGroup 6 0xf0409a8f6e814f338c04a837f06520d0c88c83c70de21a9451880a722f62bec0e2c0c71aa1029e518837f06520d0c88c834f078e1bbc72a80c10ef22bec0e280a71b2a0bf462e40a798ba0dfc88c83c70dde1d8c3788e5906fe44643778e551006193c5898a111522029c72e4ed580c201a40d24a318a420ca41a1834f0786074c88c80c114623172761c19903a128c62ed875f0c560dfc1e386ef16821d8e8ba8c02826b1d8c74a4095812a04d43359130826b04d451880952261329e1b7837321392fae8568fb303912e3e0f29146812b04d404a866b1463199c0c28ce294470dfc53f8b4518c20cc43ec839d1e951f6683e8cc0817f177405f4663a01e3b0c83a422982ae1cca04ac13504520e8c14b80951cee0dfc1d183cd0de2396453d8119171e194c331432184da0aac7c480c10b620c8226dce590d4a141c840864f014216c47c742f78bd6452a114c13504da0bdc1148ca702323304281837f09b643441e644db87261bc437a8e590d16193c5c785b1168a0a4403e90f284530f042ee8e771f1216c426d91350451136e2ee83c10a4a44243af42298bba445c060837f079a1bbc3788e551cb208a4190cfcf0c9d0bde09a82f714fe0a5c04a83a1073a2bfc8ab8c60812b0dfc04a42f7826a0dfc73b82f706421df41ce86ab22f90c862ee83c11d2a0784136839306fe0bdc3be877f0d561be41e5918103ea39f414680a10b82170c84087d9213d0bde2ee83c11d2a445c1368f6f0b2a44b45c78e7d023a3c2a114c5dd07821d7c8229160826b04d417b82291daa136c5f5837f07460f343788e590da21bbc72a82b71eba0c841ca81191fae40741708613153e079c326826504fe13d489f432187460dfc1e686ef1caa3d7437886a521ae0dfc1d183cd0dde1e0415b83bb2112055410683210c56195428681d50182288a26dcbad21a63302114c2f7056e04d41148fd70c263b541bf84db07460f343788e590c9a280e27a8e6a89b70dfc6038cc11d9e140c7f64229826a0dfc1148c07146219ac1d18095812a0f32114c2f7026a3b5411442ef84e20dd2114c39f07260adc1bf83cd0dde1bc472a87811cb23f4453f822905de280a114c2b7077642240aa83210c56165432a850d09b6075432680d50c263df411442f7826a3b5417b4e5d9caa1b548a1869685ef397417b8beb96a6434c5f542f7a23239741bf83cd0de2396409a8f25203a0bdc063911085ef44641bf83cd0dde395417b907522232a7c83dd0d315cd0bde1bf83cd0dde39546308bad05ee2bfa80ec395201239a427384f50c9a184c7eb902f06de458a7aec51922253c968b68e5d826a397476ac66b19c51a0634080e49cbb300c1bf8ecf0de2396479281191cb9280e83a8a0284d7054c76a40958a0e0e4c13c86f123221a9472c908120fa398c32780950ab209aa792c37f1d9e1bc4352914f1d9e1bc472c837f1cbb2e3c72e4ea580c2022a72ec1350cc52e3e1c981f522fd198e33991811b790bde0e2826505ee4072133c26714610bbe50180c7146104d62ed813505de45c488683bd056e40448b88b8f22a20adc7eb8119072a0b842b783bd06fe148433286630c6e199c31083cd0a121bd40e08ba18d1639725c7d15106fe2e841e686f1171e1a948c94ba18cce1d325c7c6ef0de239543528ba094470dfc80e8ecf0de2288c5c742ef826a0adc80882ef22e60ef415b8c0322a20e4c1bf85210cc6199c1e686ef0de239547e8826685df0e4c1de82b70ebe0554741863b0c6e1d5c7ae81f51efa0b84086811d02420a6429e8620826b04d4792910d026a3a9462e911906fe0bbc83d91108d9f010405d42efa0f644641bf83cd0cce0f1c08c839523022ea4601852104ca198c1b78fd705c218140f381fd0c4214240e080a104fe1b3c36a82ef0d2d41ee1bf913c9d4b317409a8ea516a628c428387249d4b3a9483d4ba1a1ae099c86d90c9174141ee1bf8ba914f6432435186ab0daa41ea752c37f1d4a29ea17bc2f70d2d435e54f90c914053c9629283c321ae3c928c9cb53219228c28c1d18316dd3c9688c837f017e199c1e686f50d1609a405f866722d90c060a68fdc85330354792413586024434601837f060204d414c91192223464c1e64299a2320dfc37786f11caa39648c982991f9e1934309911085331bbc72a91930de2396488c837f10060a64327864d210707d42d886132105464e3338b5ca2231bbc72a8fd706de199428e91108533460488c91891b722d7414c8667232545fe17082e7210a184c2d8864aa2eb1b8436a820f066245fa88dc1f504b11d36290866284cf280c86d8a72826b0c041c9911906fe099c6018c5d221a1d3408c81350d6a395435b868b0dae1bbc17783c706ce460413181f51cba0a2a09ac89511220e4c88885210c7218d43318ff706de04d48ba82e08e9b0c04886911906fe29ec3a68ea5078e46040fa8d512236018412b4ea58de21a9483e8cbc84cf0c0433382671805298e268844f1d49099e886911906fe0f343788e590dde3954315826702323f3c327864d0b62184c865918114c631727e7c4db0a06072c5734a638dde1b847eb82b11f9e2d02133d11906fe0f343788e590dde395431582671007136c28381cb14051d3683f8d50860314941e1875f017e199c0e980c1180644641bf83cd0dea1a2c3788e590c5609a453182678c9e))) (q (q (ReplayFast.packedGroup 6 0xa3412c85f5012127b613383b507620e6c670839313da2f2c5908ac918c2031c28c8f5d0d621ad4352868b1f92424c08c81b91b3e3654050823701bd424e590839b137e01e48494fc9948a0e2c8be4e8b9fee45242a849ed9682399c60144db8bd60aba133d0e509b643d487f81e104ce09b41c9914b22e615142c8914d1f920a2c4bfc2db0371136e8a190f506960d3487f826704da33841c983db0cce45cc2ca859104463c445c280c11ede2d04745897f09b627b28b9c26721ea0cfc1a5826d0bbe44b28a1cea704cd2e161c9808d1709136e1d790750d62136c53d510d8bd63dbc2ca912ca1ff099c2ef8e9498bf0ebc62f44db8716136a5c2cb85010d43d674482669a9f0adc18e4267806243fc1338c8d069a0d2c19f82250ef201bc7298c5d13d2443457d81391a9d357603190f484cf00c41338c8c99e3300c886820f06be01846ae4a2380f20d7c031806103990d7e1078d0e84cf43fc1af8cf1067e0d2c1a6914314462f2c4d282671561288e8c080611aa2288c0638e671591450e031806922f533c61c983db067e0d2c1a6917f228645cc78c808d22ea2c4c5e589a5156201e409c8cf0a2870d341a5833f22fe07fc0439143230345b44c58b2104ce2a428bfcf3902d2021c00c80db22f7450c8bad16d144635421afc35f0a46458a8b9c5f9051d45b67338e8b137d458e0e8806903a5452e1c98123016a06e289bc087011a00e40dc435fa26e43fc1a5834d011e365467b8d9104660d7c4c55137a1fe0d2c1a681ff010e44dc8a151459b2a354414e8daaa2872c4c74589a4a26f43fc1a5834d03fe021c19f8cf71682399c03c89be9ac70a640e64ced89ce13ac223458d841a089c80d82250ef216340378d63221a33b26b1cb211446353c8c482f51ac5358631082e299db33b48c482431ac1444e03181688b17162c3324ef19de23c6414850ff80620e4c1ea8c8c9a2b00dc044430d861a3452876c06101163cc600480da9b37145c1d78fb5028a3cc267accf5047208dc67f4cf59b36090c67a41878716061c73850d18a46074486881d2a1d30e4c0ff812305c143960188c8ca1ab01ec63650cb806e0a2a85ec3b707b13fe60348ef098bf09b41528e950182171462f90749fd3199c1ec4f83801605ba75bc2ab054a164472ec0650455394e112877900de07326afc3b51ca134366a58d1b01ba357a66bc26104b2019478a4c5f9ca6403a598c1631fd100c61e2803093d73ce47c1476384da1d8a2e1c5c321791f660478cf68ec70efc75b4755816a0a2a394c1390605133609b81d08063025401889e9219e136465284cd1b491c7e65284cd899a333235fc50921c9180628d83bd0c7a453a2e0c5191dd916f61888fe11d4608943bc85a180de3d822aed01b1d46089403784b486bf01ec598430d9a1a08d469c4295873a0ccc1e54267827235ea053c6731b6100c60188267014e3382133c0310ca619ca018c03119c643b43338095210e04d672e835e806300c41338329079e1bc4352813519ca29fc1bf87d8826b09b41e085dd21fe04d484d82ab0b86170473e9145001e3c2a133c031012a39dc89f41eb8a4a0f0c0f641d793d6301457e90d518bd03b615c80ed05c1016e1b982e8806302541c991430dde1bc472a86d50d4a396402d81f51b6219cc01891510a42176c0f583290682075c1b8828d0b6244dc88989eb180a435457e41d786820ca46d581f51b2208bc13c82c30cca18ac13390e91b5209bc2d382950aba184c0eb86bf0e9616fc2de8503056b0dfc3264295a1e6432c01f80b884cf45442d891370ec6444a0f5d1511b3e457c15b83bd1efa1994309863d19ad00c60fa8d91045e0e4c13c82c30a4a0f0c0e881d300d2099c1a081ed1b2a176c3af8dab0b020ad414a82df1b4635ac02f803103d61aec381840509121ca438f85a104b50ad66c88dad061a15840b781d709121aec38184ad1b46017c2024267878614940e980c11b3e457c60182b7073e0dd4131829f041a03ae2fd825880b702548a186ef1caa0e4c1619147229645446cf835905da0adc67183bd0a42176c74183751b561994131826f0c7a0c44189826719ae36546bd837d0b02016c34b80eb0c020ad43638755042a172c14e85a71aa236a406d80171ff1458631e866499af1bc472c86ef1caa099c73189eb19ae424457e514b812a452c1ac8ce322b70eec29281d10626453e2ed8664a29702546cf914793d20cf45a0514398063b3c670513fa2be367a54fca9f1eba2d4a75bc5df1d6d44f614c81d2a22729141be917ca223146c03951098c56171432c50f383ea0a3a868c14d0531427e13a9148a13b456483e501d815234fa7e7cf6f225a16541534fb383f60b827c4c1fb05cd079e0f382e28bcf0f042f382a70b2a1d7a792d10d1aa104d613681349cbb0ef43a6c5db0e9928c608e82e08ec71b8453e8c0515fa0df48c78321818e397204ac09519c109a61be907c812b02543298673014f19ac6d84095812a0d0c1a7832906fe029c3338ca518ba338c5a0839d078e1bd43458803030a421c88640a7812a029c898834306520dfc1348ea70bbe44d41e586ef0de2395472c8ce307820c82134cce306520f3c37a868b0ec644341344a239626031c548480380fa03923b1c5210786074c0608268814f02541a1915b012a0d0c1a780a704da288c09ac5df1fbe) (ReplayFast.packedGroup 6 0x2364d28cf7148a023480e49eb869a0d2c57d8b4113d204e403c8d7b13d633da794cffb1e5244fc646507ba20a33e2779cf391de53fee79491029fdb0f041ea4fb39d7206f27d3c3cb1cae17027d0c6731b793ca60168f05871a3c12325c137038d09ee13d864a9e4b03646784f1f8222405a2a4c5c501820aa22a0c5490a82191a729c5950c8d0a8e32d82a29a2309cc8054ce583c607841534bf3843e3fec03482a885f31dc417c4beb88ae05a2558c4251e2d26561ca86bf024e2eaa17fcfe505fd1c8e1708b53040d17a610d82a885470a8c18f43218f020c842e2900e86430e9c72a878120ea075c060869704c60aaa17dc16302be008a17cc2a920a6087c01141d78752146485682fb039104d68a182aa805b04d4016805386820d0c391402d826a075c17c8395156206e409182db05be433c19085e905861c8c69f8dad1b2208bc2b0802d180607c435d87030bb636ac4ca8cf701ba3aa42bf80531dca36824cac24b153e265217cc03115620be2590c4eb084e44aa558c031156233dc0eb83210bd22c843338ce1006244c486a4b21a10e45dc7924ab183ae2ac439f8f24956300dc19085e9153f018404449958bb64512391d1050fb10c861c68f5f03ad0be61908d3e83af075c1c68a2283af288c0eb8031026a0d341a582f9076a1c8c2739163044a265403a8a9e932b04d41a6834b0fb11c8e69f81bf0fb22654054896f00f22842190ce5317510be6018872317e62ea20ebc0a103ae0be451184e71a2204d41a583b50642458c1128a9fa1ea2d0217cc2f91447029c4dfcd4919c102360468037002202da17cc0a103ae0be4860812302220ed47418bea932b265403c8b0c934b26fc03c8b2085f300c409a80a103ae34441a582f886433e04031808c85f3288c5d441d7806204d419487230bd2075c17c915115622a7a17ccbd916fa323c6218c9115a645f4132838905f1075e6729151153e0dec85486ef1caa26940eb8265064219ac57f4ce59a92323a2f4c135012a0d3c2f44723806204d41a6834b18062ea44f4826519ca0e243914e5381523c7a6aecd5d01113526671866b1919288e1da8c0314f627a462e8b411ca602a403c820f144635240468d0e9a27181474986209a2304d41a69102980b0e540918fb297d7148c73d913c97970dec1e6486d8d661a740c4460785ca2d4c303862090d321a44368022975b0ed41ea4bab96a63e841704ae78be6111a17cc0c71eba3f1c35886b50cee1b5c17c829e956345441bd83cd0dde39540eb90d3134a09941908ae6934b2ac460389a50b822f2a0f3c519075e079a391cfa715f504d609a866700622ea46708c0304ca1c8c65e41e79caa1e045f5413583ce421c09a4b5385c215bc17241358122079c5a9809502692e6631584b88e37109c22341e799c602440f3871b16a602546898ce10a462cc41ca866b1b7a457c44a82b707760b940e98e8302220a625a9c09119192cc61ca812305ce01040dc471b99c6300c689803101222cc467090cf0c260e24646866b23121bc46668e590e352cc63098b7d17562eb4335837f1d9e1bc472c864d09fe433c5cc4afd87762cc20f3c0310122300c6888a9f03ce2bf45698aff0cd641ea0f3cb53006202446018d11153e344c1ca8ce10712079c5f9c0ad1979079e13281e70d623d7467141e78da2079c33b4b53806202443098d13219e2d4c6888a9f04ca3ca46704a9f96fa2eac5d6837f2312395c54f4b5397b230145a98c0717e60dec335918909fe3fb2862ce551fb13c6e0938f1b05ce0aec862519584b209840328ebc9f4f031c688832116821a1c03c80de99cb344457e8ce516863d7406380791f4d3ca67948cbc9f4f3e9c06f5185a30a0a0a8c9c5db0bc146463339086a31f083418f4f89823a3e228c4c3a30cd60f328c3c06902d144961db912483cf0ac40f3827ea02719c480951819cda0f3286ad0d5139144ce7368e62a1870ed40e94d139a2629ea794c3890ca23ca48614d139a2600c4670838721921aa43699132a2ff18f47cd517d874a0eb4630517b8a46397a190ce5506423d746305175876e1d328b9c5950c8545b68c390c89a2700c45d44d1187560eb457f4d05a1d60dd211fcd111a0a08fc6895149871a19c41ec51258ce21d32890c6a3075a39547ae4df38d5202a413286d304fd33d667a8cf91b2e08ec6db458b8b12162a6f2ce7f07950f7e28b83de8dfb3c640038f0a8bd3310c5948bd92242449473380c7044a2b4c0a9c1530df915c62b88de51be634722b8c571047609046ed4223a01617a40118223055d451e03080650549450e2f4822b0549440e04a8c8c82b305647fd50ffa28e323287accf722da01e44d24d079a3e37e41198de88ae3341c11a8d0e880310042b8804305151d561c981ff0ea943c61c981ff219543961da83d89e6714641d782b7063e353c2c6c62b026e3cca133c0c7180500c601882670b1a0ecc64644ef89de424e059809e9f930e2c83e4cf18bbe0aa22c6c03104ce16341db8c8c970b0a6437e49ed871639c22c6c031191a099c1d8858d069a0d2c5a089ed041a440c87849ed84ce0ec42c6834d18060d2c5a0916d0b1a0d341a58267076a0ec45a0837100ea2e146788c5c8b1b099c1b883930b1a07d414685f90121163613383b113da0ed4877858c959304640d149ed84ce0dc41c989ed03ea)) (q (ReplayFast.packedGroup 6 0x43ac88a86470b163bdc3a8cb0f1676434c5a346f38eae0bec2138751088d1b8e1ca8123180a2d4c17289950c410c0e00890fa811b0c0c1ca83c31d06176c3af86710a42199c39f8ea703a2458c06786f30dc63ddc15b86370626048c5a9808d0bc91b8e33386f3072a267476f91cd239e129c2fd905902461b8c0dc8329066a3cfc020825716551bce42e881f1016213480c87988dc70e5409181b91e7e010412d835902e233e2181c5db0ebe0f0c1ca86710a4245ec7538e3f208a40241e8873f20fe442c79f8649008243ac88a91d10c8d09de1ca83c30e7e033c29081d1026e176c3af8ea71dbe433c3158e830cce055c80483d123aa442c0508f3f04ee010488a83750c8e1884158858b16620ca41a78303125a24d4489890506fe0e7c2dd82651f450c0e1ce83030dc61bcc1e4857106f60dfc58851d582ae43448e9c54d0a8a191a8e8c6210b162cc41a78571165526764c9899d139a22e480c89c4a39f0e540b78a31022206e28e6cbc3188e24ac61f901916cd0236867854b0a7202347bb4aff87460e8457f50e387620f6a2d4c38b0d4a396484085a90142438a6bfc2b32345080e6bf820303710c161ba830505493cae1c88f2a8d9b0e4436651cb82360702359c3a70d6515be2b78622a04f142481351c98a1206fa85ec39121793c0e8cd8f030aa1471e0308f31011147161788d8c9afb365c17e8d7ca30f46e48c351c38a1211fa8e0c0b5022e06e28dbc3551b790c5e18b91b69f0f0e747c351bf9a7e33dc06e8d50a37b0edc88251bb80fa46928dcc0190026036a87cce7b21f213ca781cf03003a036a8dbc0f1058146d61a781fb010a095a160c60d058146ce1598c91874e3242877c0d7055140b611290ef00de068a801c14f205913361bf832b1fe639b43ba42c78a461332162c34b200506de16282c7036d3fee1c783b31ff546c619b8c8ca15f14241cb80b5215d46be1da8f809ebb0eb47ae4a6b81fa29aa8d6c29d1bf146ae28d90b682cf059c39951a986f20f328d3c37f0c9d469668d8d1d08263462394c5091e2d054e14c815300451ace35986e30e5131861d383af18c1468e13283810ced3ba61c88ee88e530acc1978728a34314dc2b59194a33f0d44048458d8772085c1d785191e46163418f518f8d621ad433b86d70562463c14f5089842e0d248444f8786563e1a8cec1f904b1466e00d801501b546661978302a1c716c414745e58a42154487185e50cc91a9e01f812a85ab0e0c28086a705a9183e30784570581465e3338fd4a20732348818c5c9f4f0ebc7d35183857e0c7a8bec2170772317a169c2b305a5458610b83b91d29116622c8610a27b44f432b4ad395a631728afc019001602e28aec0190171198e72a87810cc53fc61d88ff0a13b0df484e4a6b820229aa8a8c5011d223fca89ec38b2279450e19c8de51f8544fe0fb808504c144f63c2878921bf39c486f513b83be078412c5131806e02e2743c3b51d0d44161c783daa2070cac61a50ff873a0e8c63050f58c7a3dba1b2c25906ca097a86bc6050c8543561de9160a0eb0ec4366c34507ad0b1e16582c70d9a09fa162c38105890a8e10b8fb105520dcc1515023875e14641d98217068a41d481186b70cce1e1c1eb836b06da0c7c88482a6a19b0ef483d50238772085c1a290750d6e1e1c856900f0c5617148115075868a0ebc28c80310392030409b9029a0ea3ec232dc1c7026e40a4791865b22b942968928c8ca0f7199c3a6507586e63c8a7b4c03f1ed139c61c58e70a05b0af479142c58d461aa434b86d3058919ee0608fb086cb00ec81642c586ca0b1413f410381f6040c33d505d9caa00c27fdc26d1cfe1e143588662830f03f40c34fe582ba146c7a14e718d4a396473882cf1cc53e1e7c3870485ab041416a4f87a0ba0f1a280c3830a0204140d94f838e663afc7924f338de23ca61ce83ca9cff0e2c28386a51cb239fa331c3af0cc53c8601c812a9d1f09b47474ed9874e4332747d10d0bd63a5273fd0811d1e193a710c6a5036535260248f8699e300e4009812a9923051428b83031fca0722636c3b307ad310e0058013010d2fce1f783e908f92eae020803f05c12dbe62e8b2999c62b4e3188cd4948b3d2485d4a3193d63e0c05d428386f60a0a511c2e5008a0b8a4f5c011000e02ea428c6451c410be600e800f016d09d60fd8a3082d714641d781c8812b0ebc8524031875e41d2016c02d1d4e00c2046c6211661014e391803b05c100c6670808d00a627ac016808d07720adc01880950bba0be410b8f23063e0a9c6728bf30c7a0db413a816b1e4200845a990e285f3023c87f907a812b27ac511403193d600b404683b9056e0254428884f15a629142ee8031042e3c8c18f82a7029e18dc31d836d04ea0be42a8811d16a500c604a8a4518da00b42ee885100622df45948ed914a202a486486a90d1640e2522c095005a0ee415b8031192229145288395134a085c6a48f32948b0254648803116fa00b41dc82b721921a8c4df81e693d7393c04649a582322eac804408d934a433c04684d91b4a1c7e38f89e8811b023488149a5811a3ca41948031134a2dbc62189eb23052696794808d065200c45d489a515a6435c4f5d1351cfe42a24d2cc8d074e42a437886a522750236794834b069a0e340168031175227ac4d28cf7011a44dc032806119e1) (ReplayFast.packedGroup 6 0x24b404683950ce2194c33382df0232402473484eb088e17ec5678ea3133a452c1fe8e6d200a2cf45888b4d8356068c25284d2967b43ec59e852d0a262d32588c52f162239ce8a28bda9cdb0d3c88d4b4da28a35ac6d08461155d2cf63cc8b118e6e1be419483ce933b176c1ca892d00120b7c08c85211cd213ac2238acf0bf617e4658808d0ce2199c5888b170d9e43ec4ce85130742031c59e4acf85522b3c1a78e9c962314841ca8e6909d6111c80480a1023232c4329852f0e621cdc34586f90de60d3c5678ea3162201d43cc914501ce2452379ce9d05521bcc8a28da9169a2f742dd8bd2959f0f047b78acf05552cf629687370df23b9c5e58b3c933b2ba45808aa1133a434c1ce88e296af1bb42964b17a0c2254a547ca8f1513144c29648ff879e23fc5448d6906fe41c458b48ff9d9e41c447f80c71529236e54588da967b0dfc5ab4b11872a098412f81fb1d46111c2758ee103811bce1e7910d074235a45e5837f20e22c4216fc5db001232c4496808d0ce2194c333915b20be2f0c28986f3222e452c2fc85fb0a5a23cc1fe872b1caa14c409b82df167a07d484291951efa35862a185370c412cf6479905f097615743cc42dfa2961484835839506b207d4842828d06e2078c13886650c7218d42a8857305be430427484eb01ea0ab4784481f83be07946b047999aa236ac8a28d951b3e14cc02b85810eb61b24108833104291bce5e185130a42176c658906b072a2c8429688f30e6e0ab437c83cf0652207c1e08f6f19ca414c155863522ce0dcc3794009801232c4060892d011a19c43338b3c80130024496808d0f3212ec736811920123b547398f189cdb1e6465880c1011a199c3028bc28f3332c4004892d011a19c43338799201239b4739c3c11d1e39cc2e181f51e7939b60608f1900c201ac73688028f3300248a5892d011a0e542ed8521211e0f047b78e8f1ce645341368ce501ae426c3b891151d761e64323508f99620024060892d011a0e5433886670bf217ec8e388031de207d488e5071a12a318a7bac37f23020ad279ecf3d069e40ba5e1c98109962bba567c37301d9200e29787310e6e1a2c37c8a8b1eea200a545cbc320d9200e4728a8b10062b3a7bac361079e43ac5448ecf15293b5e57a84bd15dd036e1cf80da9cdb07d48384bc386c20eac1d38bc29ac3153c29f8d60801300241e0839b018224b404686710cce2aaa5c4cb89099e2662555ccb1155643ec302899c955741b429788db0e6e1be45e58aa0933b2a845478e6d1795236e8e68f751555002600480c1011a1b3e33886670bf232c487d860515d22a846d485bb1601181628983a1133900262ed85210cca0e54741916901ae0344004854d0c09002629085db125a0e54741866522d2034465880c1011a19c433385fb1b4a136426981192012129c05d803703460104004834f1dae423c77b836111b5181615d860522ce0ba436781b8a2d302348bb900922b713646d2510da1d6236a87dcc81099231ba547cae9150f2a847fe8b0091b72a3c46d8a8721a62a52875c3311595423e847906d074e24ac5b3805b187d423e54d88e500b62b4282fc9cb09963202544ca8906622aa27d1c3ab20d93dde7fe88ec9eeb0e948368ad711ca2b4480c8a9a81b70e74554405b815a40ea004c5db0a421994004800f000e036c153910d0b2a0d3c0fd808500b60982798d061121532c627d84f909ee32c278fc5130a1e2bd259ecad50a2631141d3899d8d06072a4cac4bd190124b61ca8fbb0a42176c30083bd0cca24b44bfc4d511e63692496c2b7072a04641a180ec91e709dc0f646e3800e3cc21b0c51307420d82046c3951f76023229cc4f1088d0236046873e86270cf419988f283db279426189d081db0b9430286f2811b0234189853903da14841e185db0ebe0e54741897f01aa1b8c076829902de0fac25385fb10ca1e943e28d5d00f64692076c39505720444076884d86ea0a240dc46e38dc624b43ccc4d920bd1b8e8858f7523a60a620f6c5210786176c3af83951d0625fc29083c305ee07b4338835903ea1e6229cc313011a0e541e18e830bb61d7c2908601056e397c31b863b0a720dd417780d50dc613548ad86f302223c241f5853d0c4217ec7be8d5d10ca201c8dd87a48de72d4c8b446e3872a049c35f8509051239ec174861f0aa11096376852e8627452c0464277898a132c664408d9d4e02341ca83c31d06176c3af85210cce09dc15b8375062614e486e84248a73176c3af852120d61bca212c0cf21d6152c29c829905f63dd2189c2b70bb61d7c31b85211cbe1804371832906820c4c3ab80c1109a10942d7891d073e0f2c3788e59101510961e786f70dda1a048478079167909de046839507863a0c2ed875f0a42199c13b8329103e10944bfd1d503a1207e426833316e2318c5e689332032313a13bc5210786074c13b8649103e367a426c84d117d207e8048521078607b43388359103e1e666ae8798925b0a6415c8f1e909b275c4cb90d313dd207e1ca897e8b5f0dec1bf890e84ef09dc6cf4425872a38fc82290091662442c79e8baa80b7176c2d185f50aa21884212805b0b5d1a0634083ce9017257c4a58ffd121909de0918521078607b41ca867103723cfc020827706b21e662fd825a84ef14841e181ed011a176c3af83950cce41141e88277069e)))) (q (q (q (ReplayFast.packedGroup 6 0x461c391812d037e13a4094c4b102510fee76583fb1dca15b41734b8980122e241a5867297131364554833f12fe17ec21f8b5309b2090a5a9c51b00d644bc2de84af096a03645f54ae58a223baa4a1d061050e250a555c66507f92aa60048672951713ec27b8c8294df18c4643497594ae31fc055893e922b29c4265897491ff46e4096429387620ecc751404980920a4a47bcae916023f2450248f596323e8c54b48038a2242347e38799875a0ea4554475199ba12f466846f38a224232332c3950246010c0dc46379bc637c41198d1a88b311642a84629872a2e3c17282e303be459a305cdfb20d103ce16d80f2884314841e1842103a117960da9081070e2e22116c5951dbe08b22bcc1df0c15126e48688c52176239a247c0ab13ed11ce2898683038d116e7e981148013176c00485f90bf608bc24d44218a420f0c3af90451cbe29bc8ea4287899e22fa11bd0c50e55084654e8af70b762b92079cecb091d036e15c8e44811b0ae47c640518a260a1c0e3400980a2002433885db0a42194c33388f5011a08e42fc85fb01b6023c07984bb032e14bc3958211088e108411b4211811e068409084351bbe15e2079c08f024214842ed80f3088e13c4275848108fe187c47b40f38bb6194c0798ddf08b5036e29085db0472084425d847301b6048431481a30c6e17947b78ebf0551179629787370df2200c81685e48c6f194c1de86651d7e0aa43cc8e728c53036c2ed8521088e108425d852f0e5608e43298199046d123e16e8484846f08dc6bd8da30a1e123c37540db8bb6194c06d84d688e712ec29787370df2176c07982a908e618dc40185e5855223fc7394473897614bc39b86f90a42176c26b86011f16128c1ac86f308e611d433283931f9908462ed86530422176c32980f31556090a2e5c2db0ea1090e6d28da719ee365411d8b32846b187c171408d811a12ec47a8051001219c429086670bf217ec21f8439046a035c1218a8b1a12023c0d0857988da0b9a121c4bb046a035c7b780c1048644bc2ca8ebf0456180426b81210345090e2ed86530af108e627d84fd09f2299a11ac52f0e6e1be439686a50e56395406086e31d4a172c11c8da719ee3aa41e78417048608d22e5c51303960d741d083ab17a628ac83e89148af3369c67b8ea9082e15e22cdc61d08a107b627d84f91299023633888f500a2176c29086530cce17e42fd843f0b960f047b780d719ca427c0468f7f15163a946848483001e187c30e85510b2a116a046c5210b963dbc046912f1d7e39840b6cfd30253369408ac1ed098a133c651408d8a42172c1e08e95022a3bdc0468b2a822b0f041538e95213e33946d2816d02520454103853d0ee105b62cd836d06e63dbc1e0875109062d4c73087230c3a003c37d85e50c7205b431481ec8b97194c3718ea51a4601ac2e587789a4736946d38cf7083e15e2545c1210252021a505ce97117d23d629083c303a6176c3af8f830bf617e41e180510a42194c21f8439151611bc23680d51e7603040e884a709ae06641738ecb1b423aa46d3840f0af111b6239846c918f40ec46380ab015a282a11ac235141a2cb405588f49517176c3af8f8301aa3cec2fd85f900a219c43298a8b1a12116a588cda51dee2cca545c5db0ebe3e0c06a8f3b0ca62a2c555c1211cc21d4422dcef708b52a2e2ed875f078614846d28b3319ea43741ac4a6f8a9e151c32348db8726441a3adc4fb09fa13dc537474798f62dfc85d8a528d9f218426488808c6f0ef4588834300e2353a305c1e104ad172e79d83bd0cc915ee1c98fc08ad315a41fd45799b5236ac6d18d950b4e16046f58f008aeb2b548758a928aa70ef431b918281b7122411b4051801217e42fd80db00a208bc2ed849b8ca6116e6d48da71b56154c2ba85a70b963cdc3a3859c80a3176c285865300a2134c2448f8b046f36a46d38d511b56368c2ba85a700b237ac20240518bb6194c02882119b4a36a46d38d511b56368c2ba85a700b2104c2e5906f0af101462ed865301e6369c6a88dab1b2a45142bd853300ae1d6c3648051042233dc6ef8ef681e7348c74e40db8012142c2fc86710bb6148433380c1087203cc11b845b0d9e36942698601093632c446d8aab1516036a22dc39321e607d422d42378ce2002429085db0a1610e407980c11962199c11b84bb09a61804401849b9ede126c2794237801214842ed850b087203cc06085f9046e36943678393051e116e146826d0df908de33880090a42176c285843901e6030465885f90cce34246d286cf21f60e4c0ff86051e162f0c1488ff9046d03ce1e1875f03a213cc079860b0956116a24dc49b09a537ee1be837b06fe289a6f5d06f0b95377e033803b0115377675981c89a4718040394d0b8a260a1c0e44d0980763a9216cc2d921cd08fe15b8ec084732b4447289fd015640ea11bc1a505b606a211ad03b11e908c61188239046e08d4120823e847308c41218239047d08de684823b1bb908c611b8d0b046208f411f4d0b9bf608cc69142379bd6377c11b8d0a967b04740868298966726342678b3285270e4c021804705252c462ed85210c020ef4205863b0cc926564ca8c86959f132c2678c9e80130e547dd8008933b13ec27c8aea925b13ec27c8cc28ea33b2c16e848285bf13ec27c8c7c811b15c43a888fc801314842ed80091962) (ReplayFast.packedGroup 6 0x6a425d805b0cce17e426c84d7219e146c297872d0d4a1c6c7c28287084e11bc23682e48abb15741a68aa88e3702f48df871a8abb00242ae86728ecf144c1d7908c8e37243446a90bb129515762fd871b04be42fc0d484bb00b6199c1c683d506de0a4c6768e6b017a14bc8df855d0e591c6e554838d07aa0dbc7828e4f0bf606a425d845300b6002433385f90ece134c4a6850b1f16269467a88fd127a1c6c8df49a5a05a406c0c98f60927b14bc49e872c929b39ac08c8b4d19d91c6e28d850b050e3e2c38d493d934a02f48df855d8aba23523b3c4bb219e04842688239205a33d43b388fc91e324f449c8ffd120d231e063918c8ecf2a4c297872d0ece031c1d588f08ecf2c645198fd117fe366c5e7455d929a243216dcbb31f9228a2121c0c7215a2c620d4c5f305b615747308aa9035604643ad81a9026e090c1c9845300b600243338da50bf2142c5648f850a3610ec38d82868abb0b6c1218aa90bf642fc7828e4f1b4a2ccc08a855d19e90b6e2f9805b118e0b6c22984ed15520cfc1a68da501b604548df851b0962111c79c87668bcb3b7c12d42db80b6433c12180090ce60cfc1a583d3069a0b6c2f985fb1e2236944798b330b7a3bda29cc51b0961090e12185e50356046405e8e6100b646fc58b8da489db13b429c494d951e3f444a64ac99dae1d4478f83af152b377429649158a2640f2473c72d0a59090e12184530012199c86782391b4a045406d88f50a36113c288852d0e561cb485b88e68903120423f861f1e9d090e2f98da501b6090c47bc0bd1d9a34fa121c5e51b4a17ec02d88f30a3600241ca8b21088e19cc7828e4f1d46097c12148f593e2133c65545e595520d342f2834b067e17ec1218e9d1b4a045428d844f1fa6234e75f84ae8bcb17cc229805b0012199c4638673071a0d346588da511a62f0c47980db0a26146c29684470e5613c459090b71d9a179448a48c7801217ec339834d067e0d2c74e8242909b38342088e10809301241fe42718aa209c4745480b8a223b9a401c37d1dcd200669388c71a651ece68e8d17081e34623c7c38703651e2e5ab87868d7f3b6c29645cb86de0da417145999ea2111a229c52300b60024229445b88660f3a229c1d3076a19ca00cc019001602ea177c1df11ed05b61c9828d22f20a4202dc5f300b504a61d1869880b704a40b685f900b6433c54a405b82da016c2fc812908a6002417786728883200c47a42efa19e1bf47c2416d88a6016c0948009088210fc21c86731e0a19cc1c680c10cce45dc1ae8e4f07aa0dbc0b682e508da39848c3845b05dd05b6090846f230e05b2177c52f0e561cb472a86a51cb20bba2cac38b1701114e02d8aa9071a2eb21aec3950d7d0a1e05c81ff1f7e2eaa02dc12901820024333805b219e2aa41a6833f069611042fc85fb087e08e414384bb09ae14bc395872d1caa1a9472c82ef152a1de48c390550c56200c2cd88f485df08e4405835d20662a848368031074e2dd2143c5cb1b4a04545998b531ded036e143894480ff114c06d405b8012016c1a6867280b704a486780d90a460ca406080090cce17e42fd843f087219cc1c683d3067e0d2c0e88779026e016c2ca84bb09ae129c2cc857b05de14bc397869d0f661e2c3c7894500fe062a2bdc28f1e1a00fc236857a85df080417747b38b361ecc40086cf80f6062a2cdccf71b4e08ec6ca405ba19e165425d823900b516562e58b1088b30aec2cd42ef8726033c0ef81ff05ae0b7482c829905de191422c4129955204a406080090cce32c472784410bf217ec21f84390d9e213426c915b178623cc289852d08e61cac09b8e55206e12c425a81cb08aa190c1cd83ab074e165474a8bd0909b0e4c1a68e891f0a3bc437e806915911b3e72780d9019e0ed47428e5103a213643bc915b0d9e23cc599884d20b207fc77b484d87de15342a28643095d0b6e1c982d705b621325c4c5110a592a561c980d104da3e3c1468041017128761f7854d0a8a27d632184b891ff0df40da46858d0a38a42088e2e91ef078c14648c7881e34b2342c417083a388a324d04313f9181e1bf9188811b115c04641fb8d0a0522094c129118e0d3c06080090cce19cc1c68e870bf609840fd86491ca240241cd88ff097606a409b86071962234c23988f691ff32c4303852f20da1cb4473c6a511ed202e4fa88fe8c0f32c44058a1d11ce2a3c46e860712212a3e85d8a598d4a1cb429748e791ce181c4a74a1d91b2181c46248d39962234a4faca651ffa2a0247ccffd1469231e09480c10012199c2fd8673071a0d347428e4f19620dbc1d98779134a23e446348f18a5e41b43968a951fa227d2463ccb100b702f469f8cf71b4e3aa402d841711e1016e29787310d16231c81d80e500b601f450e494989f213dc4a448d38d4a1ab4396877f151d202e4058f3120c21df446989490d5642ea47fc9f7006228a21aec49b20da00c41ae894f1222419446c405b8a5e1cc434580e500fa1c9402d8a5891f333d45878a130e4a418447c4607875e41b22b6c15d1a9d04a65c480090bf615b413081fb087210fc2208673071a04a42858e5106de0ed41d988ff0c0d04a6339838d04c207ec324825f00d613647278e51037e06e41da84e91d7204a2391cf7711b915b621f84411712002426c8673071a393c1ea836f076a0ecc8bb86e32372)) (q (ReplayFast.packedGroup 6 0x13fc225810108d521d643a88949b6f0fb442e4da9868e3a226c0c66d025135ee27384b89aeb0d340484d39871a1aea43ac3ed114e21d42f98d251ae2171434c83af0fee3ba469348759ae20fb42e2887510ae229c27c81288d1b3ef488243e987d20fbc08d868c9a6329645474d198a223462695cd2b1a7234c242fc3ed114d217642e88ab0cde217a42ec66d0cd221726b8c3ed114e19a444f4d39881e34e26b7c39f07991f9e45580210fcd1ff628885130ff92fce2848bf29a970e441ea4d2f86fe137a694c4fd1a312a7e0d48e5720d121ee27e837d10d9219e27d87d586fe21b2342c4fd09ee1f522f0c4c51a2206a2206c66f05690fb669285e1081a1a1400785210bb639ec4328509006a0fb426c84210fed1f461e087d087db17841f583ed0a42176c22380c10c091f2626c80348f6710cc1e547b18f56412c40d478d80121d32342cd270f1a1f842f084fd0cce219401a84bb0a424084415839f0d0a1fdc2898d110fee0fac1f681cb0bb640d2342c6611cbe1a123c6c5e1081a0fac00783ed003a1e3401087c90f62139c2ed8447153e1eac433887b017201ec0558ce88f1b1e343d8c5211cf51e363d885e1081a0fac00783ed07d2139c2ed8447153e1e3417c8d510f65349e3f08021113d178629085db0bc2215a392c4fd0e49349627d84f910f5121e08084869a3314a474d8a8e9a233acc2944cff8a7a153431190cf0c4128761f5851f02ae413c50e47b380f61eca54ac6f1215121a629e854d0c451f462ee82aa8e070d2c04846ff87d20fbc8e146bb867e3dc2346c5090909161e1c685868d0b15142a686470c86189e1e190448b9f0e143468ff28b0f0adc19f82e48abf0dfc14a455b856e0cfc1d8831c88cb0ba40cf82e2883f04dc31584b488331cb472c8ff28827144468d440d8cde227a129c25304110be643380210fa1095601a8864849f225426787c483e30ed47cf41ef869a3c1202fc3b31df500d601a83e900be10346d0405f87d6368a01ac41f0826157c12a824f08ca08bc7008df100be00d435d86c30e063d1c78382ed1c2e37c42c3805f0a8a15347c98646806b0fa420f84130abe382c1298de3006a1064709855b04aa3804117853d002e003c2a690771f2a07bc2e781f104f235d46a58e150586022417c811b0c4d169627381bc883310642fb8dca8abf372c20cc46507d21062151c3bd054511961f58dc4883f0fac6e285450a7a169420f4461871e3d7a20fc3e91b9610662078dc0882b160c68c441387d20fac20984150bf634442328894882b1a1420a841f08363892209c55f0bf611841f583e9083210342098d288abf22541f583e91a22119644f866f0cd2215c8ba88a688c30fac1f488008833349420c8d2e8853144c1d38a9487ef00843f0402f80f21e92010c3e91b4221946a880171a4e1044206840f1b9633fc6b78db7004202848408f590d4a1ab46b8872d0efe14bc73182cf08c900864328d27081e35442068dcb082233fc6b78db71ba6008400b800f003a351401784291eb23e5c0448d711b0205d407483f70e5a14bc43443f788c239c437f8e5908c2398c2af83f6885310a42fc8dd09adf005c00781a10111349e43283eb1aa2371c20c88950a5e1cb469388749aa317ec6d84d4f81fe35ba121c243217515b61a1856c9a6f1a6c7e4467783b6077433b4d33871a34b615b833f1fa1349e3528e59210210a4839469b81561a6a41ac71308551e761d183ca88cb1e74016883488c31a9472c89ed08ca398a22fc45f08c244e22abc5770832155a185c30b1ec9348e1c88fb8909b21343d94325872242c20a4c149064a101268ec38b0d1a41ca625cc4b18dd16763358ce48aab15542ce4d1b8cda3fd22c8c391037116262c4859104b5346602e84930809345e33690a108663ca2436c3a10a263b9a243c1391dda0cbc436447d8906113c243847d09ce3f4a243c0630072121a688cd111a62389c20d8e309a23344469b84111c55344620684151a5507ce01a81f299cb0e8c28a901f0c0d1e2e3c58ff48d7f144435f46c18d820fda653ce9b0a511c6638c8528994704e41d38d0a99073f0c7a4909097d70adc1a18fca97a70e3c7b94bad85763eac6534b8f89fa23525abc4c30a5d2d4e219852e88d73fcc30c846a969b0e0c0d94b33875a1bca426c84d083a105c704446d86fa11b2597c3a7221d2c861a4900296230d3c7c44ac987224392180c10f06012a3e1c1905a934b034468845e38bc6427a4c4c519206d261e1c390b288830df4220494d8a222c0a49ec5111dba14aa38dc3a3073e0e745e846118c22133c2658b2e8c23262426489868b2b265c2628ba28af70e24326455d870e06d2236c3870b29114e5508451a1762812220cde503690236086808c85bb1444289850f15f1016e2f9805a85af031c7d142878a22144c47742439d223ff20d4c3a12121016e004805b0ce503ce15d861d0c21016e143834b067e15742fd81a90976016c33384d909ae433c297872d0d4a1c6c78885bd01e6166c47e40f3871a17e4004805b035212ec143833f0aba136486784530472199c297872d0d4a1c6c177872b0f02135c28d906b0bf603cc21a9079080e15ec16b82dd0402114413840f386960cfc78885bd219e146c227838d19da03cc7868ef71e722a4c82a862b04861102143c0090ce615741c683d506de) (ReplayFast.packedGroup 6 0x372c40883b710c222444408e0921461f04267889b10e237fc77585111145382644d88711bfe3ff43be86ab21761f726ffc6691145220644d88811071372e6e587a0910318644404dcb9d060e44006801b016e372c69f4d4f83c607941c7837486c7132c6a742838ef61dfc36986f905060d8c1e442cd85960b322ccc43b0b3132462d48f32906318c464847fb87420e8c3fd42d585660b52166c2cd22711ef61c191428f6f1edc197832b0f791ede3db8333106137962f582a681773794006801b017634fa6f8c00d003602ea06ec0dd1a05379640880ad10e13776335889a9bb309f46c84dd1801a00540444dcb8fba02a44084dc790a636de337889a9ae30acc8cc4d65865646ca6b1c6390cb90be61dc826d05560e5c1ba82bd057e0be405980b50045095e04281f704ad34be05680ab1451349e072868f0a59349600880070171346e72081c89a2f0adc1a182e499ff14140558440995b13fc3744ca1874245544634c2386a231b25f9c4f910d92eb609d84c51a152e160448cf8967b0ecc7284a9f8d1e039252fc4c50a552876291891583a6458c3d248db8a1e217a455c6390c6a05da453c4c5212d227e28988c6912b0dfc7f383cc911b144427b86690cfb19f47f948858cda1f223a2c66d11090be613682a51d020be4145474384da02cc068900a8d8717ac88b469f831a1a7c1e543ed8cd60fb235ece550a61197628e865c84270e8c1bc85070cd6450a000c7450e861af43618ef50002084a442c3a30de50bc617a82f11bed21d66c582f31b0921a604c803f001d21960e98369037d1a268939032835f03f419c9127035d037e06f86890369217e27b852a812727b4049908090bb144c6ee8528801f003c72d4325801e0c9242bc00f175918a600786289093003c46d4271801e09c241ec00f167920ae007916685f7003c17d4153801e054a135c00f04d520560078b848447003c1114807801e3c6a2e9c00f0ba51ff60078d628fef003c8684771801e1dc214cc00f0531034e00780d28df7003c37d47e1801e448a3d2c00f21611bfe0078ff68d0b003c7d545ad801e416208fc00f023d15de0078eb08aa3003c78441fb801e3bf20bbc00f0aa1008e00780228053013c0bb80e903f600a22aac5770aa9094e01d825288d713ec2888de4810313fc23540298052013c040456b86563ca22a6c3331f4d15166568a5f18464544650453da3461bc2210c37d09fa24540da43ef86722a7a1f6cecf1cae3d721f5c00f05220a3404c8ec887d30dcc1b682e0850307a414042f9801e15ac2d64255998a19b463d420b866e0f3a093c1191fdd003e44a83ed001e12ec12a400f8a7a0fa410584210c560be40078807114e0e8c44a866d024e0fac1f7888509ee342c09b8d7b1cd514f61f484210c560be40078807114e0e8c44a866d10ea0fac34283611a16030409b8f608843003c21081268417003c093820b0843134412a420b8c56082c4538895100e2124442883d09ee0de41958d168417003c09383eb07de0574010400f801e1fdc105888d07d22254261886487d3229c44a8807001e1ff468d87870dda19b4297420b911a371c44a886509861e9440388a707462254336852f0e561cdc72a86f91eba082c41588151cee46a441e42f9801e1fda105c807074622543368bca801f225410582f9001e217469342f987d2049c21082f887ef0eec0aa83431f350be644a8523024e397c7538a1d07ee1a1417c88070e36003c42e88030fc10fde0938421143a2254007885d024e151429e854d0c8219cc3108dd91bae371c6f882b706863f5a1f4d0cf024e14f42a6862307d1049e00781271b6e2252093c89507ee1f8442b84bb024e2fcc6e5412790ae12ec4348dcb024e1bfa42bc00f10ae217c44f888f8746144427d8d2e87ef06b41fb481b89fa4284219879c900f003c42b47e79cca1cb23e4c3790f91107e72a87810a62107c68d47e5879613e484547c986720f2a3e2c37f1ad11ec61bc90688f3b0df43ce454b81824512119c3b1046500766b291ad1c31005e1d98e94801f007444a85450a9a0fb400787c50c86005c1da90b91d0a371c4348e1b1be23ad41fb40178a8a152c3d8854d0a7a3c0c00b87c51d7a21d48a2882a8f8b003c5e9801c8f63003c00e838f10ea151400b83b31d2a1ec47b9822a8f630074007824f871e4052043c3b5220900be043805a801f005c007824f003a0e3c1d883d5068a021c4038cf7005e1f12127c24f0f621e92127c24f10c91ec644a83ed003a34946b8838f0f8a229c42485111946149c3fb872f076a148c34e83d503a20ca409b86cf10c91eae3478528848319a47fe401d803a1eaa119c33f1f35008628d84b8803b007401087c910c900762848391003a44aa103c3af212100d61868233048237fa010c00f0a7a00d41038021214633fc3d88df11b591ec61a6902e80431f8444a820b1ae21f9c288802084170fb444a40358f5600d42a2853d001e007405d900904160d446f180910bf64652210c875001e10823d5c89507ef35c469342f98a22143c447402189fa008481e87b0806b0d44048866707660d4444a83ed1a960be401a84bb07ee206c3d588ab1ba21f92700c1a1032a12d26f8c89f107a18644424deb818240ea6f2c67d0c9d378e1c88f729ba314448214dcb8f8a132c4424dc79092229c318888c9b83))) (q (q (ReplayFast.packedGroup 6 0x32641218461170d17b62f68add0af3144c2bc45ed98de18842f68be28c4319bc64c824305ee2e1a2f6cc6f0cde0e7c84e8c988ba714442bccc99015615e22d6c4f9171115e627c90810d4a1cb429686670cde19a46379175195515de1bd880a8ac319a43378cab232631ba08ac4fb022a14aa2aac023025604c405991c88a9f0e5c0df454d8a2213ec2964001800236222a3c001143914fe000886887d7000445542f980020be2192c00112290c3600083ea801f000400742fb80020c9217ac00110ad09c6000827085e3000487c42ef800220f2166c00110550b2e00082fa82a700040a9426b800209aa14cc001102909f60008806847b00042e9422780021ff20f2c0010fed078e000877083c3000414c40d38002034a0efc0010fc106ee00087a4831f000437f417780021a12096c0010b59047e000811e817700042bb40b7800205da011c001004500561e083bd044d000600a85fb0001007e0dc81bb06d2006e27381d0802b36c400a823d071e225c43040018002077c0f08ef6802b213c6d8400d86f2202a000c001100a003400f80b703860b341cb87b7014d000600688050002005400d80b7109d006e0f081e303be007c1cb828d0c421e9c3da8db10bda466c8a24015801a00548158eb51be1005629f8805001a153c0c78623110236b2000c805001a02dc000818f219e226c3f9801b068204b442987c1108a15344514001900a003405b812d0a8e14fc2a786231b5a000444087f310a636bc3fd864114c61f0445190ad0f121be43e488388003003440280b7002a0bb429f854f0c4604b46d68db10002007e05d87a0800307846ca858503be36442b0800d04f20e5c00082ef0aaa17d46d34015908a151c2a786431b5e14fc311812d002a36b429f854f0c4622043f98a631146366c444401583c2005400f82f102d20d546be40b79b96218411e838f05de36c43f48876801b20140f081df001a08f41c782ef016e36c443b83d30bea096205bc23d071e225c3ca80a10cce41d48cf83db076a226c3ee90810d461f0442287f31caa1704451400d8fba213c429880503ca0bd4006801f016e04ac41c837d03be36446b582cb01fa0b4441f87c6816f0df40ef83cd0de21a9405b85a904f902de1be8db1079a1bc472c80b70ce6184c731857885eb214c0f2880503c2077c17a8259109e354217ac7dd05ea0ca40ef837d112213f4427889b088234746488dd910210bd61a4884483cb079411e80bb0f2e0e7c11e80bb05ea1e9c41442f58f2e0e8c3d641e585ea079442942f5873621da0f2c3a3073e0e6c17a81e511521e9c41642cd8cce0c34843812c83cb1f742a3853f0a9e07940ef85a91b221bc442483cf059a20e23f5c009210d1e560f181df1eaa08f2186c7eb0ff219bc3f8423b826e346a01ac035061a378411d8dec8c5319bc4334621877a3a0a096c79510a5006e29f800d002a153c00d86210c5204b26e8c513194119f627d867c9b970e4444b4dc7826e2e626dbc0a91a8d063e1ca818e9b1713ec3378894909f371c17a884e9ab707e483340dd9ab603746a34d89823e3ae22a6c37f0a99086610c90ee91a7331c83e8a848b4b3a74469416f8b4a0742005c00b000e05ba6c3ca071fe627fa6c2ca8f1d36229a6b2c3a30a2244f26a7c3a10f91343e1be84de82f70df437786f11caa1a94298817b03650fbe1bc83ee9463144c7cc46fb871e31b20f9c56303e5159e1b886fa84a7159c12941b7870e06da182c3b90609088e2a382228ad30c0c51840498ad20122138c5d304e12aae1bc8f868acb15948d04827a19e2aaa366c3b10d9909d61a7827490430e845e5481d89f62d1a3d9c7b30a551fa62fa83d322751ed64168821103a1ed441387e90a0610a244bc1e303ca0edc1ba480987820dd20c7c34f031d1ed640487b490ef353c11e48758c5635923d3c1e103c61e9a42fc37b1941207e02d802c90170e8c405480d870641f2405c66d101520263f4813910391f5e44f80c71f511f360cc83588f4f0f046f2412d8a7e003400f854f03be04b48b247959bba228a13ec87704d21e9a0c7c1e503be0b84090881e816f36c405b8329047a077c3398d91079e1bc43528e59031e09f42bcc009112d09f6840907304fa0024406418f80121f5a05bc0b71ba215e205bc1df05ce172c00d800d002a18a42bc913b03c207940c7831d016e17ec6fc91c51c0d02de006801b016e1f343ca901d1011103627d840c907f44cc1e5454980621524807482f8a22195a3ffc4cb10bd1eee27d8f748f6f0f0c74142f59b6e2242179c4a709ad0bc63db882f107e0ce43dd423d9b960ec43ff82f307660ed400a801f047a0d2c1a6816903c220143f988290f82083c09c8d84847b153c6e583b70762151c32187ff05e60ecc1da836903c207940ef82e1047a20142bc82f51a1e0bc443a8d8685e30bf41788dee9a1f38141788d8a85eb005400f818f02d108f60f081df1052083c6ed8df71bde0bd419a823d1b0a1f040c78d0e90c3226c6ff88908fff372c1d8884485e7372c1d8853f0a9e077c43082f30c463624404882f0ffe07a46f34d899b960bcc43083b3105214fc2a78623100a07841078df485e7372c1d8884510c2372c1d883b7076a151c29f854f0c86188c70d81e11bea005400f82fd05e63624701835102d121c627d86690af500762e2801c90c3) (ReplayFast.packedGroup 6 0x74447981370d9e153207cc2c919ba186c5fe827909f61444296872d1cb21a943958781075a1a6432a85c714ea3f2484090ab13da398c83980a301f215642ff85bf0e921b9c22686ea8c3713ec28886038a5a1cb43528a75207e3f245c642c98cd2337213fc1890f020eb413286970cae195413f81dd0c061724164861a86cf0a6c1b34115822a33523d1c33322011e6e3c68c2e8ecb0e745634739831213ec1d08607112a3dd437785590b6a1e04209900f0bfe15f439c411599b62bd43148115190d1c860c48389075e13ec29686990e561cb43c08e59215a15ec32785ff0afa15642da87388e3314242a7470186fe158232dc6690cde322a08accd5224a0452106c4fb0a5a1cb473f8a74822b2bd44ab865b13ca083469186670766352c1c8851319b633744bf90cf1e1e142438081bd007e1c6439581148e3339543c086630a9209cc80380228b8313546d2420d841a336c66e8fd50cce3fec53a420d841a3374289866914ea40fc5d1420d94ee337c5d2904b0d461aa472a86cb0b8200c462c80c11c9e408c2ef82a918622cfc106833b00f21f7238bce7f0e59196e38c895715ea1c5c4ab8af517fe3d7472a872b0d7216b465c42a3842e0a8c060865a8e33449466e47178e221cac72a8f5d17f91c4637f8cb68d7319a466d46b38ef2089403787768d43063c3d2469ba29639ac804811909d202cc135801b06de03d40a9468587620d146a546618d663bb21f8c3f1090516361e0910483af0ebc72a878103ae1a5a2adc329210512de15b83410b190f9639590b483130f9442a81890d361e8a1f2c89d07ca44943d7887d0312224c27e880487cf0ef48bf43e59126144425b818909fa0f9c1f2905711cd12de44e84b7112619a489288a4896f224c42a866f113912b622791aa892b0e7c84e41898312224a23bc0851642020c01141d58a3e04b40ea418983121f7a215c4090a710f8671f83692089062644e818907c210aa234c51309f619bc29643e188d221cc4418eb5214640ac050885509f619bc1f085bb102511a60c484c910c510c630c82b586560ad204cc099034a3b5401b802288571f0c2678862839f147c2278509039e21943b5812c83130624449889d09f60f9c1f286690a223d6a1f1c4d11b9d06260c487df113a222c452889307c610c4892885487c711a41f188550fea12843428671085511a6449837f0cde1fd431387c30fd620ec19c8601108e3ca4219866f0a5d119e22b816102221d92218c5130ab510ae33084a7095a38c20c4c7df031210ac233889287c30f841f28431234d119e23383e707ca143c7a2442b87c20f9c3d488791132143c27c842b01ee046c443871908d110ae44c84f90a1e0f841f284770a521cb4388842b015a20641cb81b888ef226427c850f07c20f9425b446789f6140c43541cd877e034c0e6418983121f0a163c3910a8d06260c4813b08ce1f2c09e87cf07760b1a233c189027a04ec449850f08ce11dc24a889d0ab70f9c1f284fb0cde3d6a24ac1370fda21041dd8f8088ef0e4409d813708ee06f428487c70fdd11de09d87f5026e04ec24a813d0eee11dc17d8882892b0e44092803f0fde06fc1da801a88ef04dc009806d00d611dc098855b108511de1f083e31b7e11dc6e2418991261a8424a87df03121fd4342c6671dd1125644983e307ce143c24a867f0e5e1a141ee889c8d0b143c42d84fb0d091a8644983e307ce143c24a867f0e5e14ba1eec4fb0cde14aa0c4c3e307ce143c24a867f0e5e1c8435086b907ba1a1427a84fb0fc607241cd885b0f060e4407b818906523fa4297451581763d4a27fc5dd22c10c961c883b50649119e23385150f36226427f83e107ce00b440888330e2e040423445158a2a119a3e3c3b500361e0a25bc0a108561c4425b451589ee145429488110e55139633683ca88cf139444e88a50fea421c27f83e707ca199c23387c70a1e3d6a3e3c833005a1e6a272c3e707ca145c3e387e90cfe139427b889890230f9c1f285150dd5201e2048088900b0f841f28d368d0b0f9c1f186848d3f01ec34f448d891a42b23fec44f1dc5119e1f083e71fe6186423347f38ca60bb43f947fb8c8a36ba1eec5170f8e0f740d447f98216054a3fbc37d06723d2c7e1469b8d3621ca3f9c6450c6236ba38ec2b706864042342c6850e3a1252218c77b0e2610c234dc3e107ca09a4282869a8fd3145c1f383e5098232b43f447f186fe41a23f4c71d0f8d1f86335848d19c91f760f482448f8f0f9c1f1813b09291f0628f8fd28f6f01e419d818c8f6b0e3477f45218a42453a130c1f90b4609823d3c9bf0f4e1eb6337866d19cd1e9e4df87a719250b6614482d88f4f19a464a47a584da0dac15e828d1d02010401147a18f4238b42088e328f43107420b8e26890b142405d84848f2f361c4fc47958b5a1e2674d880c8ee30e9480046ff8a0619a45c4468587ca0f9c37444e187724092040c4cb1fe602043be84e10dda1ffa15ac37f21c20ad2320c641065e0ccc60c4641936a0cac4e54621986a333430c8ce08bdb14b428885131605174e296852f0a221d422bcd159036915863378dd08a9b15345c39019193115362a6872d1cb2158452d83970a221cac39b8e550df2231c7678add18de0ed42a38d4b07b6327c7f98c1f1d0a242402d45618ac2174c65545618af22b7429285610bda)) (q (ReplayFast.packedGroup 6 0x32c4822839b208e055c28f87ff0131181e3238ad516062ba427c8b890e6e1be43038b00902b1444233c3791dcd02662338e6b0232402427480b30132008c25d806d17321bca3f6c4190a591f0e7f98e9917111ebe0ad8fda8f3b102425a476584da14741e085dd0ec2435431a8639225a063c6ad827082a30544011475592c21d2e334895e8e932c0c3348b008e23258c7f989288dff054408581a68dcf008c059854e8c07146c28887ff1cd6023480484e90166008c0ad84090972180c29c46cf8c32277a0e7d0af039d1a0e233914b053205960f08165025a154430d46478ffe054e822836f208e055c06781530ff2405a093c397024d0c06822836f02ae0c0414c460d8a261a0c44f45d393ce132c66545d191e633522bcc5d1055115861be8578886702ac210426f816a008a0f9cef903e508fe21985ac82230d040fa82b7047e0fa457e90e904de044401144ef9d8a308a254c3b91ffd0bd61cb826d0232170c1a781f50eaa39f417a82e0877f09b41e085dd06ea3a542908315862a183472941898ab206220e6ce710f3905be7e48e9b0dfd034e1df826d072e1ffc0b781cd01a609ac27781d282df0534085816e84230e0c0da4115822a336a106c38f1d0d045608a83c50419045666a820d06fe13ec3378647022a0b743d78ee6822b191c1068957022a0844254874b14ea19bc27d8e4710f62a72254c5dd1b561d2c13c86530cde255c1bf82971b161eec1e685590de2174c7a684a90e910846323820d022a15843a582108c8f3a9c08a42119b1619bc1bf821117e632da2b0c5dd078209b41cb8e950ac21d9418a8f6e8ac309b43e880c10cde0e5c1bf89571b160f342d886f517423a0223bc5a308ee418a08accd5190e04544ab856112ae191c367866f0dce1bdc37687110f85191e4ab86cf0cde14942508e5f026e1fac1e185210c56191c5b68aab16bd1b3e33786cf0dce1bc4352881514ea09a43f648158cde1b9c3788e59081a13ec1bf8eb51016332c34d861918651b3e337837f0786149472f86cf079a1bc4352881514ea09a465b46cf873e1b3a40ac1e50fff0e5c8e0456186fe2ff42b08af48fdb13ec1bf87ec831306247a647ed901632ea2c6c3910b19180e31584bb2119163672f87e920910d9e05984e902a609ac07a420d86ce321c66a8115041a16344ab87ff09f63a9c41586028b1b0ecc8518e850fda30bc30c8cc8841b045440a838f103220ac10686670b1a0b22415c50d05ba20a63389020903307bc136838f0766021c80a8f730bf2204c58586de902b07bc1c783b31a461f7c6f19015102709b42f985f9225a0a3429b82088fdb428c3f6470f8db21c3a33cc6790e1d20461e0878c900b13ec2968e991ff91ffe89282c88fdf231c2dfcf4920950d9e4ab8c8706ce16fc3f78bfb196a29cc5798fc90d4639548928f5d19b11fbe4ab91250fde32da2dfc367022a255c85185bf005a1fde31087ed8c4a36b22dfc9570b7e2ff45d18af5146232da2dfc4fb214611841648af517fa227c06383ab1caa41b439587510b5a32da1b3c1150b7e33544ab8367017a1fb469f4367876a0e3c04384611ee63a1465b85f31b56174c39686ff06ce30022e9c6a51f9229d21b3ca7918b630cc1c580ab1f921bac1d282b30d560d9a2dfc115072244942e98f730b7d1fa627391288ba7449485187e9196e0b2427d85d30e5a39647fe8ba28feb44847e447ef8fde1bfc57c8a79180202ac06386ea8fdf1cac3968e550d4a3f24517889f14011fb63f680ad015628823f6cb8d015229823f4c3b50fbe07923f1c119034d1f7e08b80b50b21140e28c83a10a060dfc44a8f75079a16dc2d986ef0f023fd4807857d0fbb17fc3e547cf81561baa3e5c5cd1e6e1c2a3e1ccbb21a62e9a3d7c3a307422be23b2c3a10ec91d2e1d08af483131d2c38540938312024a081c189020500160c480048ceb062433a40038312000a385c1890e151c3e0c4870e8a6b062429a470d83121c3233cc1890cf11ea633590d2860f0ecc1c7826d060e3a223cdc07b01cd1bae72190808b9f141c7e14115822a33520d7c3970a8d04564f280f999b606bc08a85cf01f11b9e76786071801173e4ab85cf0cde191e8698cb68b9f1b9c2e745e784da0efc29287610bba179c1ba8e950c1a0c5432346e78ec62e8a367c39d1791173e2e7837f09f6202c66e45cf87861e345d18397078619bc5fe8c2f073e0ce42e785471991196e1d28d7081f303e4643461b884e424a0d7ccdb01f2255c08a81af138e25b430d866f092a275230dcea7134506be66d80f912ae04540d7861b14ea0bdc8c884fb190e196c3de839f17f9196e1e1879a8c37186c753865b0d9e1b9c600849519751b9e27d838b10151b3e32d904d0d9e3f2463b46cf89f640f230dca4f14f209fe1bf84fb101506be13f8a751d4e0e2c1e184fb0c3602a483d8c871c9206bc3c68bb88c3713ec5bd8b51073e1fdc3c68b5e84ff186c753865b09f61b3c13f8c011c92322a13fd0c90d4a1cb437886a90da645042da916d0ab21a8c054838b0a22181c3ff827f17ad1b3e1c584fb16f6202c5d3461b89f6293c53c8577144116fe62b8645165236ba07cc0f919a915363128dcc81f303e47538114889b2e8c1218cb681f3449466d811512ae279416480f919ba14441c884fb076a14b4397869d1a960ca45fe85230a8e) (ReplayFast.packedGroup 6 0x18d431c82710c2317ec8ce8611011e33d2440c9a709962fd243ed087000521e63c680090cba358c1b8863510d7063c13882011c9921562648ccf17ea21263808aee8c7b2b54289852d0e56395444f8bda86c3000c1cb863d10aa0ca44248765196221dc300886b10f20d840638bcd06562ef243cc52f105b1cdc37c8ab3073e3b3c41683cc90ef2f6c29788738e56395444f8ad490d700243c6811916ba0dbc076484990aa000c424860110c2216e320885a90932124430c0090c05215642a886090d31be41e748678bb62d746b18635031e09c42d185fc90c73bbc8db4861909e18944238dac90af36ec3008354909f000c1cb80090bb61e345ae8d6306e218d40c7827104020a32419c1f51c9918f600183c30c4e213c41988570c82148431e885b93820ce46084857909e21565a983ce90a7330c61389d7010232ba427c0030c4e20cc424c9cb1832324c0408c80908f30646498619190120ce3f580028e3322fc65188ea89cb0e8c3958737012a1be42724647866222da218c469011d008647488e308622382001c003215e0084019c719204d00860018021006607b406d80510ede0a1c867852b0e6e1be449d88eb117e353c492405181b607b40284003804200cc0f68489162e191c0ba9047050e0264295872b0e5a1cdc72a8e590df223ac4b0816b00aa1e04807893b0006257a413c82712bd06ee2748f9080a32584288852b0e6e1be449d895f117e157c4994021872e008471f8021018219cc01980510375209e4928ff312a506ee3128dd700db254c4af861912490086010806d072e06ec0198647928619cc301c4d91b9d008601980210c06191c40cd027215e1c667f18a628c8f19cc58b8dce80a319cc01981ed162e014404c46038c060086060803303da12ec010864701330a1c295872b1caa23ac1b08031127d014602480991b86253c4aa83f3128d008625d80c1006607b426c844f0e322064028862b004120664b087451275180e01983970c06206403481ba9033113c29c46038ce6250c6e74051806604dc3018050902b257c492888d12a5014602888ea8f430e8c44246e789b241542588e8d09d91b3e54f852e809339e402446038166180a34fd0d705d1020608080808d2314bc34780e68ceb1e84695460787462052301c0b50259027e275809e817715ac05d84ec8ad714e425c84bb0c561d12234c0b503ee0a3a20fc4ed0a7109be3be86ed08d108fe1958aca82a30de42b540c582b6054205dc5c51b010136059826e806708fc05d80c500660134867854f04760d8406389f11816328c73b8c64847727c42658cd0809b20fc1d08513009a14ac39b86f913e21f2461d404d87420e5c25d804d0a123c3c85781bd0aaa0e8428989f11876146c2048379067208ec7e9404d8d9e27c2019c23f018a02ec1cb81ad02ea38fc3ff854f083e0b0c7358119011a402433984e909ce02cc6b98023009a056c6c180e90c0612ec1b088270186370c01981070d22228433a460382b612c403381a48a9f13dc40c441f847e02ec20f8513072e38fc6688c3b08af19f4673441f872e38fc66884c91955031664a80bb847e031430180bb219e32c48a590cf0a26115c295872b09b2107a22bc1c30976115a05dc3af072e181c27a84f709f2153c0de80b301ee32bc22780bb08121b9c25d89d7184e326419c83790d3d181e1d783970a3603d422785091e1e42bc0de855508121b9c25d86f31b8e342a07ac51b0a2604c4303852b01ea1caa303c51b038612ec85b86068c07031411f83af0c06433c8a5905f15161bcc49e8d0b20da18ac2e2813701823d8426c84091086022402d460385be0ebc1cb8603089e142478790af037a155428d84090dce12ec3798d0b0c5604dc82a46e78a3614e479a84ae8c0704c4419872b0a3603d626c90b6818b08fc06283971c7e32c41d78602818b0e5c71f8cb1047e03d43ff83971c7e05d41d78513091219cc37384bb06c214ac49e83fd018a1cac39687371b86396437c8003198632a41f98cce8dcf1ffc0e184578c0e107e28d8513216e107c274845708121b9a341c62b0b8a03047b046078e5617b207ac3971c7e2a2c3ff83af0ce6181c44f803102d61a0c060813704da186c42184bb0de624f431585c51ec2102424c8023021603d41b78eae908743ec6e7483f89f613e466347538afa10348d385ff0ea504c61cb84e908ae153c0de80b502611f0e29684ad0e5504a628981290a5a1814395872d0e6e031472c86f900051ec65e78bbf06561ec2001c781215a3954298840d234e1fc42ff8559012a000a341ccb117ba2edc3e18bd48c0f1ac472a8e590e5616b463e8c751fe6305211fc68316061a0c3038ad5047e433c5e1882b21421cdc37c8981107e210c565484580ea016a421cb011d9e39dc559483f8abe2c0211fcad507462ba411f883d93021f2455f4683839e1a0a367cc3b19a21f242658b528d0720f430386cf0d0620fa420c55f179920fe82783550ce636f44da833318211b3e41e904f0c0e0b0c1aa86cf05860d543398dbd06720cac4e146cf858619cc3128dbd1bae0ce4367483d992a20f40e7c3971e1e42bc0f081ce907b20f43418c18907b181c82f8c93111a320241dc26d051520e61b891630aa120ce28885ad0a5631d426589c4905b0de4560482b89ee13e4571481989f232ca04cc3971c7e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3e01b8f0c856b113c25780711e81012e000804b0532029a079c51b089e12bc20380f304e10a6628d83930bb600243c68d6321aa219c32e836f0c6a09c4100861f05d20b8c0908358847f113c1c98121011a055c8228f2f05321f041b781ff0b261a7a115c16f13ad012e11f8001072608ac3b2804b10f60ad439686a51cfe209a15ac4fd10f60df415a907d01562e24296852f0d522bc458284e308be20d215ac4fd17122bb211fc22b009621ec1be823f00961bc4352822b10f609a4574423f9ade2aca115c763056a012c115904f06fa1c6c1e6422b856a012c27e86f10d4a38f413486f70dda3964001822b047d0ad63f58000845714b4297851108c608aa11fcb8906c108ae2068cc6812b28cc44f8a048097000c025822b0e6e1be43958e55000208fc15a8e77059e2a0c523809514090b3e50287f115010ad615a8a331eba281211fc3930eca08fc519404b8006000411587370df2065c8ad808d208e030417781e103fe0f3c81d86cf0652028403a83fb009508fe39b86f90e56395444f823e856b282444f8a36847f3b3c503422b800614bc0cbca5b099229b2036c4fb09fa2952010c40f1b910036288878a8003000449d81970002000c036800d047214bc395872d0d4a2b5431e826d045619cc4308dcf0cc613441dc8020845709b40008003001a146c2ed8601047e17e42f187650ec20f047ef911706ee18e41f58e95045603040fc906d051e0e9c05081b51485065e000800300da003456a85130976146c11c852d0c7a1cac396826d0bbe395425686a510c20f0488b8ec70182192c7e94001814e0034000852f0e6e1be43008196847f0f8c42741979b4a134432083ce83271f0c47540018002029a068c16f1409000630085db0976000c036800d0a3600045c788eb082a181409b80c11fa61b0c751854b1239000630085db0976000c036800d0a3608e442d819304da06143b083c11d8e17ec31a8639055644b47ef8fd304e203040688605018a00041fc8085090621343098abb15be0ad456241938c02000c0c9819710ce0d4c6de833706562c8a0cbc00300da180411c8197014212ec00685f90bf608fc29086350c7209c414782cf1d9607e4060843f20fe0d4c6848605109a218c546419783260de40cb842115d2125455942cfa37e0a3c765856f03f2377c23e423f83260de41b4837107360a4405081970882108411f419794ca2fcc502406d80da065c001893b18f63254649816f14a501b60cb800d0ec6000c167844f0a3619cc11c806d09a2055c7978fd30c56101c204843d087e1d1471a8f631ace37f414e8c0a859f12ec0cb800d0ec6146c0018673047201b40ab8fd3080e102421f8f630826247400e82ce8827064c3038cc51506125460542cf92be23544928d6512c107ae63d80ab14a5065e2ed875f0e7e003430081eb059e13440cb42cf90fa129c25041eb8e7e003430084bb032f10fc3e0815710b5064e5de8a3d092a309a094c0411e1501de4a9850111a901b6827802186aa19046de400d8c4a00846eb806d0042000c0f585730c4a375c423850b0eb612242f6872b0e5a39543c086a51cb2003414b85df1baa04a46e784d91f16372403b84130c56064c1678f610652030440d86050f2d01de2bf85450a661d64383840500ee017468181971b0504a6567843302521324308881902de296a094c75b15de04a466744338a8a1324219400d8eb617b43958e550c4a375c423850b0a3621e4006882d02d600c46e78137018202ee7c580ba8ae7000c0f585728c23330c613915114c907ae010862503d6211c6eb41eb8ec600848438003001a14bc39687370d4a396437c8889111630e42808a80801b1d6c00685451cea202a010c6730c0207ac3088b170041184600181eb0ce615ce30086250ae6184442390fb0a5e1cb44398e591456398c5ee4611910e2154297872b0e5a1cdc4168e551cb21be428988c71112222c3d845738c02176c28d826d0ec20f0431a8639225a09c40c781f90b4615ca0f5c6730bb61d7c31c863504e218043b181eb0c4e1842445cecf1fe62ef2444cccf1d9e2fd2443cc4b1cea2f141e586f10d4a396440c8c9f1fe6307a308c4d906aa184443e487990f221ec5768495156d21e651b8a850e022822430cc7f14ae3f2464b482784d22baa40ccc9b14ba2034610443399662bc42198a708ed331a4526816f18e115ce1478f9d0ae5160e5788ac3160a02044c2449d8a3612742138439025a074c1b4837116160a4220ac5130a5a10a439586bd12550b3e6de85830bfe064c6c187690829064e09b8193033214c46b98dbd059e2afa006d0fb099230b40068cd085ab0cac16a4361996629c4642849517f1000e4308819000618041b0480984da20221b0c00310c2189c1b085db162e21e4010c9490042144c295872d1cb2209a442c3970046013408b81c08043239401088ec90c717ec67a48618006218c1b0894300062184441c95f12a6249404088be90fb0d543208db4844f0a4414780450aa105960b2822686c30d84857803300060d84431d0cf0c02216e1aa86411b3d213e77788630c83216c3208c4486c3000c1cb8361196221f43138765109e180487d88551896116c296851315b921f665883610006417c427887d1786144c300885b08b614b243ec87d00060f0c427836105ee180429081eb06aa) (ReplayFast.packedGroup 6 0xedc3338071089e08e418c85110a5a1cac3968e55216e1a9404a908116010c66581860d181501c628d80710a1612ac2f98598862f17ec2f9825f0526111a037c3d507620ed477991bf0bf617cc12f8131052601bc6768fb2861b14bc34780e0856b02240fb8037051e17d42008cd705690b3e31f8322856b3a8c82a42578c46150c8ca403d889e00f413c8088839f073c2888257215a1e6432a4257884a1e1a0e7c52f0e5639543c081cf0176095c5598ca317a100f601e803908fd09e603180671fa5095e4bb90ad1355073e44f899d16662c0a0a4c52f0e561cb472a86a50292084404a4191893e1264751825700e101762fd913e802b000433383d3002a073c2fc85fb0be612ec297872d00020e3c7af834b068a0d4402e843f0872064403082511a2a0a3a0c8c6a50976064478b850908e23c2c42681f7103216a452d41918a36113c1478f1703ee3b2c27a850901ea21348c38819097218ac1868fc914b5017625d852f0e5e1a74398868b00020d44194805d00ea092c128828f0142345407084091a4a152c676878301ee06344d3405d800207c422e834506a208bc13c91bf056a33b402e824703223d8478a9173000e14ec1ff884d059d0c3664e8b3317c10b3e6d083f51b21064609881910f050176117825b1d96213402e42b5a37e028422e84bb045e128c7c58daf08ea11c46b586911b4236ac6d3857d083a167a0e7c01500020d4426c41658aa20c320b0c25b0b123af20a4cbbd03fe2afa00ac00107a600540a485f90bf6113c1a28351071e05940b0843f230e14e20b0c51f22c607440b0830d107207dc21f828f095e34542f24165889e0e3c7af834506a207c40b2816984a20b3c14741658a3646fc6928131068214e4259825b080e190c1448318829300543338001071e3d7c1a583511b4a065c567823b13de05bc30889d282633ce4692816881eb146c0e8816103c101c6285876b017101768a28d950e82368a00ac001071e0f4c1a5834506a200542278509215e3c3c0e781bd037e15542fd851b08560ad476f831722260dd4144825a802b00041c78f5f07a60d2c1a283510cce32c42fc85fb08d20054315807101ea01743068b330b05017602e814881eb08ec07a8bc280e3146c0e8816102c9005628d8131071e12cc25780711e3a3a8c21f80890372430c12d8289002904a636f812905190ba61748699163105a68ae8168881f01ac030825e880307dc12c417182e233bc67c818319f90fee1369147011600ec8654361941a2cb459b816f16690d067518f1509690cf65e8866117810ba630682e9152d0c4e27d84f913b10ba61d682e885df3a8c3bc8fe1044a406c2d0405d8a5e1cac72a805d0a263bb45da8bc701022f3a02ec05d155d0ba600e8698847f07fc0f9420195762b6c570888d15bd07fe2898d11113d07ce5f3866917c907ae4d58669135105b659b8669166905264d0899b135622344d440f39e3201a43ce40158a3600541ba40d58c1e0dd205dc4fb09f22fba04cc8070a71017655a8aa7010225da00ac60f095e12cc2048eba8003000400a8051927619bc4af40498b46467200ac001002a199c3d38b5d0e9a18d431c837110d500ce1c2838314a9008632083551aa5005600086670f4e14748108eef00422f6c60c908716ba176c3a688670c720d4c00a803300922cac1968c44809336e46cb829d1aa61bf40f58d408067000433387a71dde219c1a990870a3a40840108bdb15aa144c063889f1caa1cac024844f0a1242bc27980330c8210e46a94049996243ec29440218cce19bc6318c3918120cac1bc8003210e2c02001c3a121fa227a000c001009224ea000c0030002008411c804900a20a6456c80990a590146001800105d2421c010904f0092014402e852f01331cb4352809914a6324c0b78c7a8133295c64b89752101017625d84cf047e272a010c04912760ba402480010726000c02e826d0b86012c2ef840101aa370c2858843192a17dc7c587690042374a02ec05d009243ec43b405d85d2012400081c3091243ec6e784d902ea411c0ab82ef088610fc6c18d731baa3724074805d0afe0522028c76918e5012e28e90208093000c000804905d2177c02581851d4e0a1c28d85c31cee2e3c1c9805101e612ec26880990176142c06080a1107626947c5896103fe0314276856a81e7373c58b896101e618ac00640d584da0e4c7c7828d02da17f469281ff0af102ee5c7852b0e5a1a9447f88d4809300041b082e9062613440248dc303e6146c25d800300962e3c28580d50132030447589610742342c09b80ba81ab13440248dc303e602340ba8393209e4114823815701aa0bbc0f0836f06e2360c6b981ff04ea03a42328779051610fc5078d131b3a372468386e51b5d07ce161827909122d742ed84a30c6a18e42538dd51b9209c46c1857f0402017420281f31b250c4e025800106c20ba418984bb00062e3c1c984d900a20adc82782870a561cdc37c833d03ea0d04170847905c50cf61e788fd067a22fa189c60110ce0c4a1f1c39d073e244a1b0c36107c618ac001804b171e00344b043e380020a641fd436186c20fec2278f2f05d2000c0258b8f0a362d747f28f43050e04dc1f143fb85d2373c0258b1687c714b420a873711da45ac46f436180960ba406d8dce86270d646de83130c8e23f2174caa90001)) (q (ReplayFast.packedGroup 6 0x1cac3c0825111d624741d7906d039e03041d89075003a08f41eb409180b6021c000405b8122000402d808f03ea0d2c123808900ca03aa048c01503da005400080db0116199c338809112c207c41d88287089e0e3c295872b0f0209442e288eb075e41b448e83d50a960d1411e41f18122199c00a895f09f6036c0e7c719126505a646188ef194624da048d04f00020e3c0b28001076a0e3c1ea80150002022c33386710a3e0c944b080910a222e3c0f8852b0de61cb43158001076a147c86180f503ee074400a808b064a2e3c333844f071e08fc2528169049a092c2fc849d051e11c4050884d039e23420b4c5f90bf605a412d423f887e12ba0f8c01501b5022e000808b03e235d400a823f000207c485c82871292254c3aa827883e300544a1808b047e1d543014091875207c2045c5fb000202441458e8506e2005411f90b900b643c415a88eb04e210241498e6d01150ad600a8960851700040488015047e42e414389490cce254c13ccb170a561cb472c88150e2109c61d780151292199c58b8d0b127a1bcc83681370d0502461388091011e016a138c001071e02441a581f51ca2393c1b885cb051a09866b085f52329094649e900f075a237a123c03907d243c211fc461000108f6177851b0b2e0c4418784b883e30eb448941eb841e36620e7c6a50b52084449341619d963d9c14640918cce220c00ac001002a3f5401a407193de19a44f84035839e00540008091071e0f6c1d881610b7a07ac01a900d00e20e3c1ed83b103e1073e11e8015000202441c783db076205842de81eb06e200d48068199039e06540d0841f1bbe4014145423d802a0004048838f07b60ec40b085bd03d600d4806808f03e3073c0cc4161800200540488351045e07ac1c783db076a00d48068749125a05840f981f103fd07ae00a8db0839f02e403e81eb039d08ee6628ce71f922a0a0f9cc0b0cd230220f8c4cf017107ae3348c0906be318a0e7cc0b06be31920cccb490cd22d1a0b6c669150230e468c8ce6806b110c01a414997c607fc56e40b9995619a465440358be200041c78015006a3eb401a8015000206640b68149087a17bc048838f01721a320a4c16d0332000401a8015087a17bc04882ef217217141c7834d220a166c1b8839b103a0a341748d49029105b601a8015233e00020b0c9ef0cd23a7a098c669198501ae2658cae806b17c4098808f087a04c400a8001071e01ac04885c5237e073c177835722ea17bc01a8ecb05b20e6c1da82390b3621340b682e8806b3c3402180350ae20526426816c806b19d401a8360826317c4000838f002a41d403581eb1a4a45d405087030a3610f421b8d1502c207e4765823d08aa13cc27a81f10262213425884bb029208fc3a441eb8002005404891bf071e09443b6828a80d717c411d8001002a45d4774806b0e9224b412380b5087a10dc047872904420ff426c81eb03fe07cc03d8800848f01ac11d8001002a45d421b808f0e52088426c8d0c8477000400a8ee922ea01ac3a4838f20ea175c28d85c5048e07e40fa8271087a10dc22a87290476136431584ae80d7000400a8ee9086e1ca465884d900d6373a123c001002a17bc1c7868c83d70c4c0ff81ea8477144c658822103fe14a40f5872b067a1e041d78658844308ec33489ef0996333a0e7c38f21c5066600a91bd000104d61a8825e81ab087c0d88374802b005406a80011b52073a06ac001002a073c09a8017871e405474481ef04da0ecc06a851b0bbe005c74e912f097206642574135871e40540f7826d076604d4003881280bf017c10f82f884130884167412984da0e3c09441cf8002005428d81cf04033a24136838f06120c1c182830b20aa111400b41cf802a000474483b3071e177c00b81cf07f6207c1ab41cf848e17e483341b1857e08843504191823e06aa04cc0ed046501ae5e1860d110100560008015013201c4333838f103e17e42fd81651de201bc035859a82cb0ed485c904f06ae0f5205cc03b069a3804104853b1d25026600a866700020e3c28d8099011e42e47b982ef1ebe17e42fd85f30172111c67684ed084e05940378ef700760824062853b0a6e27d20b2c34d1cd644c47c240b9a00a377c14740998a36199c00a8001071e07c42fd806f0b36165c17783b11ee60f54187831120a902564c68a131a622c72038d0ed2172023a037c81d162a1834549405d9e1e013200ac001071e00541ea83b500ba17e42fd840f1de101760388099010600041c7801507aa0dc4037805d0a360ec41b780951eb2134480b80230c36109c805819115cd02560388099010600041c7801507aa017428d83b5076e0e6c33380951e82428c31582390d7e0c6204ac015034e03dc000838f07aa0ed41db83710cce32c42fc85ed05221cac39680a11caa1a940d880950dfe013204cc001071e00541ea837100e201bc02e851b07620ed41db8667056a019c82a862b013212ec0e7409980ce146c04c827908aa1b9a038c001002a017428d838f07aa0ec41da83b707360dc433391bf103e098418b85f90bf617cc7a784f1086a109c1468f610a7221340fb862b097602e40e78e3f19620804379860d17cd01be0fb90ca80bb00041c7801507aa0ed402e86e3237201a42fc816480bb000400a838f07aa01bc02e851b018a109c18b8f9706e2402c050861b076a) (ReplayFast.packedGroup 6 0x31945418a451dd90f2e2658486806b00d4098809085b3133c3d5879a806b02443338001006a3ba404884890cd2097c1e5874a81eb0eb46bf4035812219a44f7809101ea00d416c86690ca62a045d790bb0d521a2c3cd80b887972c045188bae85b302b40558a2481eb1d2c048c09117da03d404882f8853f147c1928cb081eb024407a89d683b3296481940f5800202441e59125198633141e9894b05b20e2413283ad0a22146c2448b330a5624f411f872b0e5a171c2e485b91caa1b5472c88c710e2184c2ff8ae9076a430c19280c101ea0a7c0ec870d0e2a18cc429877116620d2c59d43cb800202441e543d3802a2e421e5c015224a252c6628b9114ca144481f432389fa299218bd12516050c3e8928a82849b13e41264091812200041918091002a13e4288852d0e5a396416dcc091ffa2d52143c52f0e5a1a9418b40db920a3bac49a4091802a000489282870122036c47a851b09f216b439686a502960c941e58997099e2e1a048c0911b490a1e27c828701b6183418742878002449400a84f90a5e1cc434582870c1a2a8480c80ad13061e6c56f4287802a0a1c4868eeb12bd024600091250a3612ec04882db06330c9426c42db8a5e1cb4352801509f20c641e982db2066406454243d38a5e1cb435284f906d60f2e819901915010ea61d48a270f2a2d8a1d4c6a51f9228921b5ca2502de2eba18cc01506810c5e85d8eeb11ad0c364648d311205024604880010722005426c82518a3614240de912b084e11ba048c4bb0a5e1cb472c86a50002449400a84f9017a0244306831706120eb459986990c56393c12883071a8e21141864307815a123a128c5c50182152c7518f611de646fa048c52f0e5a1a9439587811caa0004892801509f20a1c24d8961012209441838eed0b8a0c641b0c95f119a090c48243198e56395401883190b2e152a18cc3b1068a0c641ea435f960a3ff45524341921a0cf64af824311a90c8e8928c0a86330dac0f3431786163ff45504311897612b2187cadd099e2602185c983158234c45034309954a42ec50443078f02395428d898902d642b42788dc6860b34bc46c80b11221052e567814a85f313ec66142e986f60dfc5c9417982f21f9a16cc4cf19310036336800c82230e4c08842cf822e1fe215ac66f0f7505ee27e817a80bb0e5c02e4293869a1f8a093c34f024d0a3e25e88da85170ec43da428389121fca13cc4c11b8109c6336881a80670de4019425f802a045212dc34b0c4909661bd8282848f0e8468d422383c6088a11fc66908d50806337888e8253145c2f040eb89fa14a206ac39f07422aca04fc66f198502061bf837d14cd00060008081013e02be3378c08813f2f6c040c0010102027c3d3866f13de2c043338eef073e19bc6618c6309f204e442e84cf1951027e16f80810002272c3338ad50f4e0eac7778c450272080442e400181aa027c04080af17da144c0008c09100a2d52057caad156e2ad4288880500022a62052ce630bfe420483980af014a16cc2db8678813f24b407580d5013e144429687370df2063c000812884130824549409f81d60e7c06a80811606144c3068015013d03ae16f80eb047b183449d40d581aa08f428983a1047e02ec296872b0e6e395437c81c9026e269c84c83a10f92091c3f88329179a0f9c5de42478c022f3a11fc92d01aa08f411f86010a2614b43958e5521321cdc37c818f00022dc211fc23d0c1a22fa0a5c14b13a108f60408ae901022acc06a808100022a840e78b0084130dfc39687371cb21be48d3864d107a156c1e541cf873e073a06ac60101aa03aa0f8c51305be14b43958e5503e21cb472c82471dda311c7fe8b6683e327147768c3e81ab0b7c06a40058d2a0012075c08115a90356289852d0e5639544e58eed1889020604091910f4d02062448209002a020405d8c0901aa03ac17681f1047a14446c0800d0a5a3a643a9423d97e2434c5ac41f19202245c0f8892081d703ac1f189210a2208fa06ac601010203ac48e4081a09e020411e84fb002a082407580d50de21bdc72c86ed234e14b428889110b76253a06ac18f01a902063008081210d08f6104801504b208f44b181ed0b5e202a12cc60101d6257a126c8051ffa16ec271842e848f27144e68805132508fe00a80eb1226240448b88b306660dec3f2423da09e03aa104d04f01d624ea100c4cf18dd07c62888804839f16ec6c54193908230220c7c39f179504b609681d08203186419782b302021b6a091c395024606e20b4c805192503ae00a808101d62dfc0b4818f0f4e2f6c8438a3115a9063e0408db082d331ec075c01501d61e9c49681290aee33148698ce682532ebc13f8bb081d7020400a90871b6219bc6618baf181228c458040d5921e22c42af8904813f16bc77340919182230c4588ae51175022e0e98371013e2192040caa910b5016e6358c710102304a00ec25904be00ec04440158002007400a8fd4802f09b406a40158002007400a83b304da0e3c00b834702ba378c7698209031e04a42ef8f10802f000400e80150bbe005c7884015802a00040f6801d0ce2199c28d85df0ec63c4414380db0182080429581690e564174475401d802a000400e90b9224a0a1c045875521462e3c268819312c1007600a80db002a0004045805b22ea1d54048896103da0a1c227838f0a56))) (q (q (ReplayFast.packedGroup 6 0x294a10eca051f862afa0ddc273037507c61bd837916c906be28784c50a5606368b587368317184c206414986e60db4172406f84923b4202fc05f00020f14037411396fe3bac64940db920e42ec4674095877606ba02fc00100be01be08a84c50ce6135c6e7405f80be0004037811512c2131427c809502262d2406d8ca31abe2c0a089c0950a1e1314295872f0d3a034406dce4f18c9034609e829e812b143c262852b0e5e1a7404a850f098a14ac397869d19ce30ec5a4827919a214243428c65027a0cbc207409580f230ec19d80d1031604ec581406f800201bc182809514f228a42878805150902561f186a50e5a229c66e406f92c2097c27c84c50a1e14a439686a50475017e04a8001022a036c02f811300dd0346068818c82270ed426283910292044c86785c0829313145d78523015a37ac861411389f21444262852b0e5a39640c1854704f20fd2037c4f9000204541b584c50496017e02f8001076a04541c8806e81a3062c07b81370f8d01be26285470b81017e06d8001022a13e428884c50a561cac3c08fb506d601bc565825104da0ecc3968e59072213e45808abf070a193c2d886df0166017c1ba80d70f4901be27c8115098a0dac288852b0e561e0419a8e4f098a0dac5598b330c561444295872b0f020eb432b8b01066a1cc4345872d1cb20e441ed8abf070a193432780d10b6201bc1a281130142039c03d8148822714240e082910226089c10e8f6c81b7000408a84f9098a0dac08a84f90a2214ac39587811f6a24cc1d888eb1c9e0e442a38882812b0c2c27c8511098a14ac39587811f6a025400080db048a0f5c18580951c9e144426284f90a561cb40f88eeb1501091627c8511098a14ac39587811f6a05bc81f830d16e5036e27c852b0e5a1a9406d828706822324699890e81a3149c397869d0e621b2c03c87b70676349c168829d048902561858511098a13e4293872b0f023ed404a8a4718c605bc499409581a20ed41c783d506160d1472784f9075214442628523012a074c03c80c11a4d0ea6262851111aa34a4492430b80020452068c001022a13e428884c50a561cac3c08fb506d603441d488e302de2b32068ce4f11d60344185440f9cde1e0a204ca6f18890f6e5808aef04f22afa1ebca49100a28621d4c36b1f6a27ea1b5c3af17590cd67da8aca861b13e40bd88a70e5a1a9485d83e90e8e34cc5d7417b889a336a025c3ab175900060be89d7006a05f4000804b06d600540bd817d061a00040bd817d052e43d400a8cc5172221bc574873919850c361748ae9189e144c1d087a282f700d40be8c7a82f30df427e8513074205ec29587b302f2342a025c6670096095214fc079066a062a01ac001006a0f5c14f4035806a05f4098429f82fa3312035ca651f86309a01ac00107ae05f466280350a3e00041d9817d061a0a7c19281d11a9604dc19489d70a2214b4397869d02fa0004035894b031601e459d8b3d10a50c36288801502fa252c5c8903f14c900d600083d702fa33141ed817d0a220ea4395817d002a000457483910f0242b4186862b00690f6e0be80150002252c2888297172240fc5748a670fa61c821d4c2f90a590dae753800082fb0004753817c868323247e1890283e31a9427c81f107b628a20f8c3a9068105f60be898100020dac289817d0096199c00a81f086d70dac0be8070880f265c85d897087cf0dec5f9436b82fa005428981f1932e20144f7417d82fa199c000818503e21d240be41f182fa199c000818503e10d861a58c6c85b317642f441f183e205f400a8309015a144c27c82d901710c4605e8d3e86132ec43348bae83e31d540bec1f102fa0c24056824d16010c2600a817d154107c6475817d82fa005427c85130a5a1cac39b8e550df20c242898eed00020f0487a81f107421f24410878d16b50c260be851d10520002150c3e7080d05f627c82a102fa1cb472c8015150d092e2888aa11dd62c020ddc3b91dfd05f6053824b002a05f43968e59037505f61c8800107661cac72a8781002a05ac8568663026e18ac139830902f90c361d9866304e61e04856862b1caa05ac09b839102fb05f489543098766198c1398391002a1424895424b89f2092c150d0b50a261022125c0150e5a1a94125849b061211441b5424b8e6e1be400a824b074237ec1e6424b84961cb435280150e8d092e3968e59002a06ec3958015017a00041868acf07661cac331836d07aa1e0472a85490542144c77680bd04950c361d9866306da0f5472a87810a920a842898eed06220054125c30d06c246fc125808e861b144c7279023011e46fc143830c881325342964327842e0c9c7d843fb9ffa318a0ddc3fb19cd060e61c8ffd16c105f626c81ba82f70df40c1817b20d21a8c0be86bc830738f41be817b030641a21acc3590aea36f2203c94d2169100639686a508a50ff61bd89f687f73ff45d843f5870a08fc2dd8b9a8797144c1e543e99f8642ec5b043e78a2642d21edcfc321762d921ebc51d105102962be80a484a30cfc78240358a36113c2848251096610ec25740018002449401a4091994e42ea01ac09103e600048928035198a00d4048800107b600543338bb10e9209941eb8ee915050f5e1c383d70b76339a1edc091006a00541ed43e3a10242ec5d943db8eaa28c45d843d7a17602c48c243d38a26) (ReplayFast.packedGroup 6 0x17f210ec14505fe2cba104c2b3041e3b640a282fe835f06bc66a41df82ea077a103c2ef1b29001e003812a83bf45bc2e841dd86e20dcc1a4831c821f0af40878fdc83270ebc72a8781006205ac0608137206244240c941db81ea1e120dbcce30c8a2b4c6d741af898e32920d4c3c5023a30d20c9c3b9064d05fe2828560823b46c45a0410d821a0474011417b89a23daa002c005021105e60ed81dd0d2d05b631889c0827b3ed44e0412d8a3e04b209dc965066e25a2098c36d04e644aa094c281066e1b4454a4123856620c2068c2631f89016e1cf832b056614f402d40b18a0a02c40db8986813f03a4049409d872e2022040c12900960024035c09f18f5012e035806f0fd6012a035c009013a0004035811500de00240258525064a0202025c001022a012c00484c515d2313c17c8ca28103330c0988c268097012c0688080822713ec8d340818102002404ec001022a31ec262850f1986309c1ee833908b50206037804b0a4a020439f8391064a044c15b833f051602741288bab0245044e00488528097044c0048001025232dc02584fb133a0b7c1f78c2882534494037408180d60204068c7eb00dd020611c80010012020465b804b80961cac72a80d082270a4403740d198f606a45744081847200240008cb700961cb40358a6505da044a035c239000200240358cb680df01bc27d8009198501be0948009198a0344040800900020e8c28883c50ce632dc262836b00961d1449e872d0e6e18ac31885c51cb21be45748cc3189e1e841bf840d234e0eec61387b30c2616c41ca82b7065217f41718a2300de3e6a068c009198a02040688009000232dc025872b0f0231ec7da8e4f189d04c613c8cae81a300040048cb700961cac3c08fb5189e00240008cb706d62ba41dd8c7b058e214a040c009064603441e2800904aa000400480d1196e331404084c50746144426f40d180120c8c0688129801203e2068c00901a201ac63d8a6500961cb43958781198a3ed4089c38d198634b4627406b80961cb4352806a81f304c466240d1800203e202dc37b073e0f1a004c00900b6199c00087ad210e19bc66d84f902522c0202dc0090cce016c843805b0012199c0c2800101a20454262800909f22b5402881ff17b50346892805a8123199c691405f83d2083c6c7405b80b60024000866706121e9c06884c500be143c774809082232a043348a82812313e408880911505044627c866901222a0202fc7a70612034416e811107221d2409d84c50cce13e402f8755015a14a442e8731074e1a2c632905120ea066202fc13b098a13e402f41118e921e9c3338111071a044c35d83d2822719a41038a451501044626284f902222a0c6948c3a822319a41d78a81190630e2068c2c90225016e02d80090cce13e400087a7022a1d54774850f098a14a439686a50476131428787550a521cbc34e87a70cce19a40b68d390e06318c068819880bf0ebc42e405b8002002416e84f90f4e1d2402f8113098a044402f874900b6044e35c8cde80bf1d243d382dd09f20b24262805f02230ecc13685df0556030411b852880bf1d24164805b8276131427c81f307562172025c50f14bd0026004804b00be016c1e1852109f2000408a84c50a1e14ac39b86f90e5a39643f5817f052a060c3e4839f05b63c94399831b07f6044a004c04b00be016c27c800905ee000408a84c50a1e14ac39b86f90e5a39643f581111812064c445809517e9016e004804b00be13e4000830b0a1e1314295872b0e5a395472c81a9150e13e41cb84c50a1e14ac3958e550352016c1df8ab282272ebc2af8b7082231314287852b0e6e1be40888ecf1c76318a088c39f0f92431c08981111d9e30e2089cecf168d016e262850f0a561cac72a81a902262c02004c0090096017c27c800100b605e453a850f098a14ac39687371cb21be40bd8ea7027905ee0c78a2482f3016c1e1817b114e1cb435284f90f1a0fa202dc4f900b629d428784c50a561cac3968e551cb206a414e405b82f2016c20088a680b705e402d8243153904f647c8a148013012c02f800109f2002408a850f098a14ac39587371caa1be40d4813d0fd61e3450383bd06fa0a54566413d89f2143c262852b0e5639540d487370df22c0417b813d146a077c51f4009822a13e428784c50a561cb472c91a70b621cac72a81a9078a06bc3f5878d00120dc41de883306b106be27c850f098a14ac3958e5503521cb435281af05ee08720d7c4f90a1e131429587370df206bc519839f0f9228f20d7c4f90a1e1314295872d0d4a3f0c0d78bbc83bf0e7c3e4413d89f2143c262852b0e5a1a94134895e8227143c262852b0e5639540d487370df20e7c863820880b72bdc0bc8a768097044c124824b0096017c00084f904be131428785290e561b841e18227072e179c3f585210c56016c5ed813d04bd016e3f5825f098a02540ef884709aa189402d807b1a6a10c46ae413d988a306409e865a844f1fac27c825f098a143c294872d0d4a294c1138fc91835012e025811384920c2c262850f0225012e124830b00be13e4262850f0a521cac72a8ad51fb20304361804a85471cac72a8ed918890a7e1db82a318d90a764fb8ffd140d0a461de878c850f0bdc475425185961282125c2491275012e56a804b17b50926892805e848b012c48e4227951e)) (q (ReplayFast.packedGroup 6 0x447982c685a70b4c2e940978a561cac72a872d075e24f4379803102d619dc2d3857d0c5a12443858f5b012e108a163c2c713020b7429589f10e5a0ebc72c893d0de615f44f78997071208fc32686770b6a15643ee42c789f613dc4f042a586f62eba148ca0911de40cc55240eb85de03aa13ece210e5909e613c89ce82db12243228daf02da27c20fdc2d9072a08d415282ab0baa07ec30f827c850b101c4eb423586e608d42b3423d871a0d820f3c29112c1075e1618ea7039f073c04081d7224a01c20ebc081039e05f40ca8029050a075c19f82b70762260411e8e5503ce436c46141d7839e075c142429b89f613f44b94285810205f4014898113823b6472a823d8e56089628783130a59075e19f83b12291073e1128081032a00a44c089ef0e0222fa0bec11501f3073c07c8029032a08f400a912502fa0f4c89280150756144c27c860d050a243c464891107160f9472a878103960724856882f053604dc31581d7058d0a1627c860d067905f60ca8029047a449400a817d0eaa28c4184417d802a0654014823d09f21834486819509f200a411e860d02fa4024050811907560d341c6826512be3ff41c485bb05090b1e1198904847b0b1c00a912506be0ba411e851107ae23740b78aa287af090c81f88ec86bf449400a817d069a39ac08c9009014245dc150872b0e5a1cc43c08e590d161c8c1af83ad105e171407380750356068c2528cec85d323144fb9019140d03e60e782e9224a03e21e9c51302220c243f7875485d300040ca82e907ae39ac27a83d287af08e41e9c60d12950efe632866918c50eee667866919a10ba60148ae8858f44943a442b1929a410a14cc08113a90a163b9877b0d2e1b4c158918b0509073e0e78114847b2c1455282431411073e0ca81cf047a0b1c337806b0532097c5d742c7839e08f40ca82e904be13e430682c685d3073c11e819504be144c1748ca1129508f60e78195047a01ac00a8b7f053328c4028423d800208f426881cf0a260bfc63d83bb05320f942568c948777324c529824316fd0ea61c5851320da342c2958e9b00550bfe39e8000847b06540e78a8b0479073e014819505fe2c0400a8ae9039e2a821acc26520010d0656a866f16010cee27d84fd140d0c8e26f823b07f90c1e27e84f713fd0bfe0148ad485a30c1c5744195977a027e168809f181200a455981950a262d541918a3305fe2d5448e83278a2640fa191c34d17da201433390bd03e5027e057802915662f6c1688c09013e0c6e43d8a32813f027c39e8bf4813f0b942648be28057015404f81b2800b00ac002430d86f621b2182c14508510bfe89281f2832b00542308e4f032902be0578bda85cb13ec3e24181892636ba014c18100520b945de8bdb05fe0ed480942ffa1720be68bd819485df3a6c82542e585ca4494172802903021fac5db4195832a2ff2172c02900de269a0cac6451b5e302c3188bcc805300a40ca846105c900a60148c3b0052065412f82ef002a45ec0cdc6451b5e18c46084195832a00a44924195832a00a4172912505c506560ca82ef05ca42e4014811505f2143c81f8b60832b0b9417780290b1a0e441da82db06a2080c18286b3032a0bfc7504195832a066c3e34305960e2c7c80c8b1a85ff17ec2b842f9942e28fc80c8a3885df00a404089b485cb00a40c08c1885c730ec3348c3885b70ed46a542cb8e5a0a3a162c93b0e4a2dfa13ac725175d08d60fe823480531fac01442258102272a0c4c4c5139500be64384c318dd00a60178181031200a2110c283126500a649d8c9500520eb4110801504ea1e9c11242758c560fdc204422589fa1afa110c7a70052144481f8b7e8053062401441eb897a29b20c4c3b51d0900a63d38a53192a1a6c08c90c109ce397c33980290c8a10246d74029a01227ac08c90c109ce397c1ca8e3f038612240ab9045208e054c1b78f3f0cca09d402082251bd2347c6bb8d071b1a383c0148b2707e62c92017c189030200bc16582db02220ed433390cf006a2b24162833f044213540cc86b303d6319216dc669150219a433380351592045419f828318c50b2e0c081890f4e00be017804b139500be0258971117e0ed44f789d70a4640648b18997010e452c728802e84f33ed44dd4189831208ae0378070831301bc13c8001022a22fc0c4822b059506261d684fd127a2ccc2e385c90c5a27bc28884fd0a561cb435290431f92062213cc06f000213f446189db13ce143c296872d0d4a3f2413c41898a2213f4295872d1cb224f41c5823f0c9a19dc0c442d3898a12f44f142cb898a27ba004cc29001226da13cc08113e506060c08bbd030224743f581811812302c13c8a3305961a6c168c081134d0b2e60484fb0aee2d5213cc16f17d9060613c8181030719bc61c418184f2060412f839f0e4e30e20c0c279078a06046b786f11cb2060c613417f91aa25040bf894a85932e6c2648b86858f257c48681cf12950af6339885084f30f1413c83c50fd6029a14ec39f0e4d0a5627e88028523334454190a717610a2e5d7904b15010a0627b8ee684f719bc54042798fd61e9a12ac4fd0cda0e8c7234251950a2ecc8258962849725547da892e849312f4659423b89fa343a0c8c4d1032108de33380bf0f4d089e15983810de2089c36e82d2844f1bbc37886971cb209ea102c2051f5e) (ReplayFast.packedGroup 6 0x144c1648bb10a5612dc5d7837f09ca2dc20b9c019167a2dfa0a3c4fb09ee2e72074d03f127501b61dc817280a7014c48680e900a623543ad8147070e144c295872d0d4a39640cb8d690af6184c3c780f70e56014c0b6806d12760d3c1d981070292198c4b0419780a6257a074c05301d1051e0298b16820f0e341a68fec80a7014c1648197064e3a9c5808aa1016f28141218ae880a71d6c00c80530766041c289852b0e561cb435280b72086051c0f3828b096e0e241908a4682e7085c2b641478ce208f205bca250eb6041c289852b0e5a3964352872b1caa014c1d9838d02da00641a78147022a02345d7838b1fa242044f68e630c9e0dcc15d80a101ee184c2d88b1105ce178c11181fd016d051e00c838d02da0d3c76c8147176212dc5b841478a260a7c5b841079d4e28147538aa1020e014e3ad81470a2614ac39b86f900a620840b941479d4e051c288819f0342204450441a190220ac20cfc8111549051e0a38aa0821b07ac53a4109821a2e8a029ca2510f62dfa027ced916e1006600c90cf0211006600c895f02da0424090804f00da006449d834d0976454c3098ea700a623ac2898b8f033d042600c8b1700d9006600c90cf021105fe851802e821305b400c812100da12ec02780530212144c0bf834d22a6184c0d0903f1501068627d819f9d5a15ea0bfc8110ce602f46db8a5280a7013c0d08b7e804f13ec27e8a26803301b425d804f004e3a9c0b6817f072a04640cf90fb069a0ecc73585910526014c1ec84e909ce3cfc00c85a506e6136c16e417f80da04241648513207e065a086c4bd173501b6027806d034224ea036c10d219e013c75381a100d9051e8218a0480db01b410a851302fe051c289852b0e5a1a9450d82479f922dda10acad7153627f41218ad0821b013c0d0810d192506860f7816c821b042428984fb0a561cb472c872b1caa05b4013810d033e013c408867316fe15ec3098215011a091c0d08dce848f067c08c839500a640bc0a4836f00763e940f185371cba177c1574215822a3b641b0419f82320e5415b834300a5043608485130eb614ac39686a5021a0a2a0bfca5520862e02086c1090a261d6c295872b009e009c0b983b3021a05fc1c4904306420c3a0bfc10d02da0d341c685130eb614ac396817f1fa228920bfc75b074e41b406082ed07660dcc75b410d82da0d341c685130eb614ac3968e5902fe410c2bd8613148e04342c3417f82da2dc415b810d00a505ce5bf8147a086294a084c04f02da3a9c0f78ad4820f410c158850d1051013e02790cf020e32c4314830d175d041e1e28ea701b9013e0278107074205fa083c04f01d33a9c475404f809e08e46fd886c814f130c52d404f809e0f14753816d0676029c1e28a0515420f5c12a85750e3a2c0a053c4bb02da3b5c0908b01020e2814550832922da184c8a9404f9bf6013c5c78d691d4e23b4100881111dd013e6fd80a7009e14441e28ea701d204540b681470aea1c7450482b1154903a66fd850f009e029e11c8d68809f3a9c19d83230a560e8c084872c804f05b40538343069a0ca475380270976013c08c8e6b034a13d409b80dd01d210a462240e98a26091c1bf82a481bb2ba45808ad51542036e86988ea809f009c25d816d014e0d34194804f0a26036c09081a5026e03a449d806d02da04840d28137102219cc05e80dd018211ca06dc04f004e05b4053834d065243ec3ad85132116182a027c16d014e0d341948ea7020d009e0b680a706860d341948ea7009e144c0138e6b09ea14ac3968e5906622cac40886731a060b1c03e88f0804f009c0b680a7069a036c26882851b9d036e027851302da029c1a1834d06523a9c3ad852b0e5a1cdc35286f90c162cac40886731a060b1c03e80da809f009c0b680a7069a0ca47538173009e4024050819f15ae2a6c1268ad0833f20ac1e786f70dda204415090a115d905ce0b684d11b49013e0b680a7069a3a9c194804f0a22051c4088ad8828f3a9c19d83cf0de2042635288110521041e50284fd07ad03a66fd8246809f0c1c29587370df20f3c1e94027858605b4053834d022a0d0c1948ea7052e204433986451a0636bc013835f0679009e19481751b9e1f340cf8d831ae603a40278493004e372474e8d9d05fa161410a86c50d8e1a4c17581070212051c27e845d02e60b921ebca0511d62b543448aa087a72a6c32488e486c3310462484f708121d9a172cb2b0a1e20741d08d0b0f660514172435f86be31146cd8c9486bf0f3c3778e551db214c463287e118c50cf65818ad515962c04318859c8663144c22d852a85df051412341738a1e0bbc295872b0e6e395437c8ed902e63112177c82b0a561cdc37c817315a90ba60218fe285cb0dec58442dd9e0a19ca086c2b702b206ec08640a79e0a204405342c78e6e1be4163909518dd0b1e5628b69104230f20b9c2c7079d0066804801913d605ca163c57506620b9463141d798fe3ed461f40db81b624e20b6c1d70586073c73b816c850b2044339416d83ae097c14282c3039e20440b64285850a012c16181cf10221e9a142c04b0cce075c1618fd5039d075e16181cf102208ac16181cf10220004163808103ae16544eb89ef0486433c4b841d78002075c16e82c701020c4c295872d0d4a433c0408284858f0b0c0e7881101020b0c0e7829703ae)))) (q (q (q (ReplayFast.packedGroup 6 0x13c02d807f2172320203fc04f12a604545368b9b0a1e40fa02dcea7009e254c5cd8a6d09fa39245fa404f80b6013c85c873f018201fc162807f06fa3a9c014850122a21a943788d6f181101fe02790b914a6013c02d8ea7005223543008093079e1bc43528e591fe60a2a027cea70052016c1e1852503a60454060828f0e5a39647f9804e80b7016c06584fd00fe42e4753802901ba041c2888795021a40fc5bc410d84aa2e2a083c107190901fe065805b00fe04342888141207e2e5a0a0d17b02820a0c5b54141a0961a8c3c08fb518a904366658b9f0a1e1d44821407f9d4e00a402d891912ae01fc4854107973e39245fc40dd80b6254a065ca6d00b713dc02d80dd0196144400c80f7a07a1402065c00501961a94396828f022a42e464a40dd80b613dc75380290a021a943968b890052140435286f106fa35bc60540cb8a0224a48538b6480b745ec02d80cb2172294a065c4f715061444086852b0e561e0408a80b79f6a291a02dc5231cbe3a9c01480b70a2228a4525805b146d02de7538029016e0de414040b7873e0e8c51b409f86f2137a04ccfb51c960542049c32b148d01fe8bd8955125e076c12540638a4e1cac3c08c931dd6024a029c631148d013e540827512bd00667538028800b013c0318005058600640148053016e2c02029c2c300a60016002804f00c71cf40b6402b975e2dfc380890c800b0b0c00c817d000a130c031809f005602641c4850f01ba01fa04cc4c3195101fe46a8ca114a500ae161801902fa00142618b86800b05b4027873d0472013c0b6873d058600640be850f0a561cdc37c872d0d4a027c1d58d0b02821cac83680cb0192018c027845d02da05d403f818f14a611b4015878f0aba2164002407f87560b0c0b68175144a11b401581b3036a205c0024063809e0b0c0b690a3003205f4031823909860e3404f83ab08ba143c0ba809917d6184c03f80dd150223542bd86af21b501fe5d78a25071601fc7314099a146130c04c80dd148e366c18740dd827e251204cc2390c1a2432031c16d009e428c11c82c3003205f4287852b0e5a396404f83ab05ae05b41c6804f214611740ba806317d6184c04c857b12bd026648788c90f220ea2031c3ab1a16051416b893500c61e4c1d4404f85860064014817d0a1e013c5508b01100a2ba2027c04f058600640be850f0912027c06e80991ef612f44ca8701199d03760a38a8b10be252204cc2c30032027c0be804f0a1e14ac16b873712761be40c7890c809f0b0c0b680dd003205f404f8099009d0376501875a813312240848f7b097a28c4657404f858605b400c809f0756013c0be848905ae342c46a813709a60a4a031c3ab1a160b5c0a288cc809f0b0c00c817d0a1e1224014804f1dae041c031404f89fa0b0c00c817d0912027c0b683ab009e0adc1a180dd027e3dec84b8d0b0e5a1cdc09b86a50df21e3c0c780f712760e3404c413f8b7e436a06ec4fd0912042416b890c80c70b0c029c01900522a82027c4fd0756013c02983271265014e27e8489028a342c1938f7a809f0eac244810905ae342c0a289048033013c0b68ea70032018c029819f1409014e09f8053022a013c7538acb16020e74393405380c6013c7538a0502da014c22784d102421424240835c80c7018c08a8ea7009e0374550406380a605b400c81ad069e0484268808d034e39840318085004602f44d2413f809e05ca083d04311d50376287903f11d5024e0eb8c7680ff1dcc3be8e550d560724015ce55039605e4015406d99120514623404f82da0064027819f00da045403f8093151213ec0cb8bae812701fc1d0804f00da04540b68053024200640cf8395069e144c395872d0e6e395472c86f91db2072c06082d901ba1f44322845903f60dbc7eb8613081a20845b9407f809e01b40b680532146144c03f82df02fe14aa03fc04f00da04540b680530032067c85182a280db014c17f804f84720064029804f00da39543958a8880db05b41d083c5069e144c0908531027e072c09b80c100fe069c0d182d909a20214041840b022a008c13987d10ce619140c08dc8809f08e4544804f0032144c0b6872b0e5a39543528e5900da045476c813f188a00640b6834f00a60484083809302b2052209fc34f027d052600c816d069e014c090838d020e024c128857b0c262fac525904b126d01b63958e55009e00640b6851300a60524036415989f60942036c06d011a13441a78121034e398409b815b010a07240e3816b00460e9c0608c4904e61f420a4c05302da1cb472c86a50e5600641a78121020e024c1288ffd129e412c534409387660e343c08e550cc6152410d80dc809f144c013852d003205b41a785130e5639540498115009e04fe15b83b9042e2c840ac831d236a008c09b82730cf6071a049c72d0d4a0064161816d00a605d4268806d175e024c083814881271cb4352872b1caa144c22e813f074e07240e58a25101e024a09fc4ad16e9024e02a813f0125065e6318ed91caa1bbc41041499702286c123890681bb08d430e814880a73a9c0298197078a03720cfc34f072a0adc59081bb02b23014011419780a605ce7538019167a2b52029ccb102e60c340b98019102205b40298a03167a065c59e90fa832f144c14b852b0e5a396464a8c930482144c425872082e700640b98811028e) (ReplayFast.packedGroup 6 0xc088823900061d54001830920961a9439680eb017102be00187a6805f143c017405f80061e9c00181f300be000c0378667233e01c202fc00300de01c416180af0722046c33380870406000c7d6819906120efc359805e815f046c3338087047202bc001819902220c240f483831be640ca08dc00300de02bc001866703321d24038889f018e1ac435a86a50dae046c184904b029204441df83911f59046e0018667071e097c7d6819f077d03ae28784c30a5102be001875480db14248e5402f897a03aa001d1250cce421c028866706821d340c28b5d219a0e6c057862b000600bc00a8b7f146201aa017c115005e01b40ff40038cde0de408d800283430de419b83c680db137427d806d07bd067e19683ab0411060e0c18c18832f31bc3378ca8831f0e8c4f7817d0449060602589d682ff012c4c0417d87061cb486f873682e72b540e68b0082a7083c159832d02a505a627d837910d90566000829882a70e9c10e411d878a04720a7c27b14a5053610f81b082930e941ac414784ee077a089c14b0e3d040602d829a81f3122407c40fb8cde044a052c1951775021616181ce81030b0c0be406f82ea01ba025c1750095016e0ba808080ab0e14080404f8cd6140a020c3730629009e81e8fc8803f0214892804f010a007c02090a31542009c5c881470a2614b4395872d1caa1e043528e5900b628944078bb113da0ebc34c803102d642b407d80550149051e5d7804f809e051c0a482430a2640fc4a54149809e144c0a3903f12bd051e0a384fb009e021402090a311aa1f6c06d830e828f021402090a31501013e04280412146007c02791250109013e581851111d640fc502404180822e6c027851309ee01040028baf0fda2d8207bc383028d013e00f8aa1008302148928041009e03dc43f8ccf19a213ec06d40f78082007c57740dd8a2640fc536404f92a6010600f804115ba32a42898805193101060278085008213dc00284c901ba07fc27b85130a4e1cac1c880f7070219f460483b31ebe378c673832118c503de61c883701b63d7c61d40dd800a1324042801f16022afc33e8511062d013e00f800511d6249428990610cfa257a020c01f000a01042648add01ee307a020c14909ee07640208513009e19f406e4149803e001446a838711d624940a3c4f7020a050207bc4f70a2603dc52d41418a2609f429540dd8a261d6c5408ccf20821402042c08516fe021400f8ad501ba144c0b440dd810a31ea06dc5130c1a1c82042c0851722036c289808509f203740a0852d06f213e41d085130e561cdc72a86f90a62072c8348137018224345b88329066e1834587902916a9050627c85132116054206ec08500b5036e06e808581b60f9c04240db81b6021208dc32b18c503d628880f4810b046c042801f15d20e840a08a630c261eec6614141800a007c57483a1184e32bc0a082b51985050630c8cc28237046c1f3811b01b7007c06d8b00823732dc00f8ae9198613ec08d84c31931046e1bd8d68821f12f4657410d8b56173436c8758820f106414740f587461eca074c4f90c1903660a7810e80c71e14358872d00c614aa042c08516fe03d404280d90a2603a206cc08501b103d65298085820e021443d801f05a20c42042c0f50a26041c27e80850a59041e00f88d5017a041c002810d142e287c1bc8bf2821b0dec5f98a64820f0b4469f408589fa1cb4352808511fd03d600f88ea81c70fe423f40dd803e2a8206cc01f15a9032e72a878100c712340b5405b800a2d82021c32b05dd0106502801f8032449400c83c30a4a007c00285210c56016c1f085090236045472f8ea70e7e12848b1902b03ca08b41e8850f2216033c09b8f3f0082010c79384850906112427884bb1d86125c178867f0b161cbc118825d00c5016e00c83c30a4200141cc873f01b20f0c82283c3094245c40a6805a810b3b344a04063903a149a02dc5410582341200cc01900b642e408a405b803e006408a84d1089e055c2158005208e033c08f904f034a069c180808506a5006600f80192146032c0318ea722f6016c01440638196006400f90a31d4e45ec01484890a1e037416f802f00c503762bb809904fe13e462840cb8032007c41f8e3f06ee428c753917b0a1e325438d8ee680b72dfc04c8b708033016c00c850f000a032c5b0890d0f2a2e42065c4fd000a24445ca8b6501271e24296405b944a006600c850f207e016c8bd848900a61fea02dc0190a1e40fc5414019921a258400c805b1f6a1e1407a8ea71239016e8bd8932809f001451e401f803e189c02781150a1e3a9c6678caf01261df43768cb100b6149c08490191ef5024e7fe8b9a809f007c25081370786189c08a85210c56100c33f872f051d007e00f8953009e333c65790191735013e00f8ea712a6013c288805b969e2fa44028bf6809f334c5cf8cb320322fe200fc04f000a016c75380290126045485c81570c4a19cc0a98117003e01047964093805245ec25e851109ee149c33e872b0f0201fe7da8c6280b7016c03f90b9045231fc49f8b8317be406464b407f822a143c25e8ea708ae00a202dc00503e2016c08a9047208a08a482780c1073600a403f83cd0de21bd472c868b01c63fcc5d980ad198d01fe03f896280b73a9c25e850f09ee45ec38d805a80ff2484266893680b700140f884de809f)) (q (ReplayFast.packedGroup 6 0x2fb203bc003010201dc051809d017e03745a740bf821e097a04ec109032a027405f40a380ee02043ad800305ae030c0a5800301d21d6c16b889f0d621a9407586b70f0e144c1d586570b8e031c7e3857d1cb2007c12f862d09161ba466781eb10fe420473190730146156438740eb801229c48258b9f002a1d42061c003097a097c00f814a80ef02040018077032a246448f9151119501de040809f000601dc00f813e80ef1d6c03b825e8103045c001804b0002045408d810b032a03ac08d80031b3602046f18bcc810306540018cb102360ebc0408be910462f545fb826f01f6103434c86bf0b6e16cc30a857d0f9502060ca8003018612f4083808117b9042e0008115075e042a08dccb10012000c08d8195181a041c5fc411b8012000c074824905ad045e0018001022a045c6cd813f0246046a09fc001022a000c0258085117a22d408388c08247378c499411b80022524001895f1ef61f1449d4117800204544a48009000604344aa892112c6007c083828f097a0eac1cb89290e5a342c08c8e59028a24dc6f18d17031624fa088c003009606544cf879512cd043e0ca8a33013a2fd203bc3ab0006366c28989331ef201dc46a8d0b0de6249409b862b046608ec49d410d8006012c00489db135603a4461410b800603a4063810f196241b2081c0091605030e1d78513000613dc25e844b0de641b449e8f5b0c5e030c08640eb9342041c4d440d58d4a0e0c5a68677020502fe0ca8003146a041c51640b98e52045204fc00912c1020600184f9075e144c04f40518012302a015c4fb0c1900260158003001200141c9801500a2179c014405180122044015819500a20e7c0018009000a097c393802b032a257c580800301d2330a028c02b032a4494040893b00a22b52057c003015e24ea004c00909f6035405f802b017200a4001804b000226c445a811521a6143c4c880270bce0e5c4b440098012035601580b90052000c06a40b980562afc05f80b901d60426000811481d70e840158003001213ec5d689b4801300ac00440b9805602fc05c80eb157d02e605c8003003e005402040b980560654001801f04be02fc05c839f02121c9c5604109800603a43808c2881f317ac1e08fce81ef000c43d8a3e81d7000c43d8a3c81ab0bdc00f40bfa24a00ac60c40b98056249204ec003097a03da049ceb5003d024600180118022007a045c001022a143c11c800314a624ec0498c7a80ef000c4a980770d4a0b2a000c0030002005400f40438006007c4c9904312d500ae001804b005602441cb808b008613ec8928003002a097c45f850f020e272c4ef809d0bce14b40c689a6813b42bc89289cb072e26043808f0f134e09b40f187d08123022c021802b224a000c12f89711396089439687371ce221a2045c02b002a02440458041872e02741e085dd1d2a01047b7408b8122010c001802b002a045428784fb011602e405f852d0e6e1be40a88a4709fe082c50940bf89f6000c013887b05ee2ba205cc02b04da005408a850f0006252c1f28e550fa2030486c82868117000c02191250056005408a850f09f624ec0458a52812300ac05c80110122010c001802b002a045428784fb017e0a74519802717d902fe021802b002a0454001850f09f6235448e839f02fa14b205cc0910006010c0158015022a041c05c8eb517ea21244a940b98122010c00180d5017202fc3808a05213a2ba205cc0b9008502fe001831b156502e6001816911d502460018043224a00ac00a8115020e32040488eb514a502be63d80e915a902460019125008600ac00a81151276143c27d808b804e31ea021c02b002a0454040804301160bdc604408b86f2000c6b786f70dda2d5c654404381020de40018015022a143c4af8b010086318c1de80031942302443d8a81013a17ac3a1814d1d2902068928c92805700ac001801f224a272c45f899721a6275a038c25f003d01ae27d80030489017e524880d18a1014627d80030c1900ae001801f13dd000e015805f000601c41a04003800600ae03887a68007199c0c2802b000606540388051113e3954395825f00d613e407581968057000c0388183102201c40288003032a227c72a872b030603e40b685130056053c08c8395010202841ae81c109ea14a40358a310211020603887d700a100ae0388051000606540c18081027e00aa038c66700e235d40b64071a24a000c171405f8006199c05f8028802301c408582cf00be004402640718ffe07941b7839703720d9c0de405f8a46045c08582cf03c2022a017c349042e3c8c18f836502ba1d72001c0030f4e02440018667077600bc02f807101720244001807107760b0c088812f09b20d8a02fc0af005f000c017825f061206640f4805f0586199c2ef82051b2102e677486cd0e920f2c1df40af8cce467a017c0030456024400183bb0eaa017c1d986671d42044408d802f0611024600187a700be024405c80af232e017a08dc05f0cce1bec194838f04be000c0438fad0e921d5408883bf02463b6467386b10d4a3f2466240b980061e9c08d81150002000c0888115047202f426890b900be0ecc00186670eaa0c243a490330152177c4d286a30d521ab472a868b0e261dfc05c8149207200c40cc80c109dd05263aa80a9017240e46628b4919ce194410c85bb0c26047c1f8842c8237) (ReplayFast.packedGroup 6 0x8fc29585b10e5a1a945478211014222fc36f8071a086265a028c0031a62028a01ac4fd0022000c01a85110a561cb43528a8f13dd00d61c184fd0012000c4f98d8501fa04540a08167160900ce00e802b801a016c4b8401d803a00a600880030052144401a802b09fa14ac39686a5151e00cc1d182710e8a05f449e8329066e18ac2e284e1131d00ce27e8511000614ac39686a5151e396400680330022273445c8043047e05bc731825f0c2e025c7538080805700d40158028806b00a401a80030032425c39b86f909fa004402883a304e21d140be893d03420ca431585c509c22d1a028c003006a00a4028879509fa006484b872d0e6e1be472c80110a2200340198c93047e398c30b809722ae05ca028c0030032425c001893b074605f44af4035805200340288201150100a6001803100e200d412f81150052413c43d8092806b0024001803480e3000c0188019212e1cdc37c872d001232546738e71079d014e45c8151116d00ae006800300960404015896a80a3003452940359b0a27c2018c00d00a100ae1d18379001a0044001874501ea24f43158329067204ec2e284e080530034004800314ae24fc5c19043002200247538ad8803b000c0088da9003d005e2fd801c801b0024037802b02da26d401a8029006213ec1bc80170056004414b80030002045404c87b9137a16b46c0800d0e5a18bc3168e590c9a02fc3274031800600a401a80170056270c04c830a805301c427d80350a2200ac01480030a5a014c12f803080a71cac3c08017006a00ac001813c80630454029803109f6000c4cb87bf0109005e038801700ed021606d898080ef00d4288802b0006265c40289d680e300ac4f740538056272a01ac0a3005700ac02980110006007c0698019006a01b61418aca80a700ac0088003003e034c081402b925a014c01a80190056000c6cd862918c5014e01a802b00320ebc0018d9b00220a5c6278c63188a16b40f780c3182100d6001801f002f005c008402b8022000c00f80190056005c18280090006319c629837f17e5005e1cb80168057000c00f8397002200ac00bc7430bbe005a015c0190022002401a81ef214600ac61d40358012000c1828c488057000c00c800919a2041c67340178772005c74a4029917e00a400c80110006007c069809f11d624946cd8e77126500a60088003003e034c00c88eb072e027c6cd8933077200a4284806d01b202cc442821f18bd00a60018953020e257a00cc00300e10046004806f002200ac00480030052097c0008019134500a60088489134e0044015800905f10046004806f00a601dc01a8011005600a4001897100d71e544eb405380d6000c00f802b217201dc01a8011005245ec12f800900060a0c3228daf00a61e546274077917e00ac0088003003e45ec110825e80d700d40088511005600a4035823900ed01ae015808b005100d60158035006204541c883b50052000c048854713de041c4ef40358056024400880290a220c4c03b89ca806342e401a4011801201bc05180110056000c00f820d071e00245a48f7318ca1acc73340118006007c12f8011053a0272013c0030012000408a850f09f633140138a828023002400889f10012000c00f825f0a1e00c41cf8295150900c6001801f005601ac106917b00122d2c01586b31cce319a008c0110062028a008c011005600a40048003000204540838cd080230044018800913e501de001839f08cd0046001800900020454287854f005600a403b837900220e7c004800305a6137a03bc5230012000c03583b52186074406789f304d61ffc00f406b8012325a028c009150500ae0158ab300560144042806b140a024c03b800900de22ba049c00900de2612040c00312f6361455c40778006012c4be879512f10146035802b00ee0144001801f04be143c27d800315d2009c502407780562c02035c02b00d6000c0bf406b80d60eb40158003003e097c580807721461c9c05740779602000c00f801504be0eb427d80031dae1c9c3798ad50c62378c565406b8056040a028c02b11d500c60018092805701ac02880310056042408881950012000c51b8d85135500ae0188051000603a40ac8031000600ac00180510062227c72a872b00ee229c112407780d62a02018c91d00d6014403b810d010204240018b8f08ba0dac456803111750206004806f118101462898003003e097c040819500a20ebc60484fb018614b2040c081000601ac07480bb19861c0406380031f8e18ac00f825f113e366c3588e590d4a03a41d58a65015e313c1c5908120e60e3c1a383b101a2463a05dc00301d200246624081923a01ac03b809f0102257a031c5130006018a018c38b0756144c00183e502f200c2040cb8f0006007c12f817508ba23543cf894b00630e2c1d5851300060f9472a8781019605ac01886570caa425c11f83a9028603242e485c70c5a1cb42db80d50a6901ae03b806b010204240288003134e02ec1b540c3870a144c001872b0e5a1e0406581791cb2195c32a823f0c9a18bc31680bf8b4e185c3e5406b80d60422051c00913e101ae03b80a32146000c03580e900060602035c8bf00d6257a051c0a3000603a405f8c7b07da330a05fc00301d20024663870118fd028e00181ed12761f544af409d80123252040c1950006428c5ed837917e6))) (q (q (ReplayFast.packedGroup 6 0x2f4c8cf824f06de0dc402d81f50b960b84726812104c1016e8cf85fb00de0834127805b014201c403a807680e300040378bd31d560edc1278351009201c489f807f026a36b47518f150c42146c0bd407f86a2004c041815b0f5e068c268813280ef000453d8ce1180630d457d83850a0e031c06f405b86a2016c8cf4071a33e0d4402d8bd31d560edc127919f06a2012431284d10f5e0e3c1b8807100fe094c0d5819108f601da03fc00106a218941c78bd3233e093c755837100e207e479381f7041a13443d780f300fe0ffc01a8daf04ce35346ac8d570aae3552040c00114f501fe23d811f00ef026c78b4071851a15942fa825680df00a400e834f024e046408a82b920121ffc059804d018a020c0d1406d85ea00a2035c0010c4a18846eb4067803a04540318a6320560ba4813406380021fda02fc0011949016e2fc8f848083056c0ce8067037a13a46bd402980020e5c71f87f6803b00c40008c35000200742448041072200a2024c001036d01066f1801c805f00045a0401d8006007401780490081014e0008c5c8093000433387a7046e197c62e887515f50106000802f2206000c00280110082188465e80531d6a2ea2020c001000a000c0179103002200740208ea700020e1489a805100a60f241138c4c808300bc00e8489008219cc322801f1c723ad43124043a19a1e9a017c001000600140088043005e188465e8eb521a62ea2021c0010022000c002801d0f4e08dc021804b197a2d0457d8ba90b7602b41d08128805f00040088003000a00740248051005e047465e80538b7602b412c8ffc805f0ee410b8349009619cc70e8365005e18242d1862280a300045d44049800200741dc8003000a0e141cb826d01a6010c7698aff0092047488f8fea8093458410b8349009205da025c5dd0782085c1a484e10aa60a9c31d827308ee159a021c01d0912010201ac00115f5007600e8033805600c6000802d12b100ae0008c34803b00046018001003a1224018802b000a00748c88001094204dc1e282c322e2440c1e183850eea1bbc37085210c561c1462e402b800200ac00e8489006345ec0db402b8002429200ec00115f6000400e800500560f143d383850a2e25646508c02803b000457d8005005600440008517078a0e141618c031942007486691028057000c00083910912378c014cf5f036d009e0008266803f00045b7401d873e43f486d40198002300a00ac001199900460008958801b000464740098002338a002c00119c1000e646800180223a9c000816d0032000c00280110726002400a801f001a007473f878506690076014800d80060004002816d0022003400f801509f6002400c83931b36018c73f8a46802b0024000816d0032005400e806d003f000c00080051cee004200ec00102da00640018005002207bc6cd8e7710f6311200ac009001a281c001800102da00646cd80050022003473b8a46801300040b68003000a0e4c0218015000205b400c801103de00340048a0914ae0e8439340158062000c000816d002207bc0048b0510f6325a000c05b005600740198511003e00540008003004d00ae00a8001001201bc4dc401f80560054000825f003a007c03b804b098626ba015c015000200d400e8051005600ca028c01d006a017c00f402b80b626b412a8990803f000461c401580020024001801f00320054028838f00560144001801f071e010c00e40518006007c00e805100a6017e019816f000200440018c1510f61d8c55e40538006007c000800d0022306c07b87631581014600e80110006007c0008009183a21ec3b18ac28097097c2628076806b003400480010022000c5208c1d10f63a9c561403380022492015cf730335009e81f8990803b003451e8001803a009c0198001005500ce0068032804f009c0088003003e0e3c01a80430032012c73f87851f6a01443ca8f73189d0146001801f071e3dcc499404b8006330c3ca895e8087003400c82390a1e000c00f80110012339c73f88e6806b003400c82390a1e000c00f8009150614b41c7872b0f023ed47b98a46804f007401a80270056042400184c5031e0622000c003009600040358a0a804f00d400e80270032000c00f800d0022022c04c80430f2a21ec627915715d1010e28780110006252c1f280cb0ec623aa013c00d001225840138ce6806b00740068035006700cc1854035803a00340538018806713144b8402b801223d2014c00d14090076001801d005200cc288802b09fa14ac39686a5151e00d4021807700e222fa021c511000613f4295872b0f0223044e190431f6a097c4cc40358a22000c27e852b0e5a1a9454787370df21cac3c0800d0012014c01a8e7104e2010c13c825e806b27344e1832b04e100ae00e8029005500ce00e802900a200c2014c00d0006007c00c8029212e1cac39687810d4a00cc7da803500ee017c49a40358006006401490970e561e040198fb50e5a00d47388271188900d600180190052425c395878100fe00ce01480030032425c39686a50706007c0068009006601dc4698962806700a40018019212e1cdc37c8009000631940a88c94805300642878003001a00c40148019001a0a0c524402989f614ac3958781016d0076014801d006a00ca03bc0110006097c1c78717212d00d61c184fd0022000c01a80510a22) (ReplayFast.packedGroup 6 0xdc056408380f21a02004c0090106000c018802b0132020410980048133000c0088001012a014400287a901bd020e8bd80ac80030264041917b209e000204cce4f00d5020e007806b806201ac00ac09909a6005401880ee802b026408a80830029000608584d50002051c0564099800a00c48928098814719c479540998c0202640568067010200ac001801505aa014a04cc10b0c4a02640ba8856811b0044047808d19f1027604e80808143007426b409f80f233da043c00301020044025809f06fa00641cf8087078d027e008804b0102000c0c28667010e0f3a04ec0fd00c100063128001025e35e204dc8f7002101a61aa8068812733fc06f401d803a0452045c10b011501ce0398ea322221344251876100d501fe05e8ecd237e33a421f807f0bf606143d38d46812300b4033407f9a8601fc6a2408d80fa01e4051408b8c4a3402043c6f10d4a09a406f405f8836017a03ec07d00bd020e25f805e80ff105c02f407b8822017a02bc26900fd013e1368130809b015c026401387da013a003c013000d01e603d805e80ab06b402a4037871e3fc403080fd005a06b40ba802f805e01e401b4061805a00aa024ccf11ead007e00f82bc8083457c353402989ae04346da4001800202bc061810501a9000600080830125008e01180610092021c014808d006900a65e98049008200c4008822f006a014c00c80c7041e081c014405b84da03e2024d0b9010e0e3c7b9867100910106020806100b602440188023011600440438667013a026c14b809e813702847fd809a813f00d400c8f5d0d621a94040809f016e2034075409f9f92037a046c667000a00247fd808080b7016c00840618ce2021a020c20d005d00a60298019006a00ac0a9811480471f7c8518087071e00a400e8119201239ac6f1834d022a02cc275808d018a008c14981a30082018407682bb0b1e0ab2043c011010e3f5400c4087810e118404f8005001200d43fa80de813f004401680290101025e85c804880e300cc024406f80e2031c037403799ee00dc6b5408581fa02a46b58f691a7d01fe016880d0175017604d809f0116090c042404d8b023c4a019c033001e0134227850900ba109c558807f0872025c33983c30a420fac3ab81d505e6049407140978066003c018807f009a113c284805d08721dbc1aa80b1210e1e9c70340698f4e3e8202ec51f09e50136019800f00fe02c4018804d0c02042c312835509b2044c70f404d8066003c03f803109b2044c3d38673021638da019d04f0066013402e403381be00cc002807f015a014c008832f00ba0ed402f80ab0b9e1aa4345807b01c243dc0c3405d800a0044018807f1d4e413c02e80930186029406e80bb07160e7c19983c70de21a9413480ca80bb01fc0568097210e01740348db080bb025c84387a7000a413c753805c812f413c75380050cce020402ec00301f60172041c0ff017d01fe85c807f09a2189c018806a80ff42e400190470452020c03f8018810700c4080406b8f4e01aa03fc37d006242e402581570a3e0e7c3fe83c70de21a940158501002901a604b80e880bb141c3de4055806a01360078080806f310c790400f8022003c28f803721720c6201bc00f05b6147c19290b9006e0d2c12d810b0226373201bc00f072200b40b2401b807200dc2c8400f822a007406791af0606006c07883910a4615a400781b880370ed41c883d5076a3e041c883b5019e006c08a801d015a3a9c39a853f00d202d403f804d00ba03dc07a80cd01b20e94131828909820154064834b0d6644dc04184d50c6d03c60678115003a0ed41c8800b0eee1fa40e8401b837e006c2739162819f0ed47c08115003a057c0b1873b022a00740af8163015a0bec0678591009a3cfc26a8171067e03c2067c16305f6045400e80ad019e0b34078401b837206fc3a7801a801f0ed4861800f03a102d605983b5016a04b43c18509022a0074056802d01e313540a380ef82161532066c3b5072203340e880f106e903361da839109ce03bc3c1406b8ce601aa058c0990159012e04c80ad006202c40668003021e019c025808100320df408b8d6f0de20444015411781624334066410180ce0202058c0b1019b00c408040b1813202b4001803100120e8c00880670102043c015811700a2033400c82650162037a066c0510652033401a851903261a8c8648004822f0ca408b8019019a00d43d3917c822f1e9c1cf837d079a1bc4088ce71000903361dc821702aa422481481dd057e03347ff847702ed026600183390065025e04c866b012d00060008a6a821f00040d4410d800206ba085c0010c4104260008afe820f00046304103800243fa080c001220500b6000802c81f7000488c40f7800224c207ac001123503ce000882481d7000465f40e9800229f206fc001197903760008c0e81b7000462640d98002254206ac00113b9034e00089c881a3000463c40cb80023092064c0011245030e00089b2817f000461540bb8002305a05bc001186d02be000896e815b00044f440a780022df2051c001131502860008b12813f0004586409d80022a4204dc001168502660008a50812f000453f4093800228ea048c0011689022e0008a10810b000459c4083800223ea03fc00112b501de0008bd880eb0004660407180022572037c001180d016e1c783511d56)) (q (ReplayFast.packedGroup 5 0x2c0568079001e340c0048672801f1e9c004c0090069001e001802d015a02746b58013000e01048df40078026000c016800f015a002c04e800706b635ac09583552372177c8b0807e8027000c056809d005a01246b5400f80d6117400180ad010200b4003835b001e02746b5400f804a08bc01f8039008e011403c8ce919f633cc05580a90ac61b0483b4007800602b404e804b1ada001c01c807919f1001e001802d009602b404e8d6d000e01e45c2400b80060004019804b005a0d5400784a1001602b408684d700f23574690400f8f4e007a001c02d0006019c043800f0102012c3d38092801f04240008102801b00d4002c011001a003c01680050102428c03140058012003400780050022008c01681ad07163b3437590810182031c35186a90056006434585df1f6e039c131807d0026041c34b82b300a5004e7db836d004640c47d6866700b9003e0028011001a00c4033809b0102002406f87cf00ae02ac00780c10d52177c13682a91d5e1a2c1b483b901ce05846d0805f00f636940398da2801f00443e780c700de03cc0098076801b00340e18015238e00440e28018801b0044056803100f200242ef800d0102018404e800f0432005c00d8cef00fe01048b08ce9000a190405581870272036a00dc011015a027403080811eae345469d80ab00ea03ac10980d0802f177c10c8011015a027400a8f571a2a022469d803b1d9a0e3c41d40158022027c056400f802202b4006809d006200ba006c015015a003400b808f002200c400d821f0bbe01e4007808a8037177c00880790552035c01882fb0115005e2ef86cd042e0d1410c8016802b00341d985df0062004405680791a960d5c10c800f0116006c044400f8766142417d804f055500360188009001a1904034400d80d6142402785df002202b403c84a90fb100260049125001a021c87a80a1003a02b40868da4801b449402580150022177400680ad00620d5403c808d19f208647ab8d151ada3d4c04e400d800a00442ee83c1001a3abc02d80df018201b43e78080801b0044048809a801300440048081000a006406387cf01bd00260088027001a0f14008802d00ce0054008800901590036008802d002a0034051807700ce031c069800980f203943438e55001100368928081002201dc00280c70f9e0342004c0311fb2045405c860108720082000c009224a3a9c004873f0002002404380190022003c006803701a2406404a80a6806f4334004400f801243348bd80ad0022012c0608082801300dc004917b0062003c00880ad1d9a02f40198011013a135c03c810d1a7a01246754037801245ec00780810022) (q (ReplayFast.packedGroup 2 0x1c00180ad021a135c6d24007800e000c01683550c0219cc0218db0800f000c056804b0052002403580070a12000c005851b0079002e025800b045e0024003800300d6122428480b91f16109c21b84391b6636e46a9857f00b2101438486c9009a365c0328d150a29002e0258003005a0d6c04640098006) (ReplayFast.packedGroup 1 0x22000c0068001000a118403840058006449400680010006025c0168005015a0184040808500a1001600280550007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29333 : (runProg 6 (evenMask 217) (s29333,get4 s29333 0) p29333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h80 h88 h103 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have good : Claims4 f s29333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4276 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,Z5067,Z927,Z927⟩,⟨(R Z1763 u102 102),Z5576,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2902 49),(R (R Z7636 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z165,(R (R Z4662 u60 60) u124 124),Z165,Z165⟩,⟨(R Z1118 u24 24),(R (R (R Z5190 u60 60) u124 124) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2185,(R (R Z5735 u60 60) u124 124),Z2185,Z2185⟩,Z3337⟩,⟨⟨Z475,(R Z4799 u72 72),Z475,Z475⟩,⟨Z1382,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1382,Z1382⟩,⟨(R u45 Z2336 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3639⟩,⟨⟨Z580,(R (R Z4934 u60 60) u124 124),Z580,Z580⟩,⟨(R u29 Z1505 29),(R Z5462 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2588 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4386 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,Z5096,Z980,Z980⟩,⟨Z1871,(R (R Z5615 u100 100) u126 126),Z1871,Z1871⟩,⟨(R (R Z2993 u124 124) u126 126),Z7732,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z247,(R (R Z4725 u60 60) u124 124),Z247,Z247⟩,⟨Z1186,(R (R Z5219 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2222,(R Z5773 u100 100),Z2222,Z2222⟩,Z3439⟩,⟨⟨Z501,(R Z4825 u72 72),Z501,Z501⟩,⟨Z1409,(R Z5358 u112 112),Z1409,Z1409⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6832,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3724⟩,⟨⟨Z611,Z4972,Z611,Z611⟩,⟨(R u29 Z1556 29),(R Z5494 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u120 Z2661 120),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(R (R (R Z4038 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4471,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,Z5126,Z1005,Z1005⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5656,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,(R Z3046 u124 124)⟩,⟨⟨Z300,(R (R Z4749 u72 72) u126 126),Z300,Z300⟩,⟨Z1304,(R Z5245 u126 126),Z1304,Z1304⟩,⟨Z2246,(R (R Z5810 u102 102) u112 112),Z2246,Z2246⟩,Z3495⟩,⟨⟨Z525,(R (R (R Z4859 u72 72) u100 100) u102 102),Z525,Z525⟩,⟨Z1441,(R (R (R Z5409 u60 60) u112 112) u124 124),Z1441,Z1441⟩,⟨(R u113 Z2511 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3774⟩,⟨⟨(R Z722 u77 77),(R (R Z4999 u60 60) u124 124),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1594 93),Z5520,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 Z2764 120),(R (R Z7446 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R (R Z4110 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4578 u60 60) u100 100) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),(R Z5159 u102 102),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2151,(R Z5701 u112 112),Z2151,Z2151⟩,(R Z3260 u125 125)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4771 u72 72),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1354,(R Z5276 u100 100),Z1354,Z1354⟩,⟨(R u45 Z2302 45),(R (R (R (R Z5866 u60 60) u112 112) u124 124) u126 126),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3572⟩,⟨⟨Z551,(R (R (R Z4902 u60 60) u72 72) u124 124),Z551,Z551⟩,⟨(R u29 Z1470 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2531 49),(R (R Z7112 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3852⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5040 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5542 u100 100) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u103 Z2827 103),Z7500,(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R (R Z4180 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4322,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z933,Z5072,Z933,Z933⟩,⟨(R u103 Z1809 103),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2928 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4682 u60 60) u124 124),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1127,Z5194,Z1127,Z1127⟩,⟨Z2189,(R Z5741 u126 126),Z2189,Z2189⟩,Z3393⟩,⟨⟨Z483,(R (R Z4803 u72 72) u100 100),Z483,Z483⟩,⟨Z1390,Z5315,Z1390,Z1390⟩,⟨(R u109 Z2362 109),Z6795,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3651⟩,⟨⟨(R Z588 u16 16),Z4945,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5471 u100 100) u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2602 113),(R (R Z7340 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4410 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,Z5101,Z985,Z985⟩,⟨Z1943,(R (R Z5623 u102 102) u126 126),Z1943,Z1943⟩,⟨(R (R Z2998 u124 124) u126 126),Z7748,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z261,(R Z4730 u126 126),Z261,Z261⟩,⟨(R Z1197 u88 88),Z5223,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2230,(R (R (R (R Z5786 u60 60) u100 100) u124 124) u126 126),Z2230,Z2230⟩,Z3455⟩,⟨⟨Z505,(R Z4837 u72 72),Z505,Z505⟩,⟨Z1413,(R Z5368 u112 112),Z1413,Z1413⟩,⟨(R (R Z2457 u16 16) u40 40),Z6842,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3756⟩,⟨⟨(R Z616 u80 80),(R Z4977 u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1566 29),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2688 49),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R (R Z4043 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4504 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,(R Z5136 u126 126),Z1019,Z1019⟩,⟨Z2083,Z5662,Z2083,Z2083⟩,(R Z3050 u124 124)⟩,⟨⟨Z314,(R Z4753 u72 72),Z314,Z314⟩,⟨Z1316,(R Z5253 u112 112),Z1316,Z1316⟩,⟨Z2253,(R (R Z5840 u60 60) u124 124),Z2253,Z2253⟩,Z3506⟩,⟨⟨Z534,(R (R Z4869 u72 72) u102 102),Z534,Z534⟩,⟨Z1447,(R (R Z5416 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u113 Z2515 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3810⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5007 u112 112),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1628 u24 24),Z5526,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2805,(R (R Z7460 u16 16) u80 80),Z2805,Z2805⟩,(R Z4116 u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4602 u102 102) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1057 29),(R Z5164 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2158,(R (R Z5708 u100 100) u102 102),Z2158,Z2158⟩,Z3267⟩,⟨⟨(R u1 Z408 1),(R Z4777 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3594⟩,⟨⟨Z559,Z4908,Z559,Z559⟩,⟨(R u93 Z1484 93),(R Z5444 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2554 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3856⟩,⟨⟨Z894,(R (R (R Z5048 u60 60) u112 112) u124 124),Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5552 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u103 Z2832 103),(R (R Z7511 u24 24) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4358 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z959,(R Z5083 u112 112),Z959,Z959⟩,⟨Z1822,(R (R Z5595 u60 60) u124 124),Z1822,Z1822⟩,⟨(R Z2942 u125 125),(R (R Z7654 u24 24) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R (R Z4698 u60 60) u112 112) u124 124),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1145 u88 88),(R Z5203 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2205,(R Z5746 u112 112),Z2205,Z2205⟩,Z3412⟩,⟨⟨Z491,(R Z4812 u72 72),Z491,Z491⟩,⟨Z1395,(R Z5325 u126 126),Z1395,Z1395⟩,⟨(R u45 Z2385 45),Z6807,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3672⟩,⟨⟨Z594,Z4953,Z594,Z594⟩,⟨(R u93 Z1529 93),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z3989 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4426,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z991,(R Z5110 u112 112),Z991,Z991⟩,⟨Z1949,(R Z5641 u126 126),Z1949,Z1949⟩,⟨Z3018,Z7781,Z3018,Z3018⟩⟩,⟨⟨Z267,(R Z4736 u72 72),Z267,Z267⟩,⟨Z1254,(R Z5230 u112 112),Z1254,Z1254⟩,⟨Z2237,(R (R Z5800 u102 102) u126 126),Z2237,Z2237⟩,Z3462⟩,⟨⟨Z509,(R (R Z4844 u72 72) u112 112),Z509,Z509⟩,⟨Z1418,(R (R Z5377 u100 100) u112 112),Z1418,Z1418⟩,⟨(R (R Z2461 u16 16) u40 40),Z6855,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,Z3761⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z4982 u102 102),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2734,(R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88),Z2734,Z2734⟩,Z4052⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4536 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,(R Z5143 u112 112),Z1029,Z1029⟩,⟨(R u109 Z2115 109),(R (R Z5678 u102 102) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u103 Z342 103),(R (R Z4758 u72 72) u100 100),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1327,(R Z5259 u102 102),Z1327,Z1327⟩,⟨Z2272,(R (R Z5851 u60 60) u124 124),Z2272,Z2272⟩,Z3528⟩,⟨⟨Z542,(R (R Z4884 u72 72) u112 112),Z542,Z542⟩,⟨Z1456,Z5425,Z1456,Z1456⟩,⟨(R u113 Z2521 113),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3820⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z5018 u60 60) u100 100) u124 124),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1632 u16 16) u24 24),Z5531,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R (R Z2812 u39 39) u56 56),(R (R Z7474 u16 16) u80 80),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),Z5177,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2173,(R (R Z5715 u100 100) u126 126),Z2173,Z2173⟩,(R u120 Z3299 120)⟩,⟨⟨(R u65 Z446 65),(R Z4784 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,Z5297,Z1368,Z1368⟩,⟨(R u109 Z2322 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3615⟩,⟨⟨Z563,(R (R Z4918 u60 60) u124 124),Z563,Z563⟩,⟨(R u93 Z1490 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2558 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3868⟩,⟨⟨Z907,(R (R Z5055 u60 60) u124 124),Z907,Z907⟩,⟨Z1712,(R Z5558 u102 102),Z1712,Z1712⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R Z7571 u24 24) u88 88),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,(R Z4234 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4363 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z968,Z5090,Z968,Z968⟩,⟨Z1832,(R (R Z5605 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2965,(R (R Z7684 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4703 u112 112) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1161,Z5208,Z1161,Z1161⟩,⟨Z2217,(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),Z2217,Z2217⟩,Z3430⟩,⟨⟨Z497,(R Z4819 u72 72),Z497,Z497⟩,⟨Z1404,Z5339,Z1404,Z1404⟩,⟨(R u45 Z2398 45),(R (R Z6820 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3708⟩,⟨⟨Z601,(R Z4964 u126 126),Z601,Z601⟩,⟨(R Z1552 u126 126),(R Z5489 u112 112),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2626,(R (R Z7416 u16 16) u80 80),Z2626,Z2626⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4458 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,(R Z5118 u102 102),Z998,Z998⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z3042,Z7852,Z3042,Z3042⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4740 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u93 Z1286 93),Z5236,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2241,(R (R Z5805 u102 102) u126 126),Z2241,Z2241⟩,Z3467⟩,⟨⟨Z518,(R (R Z4850 u72 72) u102 102),Z518,Z518⟩,⟨Z1425,(R (R Z5385 u102 102) u112 112),Z1425,Z1425⟩,⟨(R u113 Z2507 113),Z6873,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3767⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4990,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z5515,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2752,(R (R Z7440 u16 16) u80 80),Z2752,Z2752⟩,Z4073⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4545 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1037 u88 88),(R (R Z5148 u100 100) u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5696 u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u103 Z346 103),(R Z4767 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1344,Z5267,Z1344,Z1344⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z5856 u112 112),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3559⟩,⟨⟨Z546,(R (R (R (R Z4895 u60 60) u72 72) u112 112) u124 124),Z546,Z546⟩,⟨(R Z1464 u124 124),Z5430,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2527 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3824⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5027 u102 102) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),(R Z5537 u112 112),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u120 Z2820 120),(R (R Z7488 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z4172 u112 112)⟩⟩,⟨⟨⟨Z158,(R (R Z4615 u102 102) u126 126),Z158,Z158⟩,⟨Z1095,Z5182,Z1095,Z1095⟩,⟨Z2178,(R (R Z5720 u102 102) u112 112),Z2178,Z2178⟩,Z3325⟩,⟨⟨Z460,(R Z4792 u72 72),Z460,Z460⟩,⟨Z1375,Z5302,Z1375,Z1375⟩,⟨(R u45 Z2331 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3619⟩,⟨⟨Z568,Z4924,Z568,Z568⟩,⟨(R u29 Z1501 29),Z5457,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2578 49),Z7275,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3876⟩,⟨⟨Z922,Z5060,Z922,Z922⟩,⟨Z1758,Z5571,Z1758,Z1758⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R Z7577 u24 24) u88 88),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩,(R Z4246 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4295 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z930,(R Z5068 u112 112),Z930,Z930⟩,⟨(R Z1788 u39 39),(R (R (R Z5578 u60 60) u112 112) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2908 49),(R (R Z7640 u24 24) u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z175,(R (R Z4663 u60 60) u124 124),Z175,Z175⟩,⟨(R Z1119 u24 24),(R (R Z5191 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2186,(R Z5736 u126 126),Z2186,Z2186⟩,Z3339⟩,⟨⟨Z476,(R Z4800 u72 72),Z476,Z476⟩,⟨Z1383,(R (R Z5311 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u45 Z2337 45),(R (R Z6792 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3642⟩,⟨⟨Z581,(R Z4935 u126 126),Z581,Z581⟩,⟨(R u29 Z1506 29),Z5463,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2589 49),(R (R Z7306 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4393,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z981,(R Z5097 u112 112),Z981,Z981⟩,⟨(R Z1894 u39 39),(R Z5616 u100 100),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7734,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z249,(R (R Z4726 u60 60) u124 124),Z249,Z249⟩,⟨Z1187,(R Z5220 u126 126),Z1187,Z1187⟩,⟨Z2223,(R (R (R Z5776 u60 60) u100 100) u124 124),Z2223,Z2223⟩,Z3451⟩,⟨⟨Z502,(R (R Z4833 u72 72) u112 112),Z502,Z502⟩,⟨Z1410,(R (R Z5360 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6833,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3733⟩,⟨⟨(R Z612 u80 80),Z4973,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u120 Z2667 120),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(R (R (R Z4039 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4487,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,Z5127,Z1009,Z1009⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5658 u112 112),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R Z3047 u124 124)⟩,⟨⟨Z302,(R Z4750 u72 72),Z302,Z302⟩,⟨Z1307,Z5246,Z1307,Z1307⟩,⟨Z2247,(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),Z2247,Z2247⟩,Z3498⟩,⟨⟨Z530,(R (R Z4861 u72 72) u100 100),Z530,Z530⟩,⟨Z1442,(R (R Z5410 u112 112) u126 126),Z1442,Z1442⟩,⟨(R u113 Z2512 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3793⟩,⟨⟨Z724,(R Z5000 u126 126),Z724,Z724⟩,⟨(R u93 Z1595 93),Z5521,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 Z2773 120),(R (R Z7452 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4579 u60 60) u100 100) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,(R (R Z5160 u102 102) u112 112),Z1042,Z1042⟩,⟨Z2152,(R (R (R Z5705 u60 60) u124 124) u126 126),Z2152,Z2152⟩,(R Z3261 u125 125)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4772 u72 72),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1355,(R Z5278 u102 102),Z1355,Z1355⟩,⟨(R u45 Z2303 45),(R (R (R Z5867 u60 60) u112 112) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3575⟩,⟨⟨Z555,(R (R Z4903 u72 72) u126 126),Z555,Z555⟩,⟨(R u29 Z1474 29),(R Z5441 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2532 49),(R (R Z7116 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3853⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5041,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u103 Z2829 103),(R (R Z7505 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4183 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,Z5073,Z934,Z934⟩,⟨(R Z1815 u100 100),(R (R Z5585 u60 60) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2933 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4683 u60 60) u124 124),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1142 u88 88),Z5197,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2192,Z5742,Z2192,Z2192⟩,Z3395⟩,⟨⟨Z486,(R Z4806 u72 72),Z486,Z486⟩,⟨Z1391,(R Z5318 u102 102),Z1391,Z1391⟩,⟨(R (R (R Z2381 u102 102) u112 112) u126 126),Z6800,(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R (R Z2381 u102 102) u112 112) u126 126)⟩,Z3661⟩,⟨⟨(R Z590 u16 16),(R Z4947 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5474 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2603 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4412 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,Z5104,Z986,Z986⟩,⟨(R Z1946 u40 40),(R Z5633 u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2999,Z7753,Z2999,Z2999⟩⟩,⟨⟨Z262,(R Z4732 u126 126),Z262,Z262⟩,⟨(R Z1198 u88 88),Z5224,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2231,(R (R (R Z5787 u60 60) u100 100) u124 124),Z2231,Z2231⟩,Z3456⟩,⟨⟨Z506,(R Z4838 u72 72),Z506,Z506⟩,⟨Z1414,(R (R Z5370 u60 60) u124 124),Z1414,Z1414⟩,⟨(R Z2458 u16 16),Z6847,(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3758⟩,⟨⟨(R Z617 u80 80),Z4978,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5501 u112 112) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2693 49),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,(R (R Z4044 u72 72) u126 126)⟩⟩,⟨⟨⟨Z87,(R Z4517 u102 102),Z87,Z87⟩,⟨Z1023,Z5137,Z1023,Z1023⟩,⟨(R u45 Z2084 45),(R (R (R Z5669 u60 60) u100 100) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3180 u61 61)⟩,⟨⟨Z317,(R Z4754 u72 72),Z317,Z317⟩,⟨Z1321,(R (R Z5255 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2255,Z5842,Z2255,Z2255⟩,Z3512⟩,⟨⟨Z536,(R (R (R (R Z4873 u60 60) u72 72) u102 102) u124 124),Z536,Z536⟩,⟨Z1450,(R Z5417 u126 126),Z1450,Z1450⟩,⟨(R u113 Z2516 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3813⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5009 u60 60) u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1629 u16 16),(R Z5527 u112 112),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2808 u39 39) u56 56),(R (R Z7468 u16 16) u80 80),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4603 u102 102) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,(R Z5173 u112 112),Z1065,Z1065⟩,⟨Z2159,(R Z5710 u100 100),Z2159,Z2159⟩,Z3268⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1359,(R (R Z5283 u102 102) u126 126),Z1359,Z1359⟩,⟨(R u109 Z2315 109),Z6724,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3595⟩,⟨⟨Z560,Z4910,Z560,Z560⟩,⟨(R u93 Z1485 93),Z5447,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2555 113),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3857⟩,⟨⟨Z904,(R (R Z5049 u112 112) u126 126),Z904,Z904⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5554 u102 102) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u103 Z2833 103),Z7516,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4359 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R (R Z5085 u60 60) u124 124),Z960,Z960⟩,⟨Z1826,(R Z5598 u100 100),Z1826,Z1826⟩,⟨Z2946,(R (R Z7668 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4699 u60 60) u112 112) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,(R (R Z5205 u60 60) u124 124),Z1146,Z1146⟩,⟨Z2209,(R (R (R Z5750 u60 60) u124 124) u126 126),Z2209,Z2209⟩,Z3413⟩,⟨⟨Z492,(R Z4814 u72 72),Z492,Z492⟩,⟨Z1396,(R Z5335 u112 112),Z1396,Z1396⟩,⟨(R u45 Z2386 45),Z6812,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3675⟩,⟨⟨Z595,Z4955,Z595,Z595⟩,⟨(R u93 Z1531 93),(R (R Z5479 u102 102) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2615 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4001 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4451 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,(R (R Z5112 u60 60) u124 124),Z992,Z992⟩,⟨(R Z1950 u40 40),Z5642,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z3023 u60 60),Z7786,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z281,(R Z4737 u72 72),Z281,Z281⟩,⟨(R u29 Z1255 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2238,(R Z5801 u102 102),Z2238,Z2238⟩,Z3463⟩,⟨⟨Z510,(R (R (R Z4846 u60 60) u72 72) u124 124),Z510,Z510⟩,⟨Z1419,(R (R (R Z5379 u60 60) u100 100) u124 124),Z1419,Z1419⟩,⟨(R u49 Z2495 49),Z6863,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3762⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4986 u112 112),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),(R Z5508 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2742,(R (R Z7435 u16 16) u80 80),Z2742,Z2742⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4542 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,(R (R Z5145 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u109 Z2116 109),(R Z5679 u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3211⟩,⟨⟨Z343,(R Z4761 u72 72),Z343,Z343⟩,⟨Z1329,(R Z5263 u112 112),Z1329,Z1329⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z5852 u126 126),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3531⟩,⟨⟨Z543,(R (R (R Z4886 u60 60) u72 72) u124 124),Z543,Z543⟩,⟨(R Z1461 u124 124),(R Z5426 u112 112),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u49 Z2523 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3821⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5022 u102 102),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1639,(R Z5533 u102 102),Z1639,Z1639⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z7478 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,(R Z4153 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),(R Z5178 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2174,(R Z5716 u100 100),Z2174,Z2174⟩,(R (R (R Z3313 u112 112) u124 124) u126 126)⟩,⟨⟨(R u65 Z447 65),(R Z4787 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R Z5298 u112 112),Z1369,Z1369⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z6779 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3616⟩,⟨⟨Z564,(R Z4919 u126 126),Z564,Z564⟩,⟨(R u93 Z1493 93),(R Z5452 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2574,(R (R Z7201 u16 16) u80 80),Z2574,Z2574⟩,Z3873⟩,⟨⟨Z908,(R Z5056 u126 126),Z908,Z908⟩,⟨Z1723,(R Z5567 u112 112),Z1723,Z1723⟩,⟨(R u120 (R u104 Z2874 104) 120),(R (R Z7572 u24 24) u88 88),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩,(R (R Z4242 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4364 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z5091,Z969,Z969⟩,⟨Z1833,(R Z5606 u126 126),Z1833,Z1833⟩,⟨(R Z2970 u60 60),(R (R Z7685 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4722 u60 60) u124 124) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1164,Z5211,Z1164,Z1164⟩,⟨Z2218,(R (R (R Z5759 u100 100) u102 102) u126 126),Z2218,Z2218⟩,Z3433⟩,⟨⟨Z498,(R (R Z4821 u72 72) u112 112),Z498,Z498⟩,⟨Z1406,(R Z5343 u102 102),Z1406,Z1406⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6822 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3710⟩,⟨⟨Z605,Z4966,Z605,Z605⟩,⟨Z1553,(R (R Z5491 u60 60) u124 124),Z1553,Z1553⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7417 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4459 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R Z5122 u112 112),Z999,Z999⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5651 u60 60) u124 124),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z3043⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4742 u72 72) u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u93 Z1287 93),(R Z5237 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2242,(R Z5806 u102 102),Z2242,Z2242⟩,Z3488⟩,⟨⟨Z519,(R (R (R Z4856 u60 60) u72 72) u124 124),Z519,Z519⟩,⟨Z1427,(R (R (R Z5387 u60 60) u102 102) u124 124),Z1427,Z1427⟩,⟨(R u113 Z2508 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3769⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4991,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),(R Z5516 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2754,(R (R Z7441 u16 16) u80 80),Z2754,Z2754⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4547 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1038 u88 88),(R (R (R Z5154 u60 60) u100 100) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2133,Z5697,Z2133,Z2133⟩,Z3242⟩,⟨⟨(R Z347 u72 72),(R Z4768 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1347,(R Z5270 u100 100),Z1347,Z1347⟩,⟨(R u45 Z2297 45),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3563⟩,⟨⟨Z547,(R (R (R Z4896 u72 72) u112 112) u126 126),Z547,Z547⟩,⟨(R Z1465 u124 124),Z5431,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2528 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3825⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5028 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5539 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R (R Z7489 u24 24) u88 88),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩,(R (R Z4177 u60 60) u124 124)⟩⟩,⟨⟨⟨Z159,(R (R Z4616 u102 102) u126 126),Z159,Z159⟩,⟨Z1102,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1102,Z1102⟩,⟨Z2181,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2181,Z2181⟩,Z3327⟩,⟨⟨Z465,(R (R Z4794 u72 72) u112 112),Z465,Z465⟩,⟨Z1376,(R (R (R Z5304 u60 60) u112 112) u124 124),Z1376,Z1376⟩,⟨(R u45 Z2332 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3620⟩,⟨⟨Z569,Z4926,Z569,Z569⟩,⟨(R u29 Z1502 29),Z5458,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2579 49),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3877⟩,⟨⟨Z923,Z5061,Z923,Z923⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5572 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 (R u104 Z2883 104) 120),Z7582,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩,Z4250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4302 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z931,(R (R Z5070 u60 60) u124 124),Z931,Z931⟩,⟨(R Z1791 u39 39),(R (R Z5579 u112 112) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2921 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z181,(R (R Z4664 u60 60) u124 124),Z181,Z181⟩,⟨Z1120,(R Z5192 u126 126),Z1120,Z1120⟩,⟨Z2187,Z5737,Z2187,Z2187⟩,Z3355⟩,⟨⟨Z478,(R Z4801 u72 72),Z478,Z478⟩,⟨Z1388,(R Z5312 u126 126),Z1388,Z1388⟩,⟨(R u45 Z2338 45),Z6793,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3647⟩,⟨⟨Z585,Z4936,Z585,Z585⟩,⟨(R u29 Z1507 29),(R (R Z5464 u100 100) u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2590 49),(R (R Z7320 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3882⟩⟩,⟨⟨⟨Z35,(R Z4401 u112 112),Z35,Z35⟩,⟨Z983,(R (R Z5099 u60 60) u124 124),Z983,Z983⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5620 u102 102) u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2995 u124 124) u126 126),Z7735,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z256,(R (R Z4727 u60 60) u124 124),Z256,Z256⟩,⟨(R Z1195 u88 88),Z5221,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2224,(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),Z2224,Z2224⟩,Z3452⟩,⟨⟨Z503,(R (R (R Z4835 u60 60) u72 72) u124 124),Z503,Z503⟩,⟨Z1411,(R Z5364 u102 102),Z1411,Z1411⟩,⟨(R u109 Z2424 109),Z6839,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3735⟩,⟨⟨(R Z613 u80 80),(R Z4974 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5497 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,(R (R (R Z4040 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4502 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1010 u24 24),(R Z5133 u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z2022 103),(R (R Z5660 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z3048 u124 124)⟩,⟨⟨Z305,(R Z4751 u72 72),Z305,Z305⟩,⟨Z1309,(R Z5248 u100 100),Z1309,Z1309⟩,⟨Z2249,(R (R (R Z5815 u60 60) u102 102) u124 124),Z2249,Z2249⟩,Z3500⟩,⟨⟨Z531,(R (R (R (R Z4865 u60 60) u72 72) u100 100) u124 124),Z531,Z531⟩,⟨Z1444,(R Z5411 u112 112),Z1444,Z1444⟩,⟨(R u113 Z2513 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3794⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5003 u102 102),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1606,(R Z5522 u100 100),Z1606,Z1606⟩,⟨Z2787,(R (R Z7454 u16 16) u80 80),Z2787,Z2787⟩,(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4580 u60 60) u100 100) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2156,(R (R Z5706 u60 60) u124 124),Z2156,Z2156⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4773 u72 72),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1356,(R Z5279 u102 102),Z1356,Z1356⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z5868 u112 112) u126 126),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3589⟩,⟨⟨Z556,Z4905,Z556,Z556⟩,⟨(R u29 Z1477 29),Z5442,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2549 113),(R (R Z7117 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5044 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5549 u100 100) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u103 Z2830 103),(R (R Z7506 u24 24) u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4184 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4350 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R Z5078 u100 100),Z936,Z936⟩,⟨Z1820,(R Z5586 u126 126),Z1820,Z1820⟩,⟨(R u113 Z2934 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4684 u60 60) u124 124),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1143 u88 88),(R Z5198 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2199,(R (R (R Z5744 u60 60) u112 112) u124 124),Z2199,Z2199⟩,Z3397⟩,⟨⟨Z488,(R (R (R Z4810 u60 60) u72 72) u124 124),Z488,Z488⟩,⟨Z1393,(R Z5322 u112 112),Z1393,Z1393⟩,⟨Z2382,Z6805,Z2382,Z2382⟩,Z3665⟩,⟨⟨(R Z591 u16 16),(R (R Z4949 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5475 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2605 113),(R (R Z7342 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4414 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,Z5108,Z988,Z988⟩,⟨(R Z1947 u40 40),(R (R Z5635 u60 60) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z3011,Z7758,Z3011,Z3011⟩⟩,⟨⟨Z263,(R Z4733 u72 72),Z263,Z263⟩,⟨(R Z1199 u88 88),(R Z5226 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2235,(R (R Z5788 u100 100) u126 126),Z2235,Z2235⟩,Z3458⟩,⟨⟨Z507,(R (R Z4840 u72 72) u102 102),Z507,Z507⟩,⟨Z1415,(R (R Z5373 u100 100) u102 102),Z1415,Z1415⟩,⟨(R (R Z2459 u16 16) u40 40),Z6849,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,Z3759⟩,⟨⟨Z671,Z4980,Z671,Z671⟩,⟨(R u29 Z1568 29),(R Z5502 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z4520 u102 102),Z88,Z88⟩,⟨Z1024,(R Z5138 u100 100),Z1024,Z1024⟩,⟨Z2107,(R (R Z5675 u102 102) u112 112),Z2107,Z2107⟩,(R Z3181 u61 61)⟩,⟨⟨Z340,(R Z4756 u72 72),Z340,Z340⟩,⟨Z1322,(R Z5256 u126 126),Z1322,Z1322⟩,⟨Z2257,(R (R (R Z5844 u60 60) u112 112) u124 124),Z2257,Z2257⟩,Z3525⟩,⟨⟨Z539,(R (R (R Z4874 u72 72) u102 102) u126 126),Z539,Z539⟩,⟨Z1451,Z5420,Z1451,Z1451⟩,⟨(R u113 Z2518 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3817⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5010 u126 126),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5529 u60 60) u124 124),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7471 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4604 u102 102) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2165,(R (R Z5712 u100 100) u112 112),Z2165,Z2165⟩,Z3274⟩,⟨⟨(R u65 Z434 65),(R (R Z4782 u72 72) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R Z5284 u102 102),Z1360,Z1360⟩,⟨(R u109 Z2318 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3613⟩,⟨⟨Z561,Z4915,Z561,Z561⟩,⟨(R u93 Z1486 93),Z5448,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2556 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3861⟩,⟨⟨Z905,(R Z5050 u112 112),Z905,Z905⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2868 120),Z7556,(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4360 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,Z5088,Z962,Z962⟩,⟨Z1827,(R Z5599 u102 102),Z1827,Z1827⟩,⟨Z2953,(R (R Z7670 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4700 u60 60) u112 112) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1147 u88 88),(R Z5206 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2211,(R (R Z5751 u60 60) u124 124),Z2211,Z2211⟩,Z3417⟩,⟨⟨Z495,(R Z4815 u72 72),Z495,Z495⟩,⟨Z1401,(R (R Z5337 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u45 Z2394 45),Z6817,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3697⟩,⟨⟨Z599,(R Z4961 u112 112),Z599,Z599⟩,⟨(R u93 Z1532 93),(R Z5480 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2616 113),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4452 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,(R Z5113 u126 126),Z993,Z993⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z3037,Z7829,Z3037,Z3037⟩⟩,⟨⟨Z290,(R Z4738 u72 72),Z290,Z290⟩,⟨Z1278,(R Z5233 u126 126),Z1278,Z1278⟩,⟨Z2239,(R (R Z5802 u102 102) u112 112),Z2239,Z2239⟩,Z3464⟩,⟨⟨Z511,(R (R Z4847 u72 72) u126 126),Z511,Z511⟩,⟨Z1421,(R (R Z5380 u100 100) u126 126),Z1421,Z1421⟩,⟨(R u49 Z2505 49),Z6866,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3763⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4988 u60 60) u124 124),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),Z5509,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2743,(R (R Z7437 u16 16) u80 80),Z2743,Z2743⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4543 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1035,(R Z5146 u126 126),Z1035,Z1035⟩,⟨(R u109 Z2121 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3234 u61 61)⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4765 u60 60) u72 72) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1330,(R (R Z5265 u60 60) u124 124),Z1330,Z1330⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R (R Z5854 u60 60) u112 112) u124 124),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3536⟩,⟨⟨Z544,(R Z4888 u72 72),Z544,Z544⟩,⟨(R Z1462 u124 124),(R (R Z5428 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2524 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3822⟩,⟨⟨(R Z776 u77 77),(R Z5023 u102 102),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5535,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u120 Z2817 120),(R (R Z7485 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4164⟩⟩,⟨⟨⟨Z141,(R (R (R Z4612 u60 60) u102 102) u124 124),Z141,Z141⟩,⟨(R u93 Z1083 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2175,(R Z5718 u102 102),Z2175,Z2175⟩,Z3317⟩,⟨⟨(R Z455 u77 77),(R (R Z4789 u72 72) u100 100),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1370,(R (R Z5300 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2329,(R (R Z6780 u16 16) u80 80),Z2329,Z2329⟩,Z3617⟩,⟨⟨Z565,Z4920,Z565,Z565⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5453,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u49 Z2576 49),(R (R Z7231 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3874⟩,⟨⟨Z920,Z5057,Z920,Z920⟩,⟨Z1736,(R (R Z5569 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u120 Z2877 120),(R (R Z7575 u24 24) u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩,(R (R Z4243 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4374,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,(R Z5092 u100 100),Z970,Z970⟩,⟨Z1834,Z5607,Z1834,Z1834⟩,⟨Z2982,(R (R Z7686 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4723 u60 60) u124 124) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5216,Z1167,Z1167⟩,⟨Z2219,(R (R Z5760 u100 100) u102 102),Z2219,Z2219⟩,Z3434⟩,⟨⟨Z499,(R (R (R Z4823 u60 60) u72 72) u124 124),Z499,Z499⟩,⟨Z1407,(R (R Z5349 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2420 109),(R (R Z6823 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3718⟩,⟨⟨Z606,Z4968,Z606,Z606⟩,⟨(R u29 Z1554 29),(R Z5492 u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7422 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4460 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,(R (R Z5124 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5653 u100 100),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3044⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4744 u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u93 Z1292 93),(R Z5238 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2243,(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),Z2243,Z2243⟩,Z3489⟩,⟨⟨Z522,(R (R Z4857 u72 72) u126 126),Z522,Z522⟩,⟨Z1430,(R (R Z5405 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u113 Z2509 113),Z6910,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3771⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4993 u102 102),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2756 u56 56),(R (R Z7443 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4548 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1039,(R (R Z5155 u100 100) u126 126),Z1039,Z1039⟩,⟨Z2136,(R (R (R Z5699 u60 60) u112 112) u124 124),Z2136,Z2136⟩,(R Z3258 u125 125)⟩,⟨⟨Z354,(R Z4769 u72 72),Z354,Z354⟩,⟨Z1348,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1348,Z1348⟩,⟨(R u45 Z2298 45),(R (R Z5861 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3564⟩,⟨⟨Z548,(R (R Z4897 u72 72) u112 112),Z548,Z548⟩,⟨(R u29 Z1468 29),Z5432,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2529 49),(R (R Z7095 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5037 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5540 u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u120 Z2822 120),Z7490,(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨Z160,(R Z4619 u102 102),Z160,Z160⟩,⟨Z1114,(R (R Z5185 u112 112) u126 126),Z1114,Z1114⟩,⟨Z2183,(R (R Z5723 u102 102) u126 126),Z2183,Z2183⟩,Z3331⟩,⟨⟨Z471,(R (R (R Z4796 u60 60) u72 72) u124 124),Z471,Z471⟩,⟨Z1380,(R (R Z5305 u112 112) u126 126),Z1380,Z1380⟩,⟨(R u45 Z2333 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3633⟩,⟨⟨Z575,(R Z4928 u102 102),Z575,Z575⟩,⟨(R u29 Z1503 29),(R Z5459 u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2586 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3878⟩,⟨⟨Z924,Z5062,Z924,Z924⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5574 u60 60) u124 124),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7617,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4304 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R Z5071 u126 126),Z932,Z932⟩,⟨(R u103 Z1808 103),(R Z5580 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2927 113),(R (R Z7642 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4667 u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1121 u24 24),Z5193,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2188,(R (R Z5740 u60 60) u124 124),Z2188,Z2188⟩,Z3392⟩,⟨⟨Z480,(R Z4802 u72 72),Z480,Z480⟩,⟨Z1389,Z5314,Z1389,Z1389⟩,⟨(R u45 Z2339 45),(R (R Z6794 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3649⟩,⟨⟨(R Z586 u16 16),(R Z4942 u100 100),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1508 29),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2591 49),(R (R Z7332 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4402 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,(R Z5100 u126 126),Z984,Z984⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2997 u126 126),Z7740,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z258,(R (R Z4728 u60 60) u124 124),Z258,Z258⟩,⟨(R Z1196 u88 88),Z5222,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2225,(R (R Z5782 u100 100) u112 112),Z2225,Z2225⟩,Z3454⟩,⟨⟨Z504,(R (R Z4836 u72 72) u126 126),Z504,Z504⟩,⟨Z1412,Z5366,Z1412,Z1412⟩,⟨(R Z2456 u40 40),Z6841,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3737⟩,⟨⟨(R Z614 u80 80),(R (R Z4976 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1565 29),Z5498,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2682 49),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4042 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4503 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1017,(R (R Z5135 u60 60) u124 124),Z1017,Z1017⟩,⟨(R u103 Z2029 103),(R Z5661 u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z3049 u124 124)⟩,⟨⟨Z308,(R Z4752 u72 72),Z308,Z308⟩,⟨Z1310,Z5252,Z1310,Z1310⟩,⟨Z2251,(R (R Z5816 u102 102) u126 126),Z2251,Z2251⟩,Z3503⟩,⟨⟨Z533,(R (R Z4867 u72 72) u100 100),Z533,Z533⟩,⟨Z1445,(R (R (R Z5415 u60 60) u124 124) u126 126),Z1445,Z1445⟩,⟨(R u113 Z2514 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3795⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5006,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5525,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2802,(R (R Z7455 u16 16) u80 80),Z2802,Z2802⟩,(R Z4114 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4584 u100 100) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1056 29),(R (R Z5163 u102 102) u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2157,(R Z5707 u126 126),Z2157,Z2157⟩,Z3264⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z4775 u72 72) u102 102),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1357,(R (R Z5280 u102 102) u112 112),Z1357,Z1357⟩,⟨(R u109 Z2313 109),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3591⟩,⟨⟨Z557,Z4907,Z557,Z557⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5443,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2552 113),Z7157,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3855⟩,⟨⟨Z883,Z5046,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5550 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2831,(R (R Z7509 u24 24) u88 88),Z2831,Z2831⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4357 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R Z5079 u102 102),Z941,Z941⟩,⟨Z1821,(R Z5593 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2939 113),(R (R Z7651 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z4692,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1144 u88 88),(R Z5199 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2204,(R (R Z5745 u112 112) u126 126),Z2204,Z2204⟩,Z3399⟩,⟨⟨Z489,(R (R Z4811 u72 72) u126 126),Z489,Z489⟩,⟨Z1394,(R (R Z5324 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u45 Z2383 45),(R (R Z6806 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3668⟩,⟨⟨Z593,(R Z4950 u126 126),Z593,Z593⟩,⟨(R u93 Z1528 93),(R (R Z5476 u102 102) u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2612 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4422,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,Z5109,Z989,Z989⟩,⟨(R Z1948 u40 40),(R (R Z5640 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3016,Z7776,Z3016,Z3016⟩⟩,⟨⟨Z265,(R Z4734 u72 72),Z265,Z265⟩,⟨Z1200,Z5228,Z1200,Z1200⟩,⟨Z2236,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2236,Z2236⟩,Z3460⟩,⟨⟨Z508,(R Z4842 u72 72),Z508,Z508⟩,⟨Z1416,(R Z5375 u100 100),Z1416,Z1416⟩,⟨(R (R Z2460 u16 16) u40 40),Z6850,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,Z3760⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4981 u100 100),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1569 29),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2731 u125 125),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩,(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4534 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1025,Z5142,Z1025,Z1025⟩,⟨(R u109 Z2110 109),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3182 u61 61)⟩,⟨⟨(R u103 Z341 103),(R Z4757 u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1323,(R Z5258 u100 100),Z1323,Z1323⟩,⟨Z2260,(R (R (R Z5850 u60 60) u124 124) u126 126),Z2260,Z2260⟩,Z3527⟩,⟨⟨Z541,(R (R Z4875 u72 72) u102 102),Z541,Z541⟩,⟨Z1453,Z5424,Z1453,Z1453⟩,⟨(R u113 Z2519 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3818⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5011,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5530 u126 126),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R (R Z2811 u39 39) u56 56),(R (R Z7473 u16 16) u80 80),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩,Z4143⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4609 u60 60) u102 102) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),(R Z5176 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2166,(R (R (R Z5714 u60 60) u100 100) u124 124),Z2166,Z2166⟩,Z3280⟩,⟨⟨(R u65 Z440 65),(R Z4783 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5295 u60 60) u124 124),Z1362,Z1362⟩,⟨(R u109 Z2319 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3614⟩,⟨⟨Z562,(R Z4916 u112 112),Z562,Z562⟩,⟨(R u93 Z1489 93),(R Z5449 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2557 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3866⟩,⟨⟨Z906,(R (R (R Z5054 u60 60) u124 124) u126 126),Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5557 u102 102) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z7567 u24 24) u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4361 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,Z5089,Z967,Z967⟩,⟨Z1828,(R Z5603 u112 112),Z1828,Z1828⟩,⟨Z2964,(R (R Z7671 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4702 u112 112) u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1148,Z5207,Z1148,Z1148⟩,⟨Z2212,(R Z5752 u126 126),Z2212,Z2212⟩,Z3427⟩,⟨⟨Z496,(R (R Z4817 u72 72) u102 102),Z496,Z496⟩,⟨Z1402,(R Z5338 u126 126),Z1402,Z1402⟩,⟨(R u45 Z2395 45),(R (R Z6819 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3707⟩,⟨⟨Z600,(R (R Z4963 u60 60) u124 124),Z600,Z600⟩,⟨(R u93 Z1534 93),Z5488,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2617 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4457 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,Z5114,Z997,Z997⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5645 u112 112) u126 126),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z3038,Z7831,Z3038,Z3038⟩⟩,⟨⟨(R Z294 u72 72),(R Z4739 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),Z5234,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2240,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2240,Z2240⟩,Z3465⟩,⟨⟨Z512,(R Z4848 u72 72),Z512,Z512⟩,⟨Z1424,(R Z5381 u100 100),Z1424,Z1424⟩,⟨(R u113 Z2506 113),Z6868,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3764⟩,⟨⟨(R Z696 u13 13),(R Z4989 u126 126),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1583 93),Z5510,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2751,(R (R Z7438 u16 16) u80 80),Z2751,Z2751⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4544 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1036 u88 88),Z5147,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5693 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3235 u61 61)⟩,⟨⟨(R u103 Z345 103),(R (R Z4766 u72 72) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1335,(R Z5266 u126 126),Z1335,Z1335⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z5855 u112 112) u126 126),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3540⟩,⟨⟨Z545,(R (R (R Z4891 u60 60) u72 72) u124 124),Z545,Z545⟩,⟨(R Z1463 u124 124),(R Z5429 u126 126),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2525 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),Z5536,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z7487 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,(R Z4170 u112 112)⟩⟩,⟨⟨⟨Z148,(R (R Z4614 u102 102) u126 126),Z148,Z148⟩,⟨Z1091,(R Z5181 u126 126),Z1091,Z1091⟩,⟨Z2177,(R Z5719 u102 102),Z2177,Z2177⟩,Z3323⟩,⟨⟨Z459,(R (R Z4790 u72 72) u102 102),Z459,Z459⟩,⟨Z1374,(R Z5301 u126 126),Z1374,Z1374⟩,⟨(R u45 Z2330 45),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3618⟩,⟨⟨Z567,Z4923,Z567,Z567⟩,⟨Z1500,(R Z5455 u102 102),Z1500,Z1500⟩,⟨(R u49 Z2577 49),(R (R Z7237 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3875⟩,⟨⟨Z921,Z5058,Z921,Z921⟩,⟨Z1737,(R Z5570 u126 126),Z1737,Z1737⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (R Z7576 u24 24) u88 88),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,(R (R Z4244 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,(R Z5093 u102 102),Z979,Z979⟩,⟨Z1838,(R (R (R Z5614 u60 60) u100 100) u124 124),Z1838,Z1838⟩,⟨Z2992,Z7715,Z2992,Z2992⟩⟩,⟨⟨(R Z244 u77 77),(R (R (R Z4724 u60 60) u124 124) u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1169 u24 24),(R Z5217 u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2220,(R (R (R Z5771 u60 60) u100 100) u124 124),Z2220,Z2220⟩,Z3437⟩,⟨⟨Z500,(R (R Z4824 u72 72) u126 126),Z500,Z500⟩,⟨Z1408,(R Z5350 u126 126),Z1408,Z1408⟩,⟨(R u109 Z2421 109),(R (R Z6828 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3719⟩,⟨⟨Z607,(R Z4970 u102 102),Z607,Z607⟩,⟨(R u29 Z1555 29),Z5493,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2651 u56 56),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R (R (R Z4037 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4470,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,(R Z5125 u126 126),Z1004,Z1004⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5654 u102 102),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3045⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R (R Z4748 u60 60) u72 72) u124 124),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u93 Z1293 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2244,(R (R (R Z5809 u102 102) u112 112) u126 126),Z2244,Z2244⟩,Z3491⟩,⟨⟨Z524,(R Z4858 u72 72),Z524,Z524⟩,⟨Z1440,(R Z5406 u126 126),Z1440,Z1440⟩,⟨(R u113 Z2510 113),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3773⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4997 u112 112),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R Z5519 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2757 u56 56),(R (R Z7444 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R (R Z4109 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4552,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1040 u88 88),(R Z5156 u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2150,(R (R Z5700 u112 112) u126 126),Z2150,Z2150⟩,(R Z3259 u125 125)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4770 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1349,(R (R Z5275 u100 100) u126 126),Z1349,Z1349⟩,⟨(R u45 Z2299 45),(R Z5862 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3566⟩,⟨⟨Z550,(R (R (R (R Z4901 u60 60) u72 72) u124 124) u126 126),Z550,Z550⟩,⟨(R u29 Z1469 29),Z5437,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2530 49),(R (R Z7111 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5039 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5541,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7495,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨Z161,(R (R Z4661 u60 60) u124 124),Z161,Z161⟩,⟨(R Z1116 u24 24),(R Z5186 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2184,(R Z5724 u102 102),Z2184,Z2184⟩,Z3333⟩,⟨⟨Z472,(R (R Z4797 u72 72) u126 126),Z472,Z472⟩,⟨Z1381,(R Z5306 u112 112),Z1381,Z1381⟩,⟨(R u45 Z2335 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3637⟩,⟨⟨Z579,(R Z4932 u112 112),Z579,Z579⟩,⟨(R u29 Z1504 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2587 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3879⟩,⟨⟨Z926,Z5066,Z926,Z926⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5575 u126 126),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2895 49),Z7622,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29333 ok29333)
