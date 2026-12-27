import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s28601 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 90117) (lf 90117)) (node (lf 8707655931444491223180) (lf 7822320286348798918672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 96767425511432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 792724797103849480) (lf 1941613) (lf 1941613))) (node (node (lf 42333143965709) (lf 10939924496) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716799950764785684) (lf 95668115193886) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102762974726248130400632852) (lf 91269867290644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618382004) (lf 936825694213242892) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 29139004465171) (lf 819750800632234030) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389107741) (lf 7896125293534955274286) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 1098969578946330662) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 8707800041680603316260) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 125906229502117) (lf 14227767363) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 123158187999296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 138004279394392) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 1044943972181147718) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 91277957943849737030778894) (lf 136349106503696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027415751) (lf 130852286480392) (lf 14027415751) (lf 14027415751)) (node (lf 1135037413930401964) (lf 936856480001851400) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7527046280383705464964) (lf 918823944650850332) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16577454263) (lf 9298167906335885885470) (lf 16577454263) (lf 16577454263)) (node (lf 52232641372183) (lf 135250333057044) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775538359) (lf 8560081961807954444302) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 253979) (lf 12080930868) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 100067638165556) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1130534360165761072) (lf 16980353237) (lf 16980353237)) (node (lf 8523620417) (lf 9076689888258703278118) (lf 8523620417) (lf 8523620417))) (node (node (lf 1035927981061849222) (lf 15033720928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 138551887888456) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 1071986464089030764) (lf 16443613413) (lf 16443613413)) (node (lf 3457327) (lf 9076897092324469669996) (lf 3457327) (lf 3457327)))) (node (node (node (lf 107763146522757) (lf 3309943) (lf 107763146522757) (lf 107763146522757)) (node (lf 3288719405) (lf 98966515908636) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 1130500272888872972) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 127550328864776) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 783715955963707422) (lf 11745222791) (lf 11745222791)) (node (lf 499763) (lf 109962706092076) (lf 499763) (lf 499763)) (node (lf 66526426882133) (lf 747687708499165220) (lf 66526426882133) (lf 66526426882133)) (node (lf 9150697582724241866934) (lf 1044925280483049494) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10551960982613777399830) (lf 1135007172595253302) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 1071964473856475204) (lf 1827031) (lf 1827031)) (node (lf 3482023) (lf 9076680886557006659632) (lf 3482023) (lf 3482023))) (node (node (lf 11611234443) (lf 1135043453861691459) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 9150548947436481200212) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 936825693675814920) (lf 6912794663) (lf 6912794663)) (lf 3547567))) (node (node (node (lf 4899020807) (lf 734173610343907344) (lf 4899020807) (lf 4899020807)) (node (lf 105564995960976) (lf 9371864809538799108124) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839167571) (lf 85221680775182) (lf 5839167571) (lf 5839167571)) (node (lf 112434676557187076642734132) (lf 76971719688204) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10035389090457605750796) (lf 810742501865848876) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1466539) (lf 138550008840236) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 792724804284579878) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130793) (lf 747687704002871332) (lf 16712130793) (lf 16712130793))) (node (node (lf 1843345) (lf 954875282128011340) (lf 1843345) (lf 1843345)) (node (lf 1663171) (lf 139650191573046) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 1130534361642156102) (lf 843811) (lf 843811)) (node (lf 3178773) (lf 8707755023276515573828) (lf 3178773) (lf 3178773))) (node (node (lf 97318390292645) (lf 6715398548333900709904) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 9372081019704308629600) (lf 1679563) (lf 1679563)) (node (lf 136904835899593) (lf 107756703088648) (lf 136904835899593) (lf 136904835899593)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 7822338300747308433424) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 138001863180296) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845590572) (lf 1062940778772611080) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95117487743115) (lf 1116971880478695440) (lf 95117487743115) (lf 95117487743115)) (node (lf 12685058213) (lf 8264961087021922041886) (lf 12685058213) (lf 12685058213)) (node (lf 1098999269653364932) (lf 138001863180308) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 1098955282677694476) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 954858789453594670) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685058205) (lf 116559910174766) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 882802294390292528) (lf 6510321693) (lf 6510321693)) (node (lf 8523800687) (lf 1044925280483475492) (lf 8523800687) (lf 8523800687))) (node (node (lf 1026915284114751620) (lf 1135023662652096579) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 138551351017536) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 138004682096728) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 9076861042636729712710) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3162479) (lf 872488965) (lf 872488965)) (node (lf 131403519221927) (lf 7526983236581629083676) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845521) (lf 135250333057032) (lf 16040845521) (lf 16040845521)) (node (lf 1648378493627318318) (lf 1098986069003108360) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1171471) (lf 963856087935901724) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161190) (lf 7084333445201925619756) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038939215151126) (lf 107762541953046) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775440087) (lf 882783598196326414) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1269899) (lf 1135006073083625524) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 9150449850652492824628) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 1130538758212337712) (lf 16980353181) (lf 16980353181)) (node (lf 8120967233) (lf 1107976775717814310) (lf 8120967233) (lf 8120967233))) (node (node (lf 7046750245) (lf 1135030262339436640) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852103) (lf 116561923440716) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 1108015261108060268) (lf 16443547813) (lf 16443547813)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 3288719377) (lf 8265006121918684200988) (lf 3288719377) (lf 3288719377)) (node (lf 53331750363153) (lf 1130512367516958732) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 1062977062656868360) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 918823944785068062) (lf 9346855575561) (lf 9346855575561)) (node (lf 1007679) (lf 112161729380396) (lf 1007679) (lf 1007679)) (node (lf 53332287332425) (lf 882795697320525860) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147509) (lf 891809487940616214) (lf 8121147509) (lf 8121147509))) (node (node (lf 999903581552459918) (lf 1008911876090232867) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575601) (lf 109963377180726) (lf 12953575601) (lf 12953575601)) (node (lf 1826975) (lf 1107993270875504708) (lf 1826975) (lf 1826975)) (node (lf 3227913) (lf 8707755012281399296048) (lf 3227913) (lf 3227913))) (node (node (lf 1417261) (lf 7379400270195359711248) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 136353669906516) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1107962482066030600) (lf 15638257831) (lf 15638257831)) (lf 3260741))) (node (node (node (lf 1006739467) (lf 819744752043212816) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 9298113862040845713436) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 1130511268139532302) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576213) (lf 7674584201973245181964) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 97316511015053) (lf 918841537910636588) (lf 97316511015053) (lf 97316511015053)) (node (lf 2056363) (lf 7896026214343152943150) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 891803996086911014) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 7305703376888051138596) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 13690830915) (lf 303139) (lf 303139)) (node (lf 97926090784102505085681668) (lf 9371846814931498893376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 114357464399952) (lf 1925349) (lf 1925349)) (node (lf 3211543) (lf 8560226106682844512324) (lf 3211543) (lf 3211543))) (node (node (lf 130303739125901) (lf 95667175669776) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 85221546491912) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 107756703105032) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 61026184060943) (lf 9371864802941729341456) (lf 61026184060943) (lf 61026184060943)) (node (lf 121509793800333) (lf 138002668584968) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 936845484885409800) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95118293082253) (lf 1143993478645571600) (lf 95118293082253) (lf 95118293082253)) (node (lf 30239992635415) (lf 9371810767442782191646) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 16845045780) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 6125057700878335901710) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836371475) (lf 11678277678) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091037) (lf 117659421818926) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 936845489918836784) (lf 8389369933) (lf 8389369933)) (node (lf 1148555360443547838) (lf 9076843009546522525732) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3691372583) (lf 14362632278) (lf 3691372583) (lf 3691372583)) (node (lf 12027736550504384708614) (lf 9298077857433082495048) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693605) (lf 1062977065811017832) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 1107999865461997648) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 7527046286976412385308) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 76974068498444) (lf 14966907023) (lf 14966907023)) (node (lf 16040943791) (lf 1044943972181000200) (lf 16040943791) (lf 16040943791))) (node (node (lf 9961448974183116652550) (lf 10940022812) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16711688375) (lf 7896017206044386557996) (lf 16711688375) (lf 16711688375)) (node (lf 1108007568553951430) (lf 10402594838) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805995245751) (lf 8560226076996030562318) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164998020038606860) (lf 954863187500105782) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114341567) (lf 109963242962996) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 1130517868833275972) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 9076897053841562697766) (lf 3195139) (lf 3195139))) (node (node (lf 3288637449) (lf 16644595832) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964745) (lf 9150548943038434689100) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 1108016360619688046) (lf 7986815079) (lf 7986815079)) (lf 3359035))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 35737416605713) (lf 7527172387765978988572) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027432081) (lf 76974069055500) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867123) (lf 1108015258624950280) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 44531361898505) (lf 1008895937332641822) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548467) (lf 116559775957036) (lf 1548467) (lf 1548467)) (node (lf 12691792317210438565960) (lf 1130517866685792292) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8121147481) (lf 1062958370958917654) (lf 8121147481) (lf 8121147481))) (node (node (lf 1581215) (lf 1135012667535679552) (lf 1581215) (lf 1581215)) (node (lf 1581233) (lf 9371900852629469298742) (lf 1581233) (lf 1581233)) (node (lf 12986944728738600517712) (lf 108862053744710) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 936845485422542896) (lf 3195149) (lf 3195149))) (node (node (lf 59926672416805) (lf 86871082516496) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249747652) (lf 9298167937122211463254) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781959) (lf 792711602964119560) (lf 16577781959) (lf 16577781959)) (lf 3211591))) (node (node (node (lf 11476770955) (lf 900827137522073616) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 9298167905236374257692) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1130531059349127182) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 7674638245168773726220) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11879456909) (lf 11544059948) (lf 11879456909) (lf 11879456909)) (node (lf 4362575925) (lf 105564793733166) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 91269867700262) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 9002803831672416895012) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 1144026466477916236) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 8265096213702441074752) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 1062963871671484496) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 1071964470836396100) (lf 3375389) (lf 3375389))) (node (node (lf 103915728511117) (lf 98965710602256) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 10402037768) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 127550328324104) (lf 7449976939) (lf 7449976939)) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 9371909838938003128336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 127553751547912) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 1071953475719790600) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835717) (lf 783712101566103580) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 7896161313535881281566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426915254343) (lf 130852286480404) (lf 65426915254343) (lf 65426915254343)) (node (lf 113039213253971785714155574) (lf 7674593210272011567118) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 10256777044238822162438) (lf 1135002771931029550) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 9371954891426951331886) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1130531061630828592) (lf 15101305037) (lf 15101305037)) (node (lf 8523849825) (lf 792724799788285990) (lf 8523849825) (lf 8523849825))) (node (node (lf 127005338427527) (lf 1135024762163740739) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503909063) (lf 117661166649416) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 1099005862830047336) (lf 15906709733) (lf 15906709733)) (node (lf 3391789) (lf 1071984262045827160) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3162487) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651726) (lf 9150359765465805717532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074081079438) (lf 1130494775330652172) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718383) (lf 114355115524104) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671497359) (lf 1134992876326379548) (lf 10671497359) (lf 10671497359)) (node (lf 2039989) (lf 8265006130714777223212) (lf 2039989) (lf 2039989)) (node (lf 135254830145734) (lf 129752774836246) (lf 135254830145734) (lf 135254830145734)) (node (lf 135805189939383) (lf 936838887815544852) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 990895282651873420) (lf 12214362166) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 123157382692916) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 1044942876092203076) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 8560172052492199690288) (lf 3293443) (lf 3293443))) (node (node (lf 1333122667527831560) (lf 17046986878) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 44535120437257) (lf 138552156323916) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 76967290437640) (lf 7449927751) (lf 7449927751)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3211649) (lf 13355835527) (lf 13355835527)) (node (lf 106114751766673) (lf 7896125283639350624284) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 1130533258238197772) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 639588118806249484) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509398541) (lf 1116979577060089886) (lf 44533509398541) (lf 44533509398541)) (node (lf 1564851) (lf 9150593961442522431532) (lf 1564851) (lf 1564851)) (node (lf 12691900407449987481672) (lf 1062939682415673380) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528306077785) (lf 1108015258624950294) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1581213) (lf 963880284506996808) (lf 1581213) (lf 1581213)) (node (lf 614467) (lf 9298167919530025418806) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1130531063107223622) (lf 843877) (lf 843877)) (node (lf 3244303) (lf 9076897059339120836656) (lf 3244303) (lf 3244303))) (node (node (lf 90673421238059478307651620) (lf 7527046280379342618640) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127557309112518) (lf 9372062999808240975958) (lf 127557309112518) (lf 127557309112518)) (node (lf 7047258185) (lf 78071231266824) (lf 7047258185) (lf 7047258185)) (lf 3342663))) (node (node (node (lf 1155085) (lf 963849490866397200) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 139648446742556) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327403610133) (lf 1130534357884059662) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461493) (lf 882782498684698636) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 936845489248256140) (lf 1116987273641484332) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4094074925) (lf 109962840309806) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 1062940781927301158) (lf 1728667) (lf 1728667)) (node (lf 139104664527069) (lf 8707755005684329529380) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351717) (lf 963886881576763476) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 8265105220901695832128) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990891) (lf 1130537660848177232) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 936857580050448454) (lf 3490077) (lf 3490077))) (node (node (lf 130304812884133) (lf 105562780467216) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 137999715434504) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 936838887815544840) (lf 15906726059) (lf 15906726059)) (lf 3211609))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 155653) (lf 155653)) (node (lf 8707709976289488486540) (lf 8265042144118633463824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 96765278027784) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478765) (lf 882796790993436680) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42334217707533) (lf 9664225296) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025196665124454420) (lf 9150368773764572102686) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726246480931749908) (lf 137999849668628) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9150688575524852891828) (lf 8560226075896518934540) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46731190509587) (lf 819750794189783086) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953559213) (lf 112161863598126) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 1130537658029604902) (lf 6510321749) (lf 6510321749)) (node (lf 1139548160517701820) (lf 8781587017975575740452) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 125905692565637) (lf 14228676692) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412634141899923931268) (lf 9298167925027583557696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 129752774836312) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 1062958370959065158) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 97318524510375) (lf 138548129792016) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730827) (lf 138004682096648) (lf 16040730827) (lf 16040730827)) (node (lf 9298226494919463764140) (lf 107758045659144) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046286980976582794) (lf 918820090991370268) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16577388711) (lf 136350046027806) (lf 16577388711) (lf 16577388711)) (node (lf 65426780905495) (lf 90170355646486) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672231) (lf 9076590795872761413646) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1286299) (lf 12080144436) (lf 1286299) (lf 1286299)) (node (lf 8523341879) (lf 7822284277342989189172) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 1098975076504469552) (lf 14832803997) (lf 14832803997)) (node (lf 8389599329) (lf 8560226090190170095654) (lf 8389599329) (lf 8389599329))) (node (node (lf 8486322024707295297670) (lf 15033172035) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 139651399532616) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 1130534364192292972) (lf 15906676933) (lf 15906676933)) (node (lf 3506479) (lf 9076897093423981297774) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3342711) (lf 1105927) (lf 1105927)) (node (lf 35737416622125) (lf 7896026204447548293148) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 882790748511567884) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 129749620555784) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745353871) (lf 810737553727979550) (lf 11745353871) (lf 11745353871)) (node (lf 499755) (lf 7822338316140471222316) (lf 499755) (lf 499755)) (node (lf 53332287348809) (lf 1130494776941264932) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372063017957162926262) (lf 891803990382395414) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10551960982613777399822) (lf 1135007169977540662) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702576) (lf 105565330604086) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17114587351) (lf 1130534361507938372) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 7674737344151785357360) (lf 3514795) (lf 3514795))) (node (node (lf 15772000427) (lf 1144050655733727352) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 123159530176596) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 76971719622664) (lf 16040927463) (lf 16040927463)) (lf 3178821))) (node (node (node (lf 1140924421) (lf 774708755769425936) (lf 1140924421) (lf 1140924421)) (node (lf 105564995944592) (lf 7896161312436369653788) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430150867) (lf 738675560569667598) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028083) (lf 76971719704588) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035389090457605750792) (lf 819749701120606252) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466523) (lf 139649520484396) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 1130500274633703462) (lf 1827037) (lf 1827037)) (node (lf 16712114409) (lf 8707610890496253411364) (lf 16712114409) (lf 16712114409))) (node (node (lf 1843393) (lf 963882476215304259) (lf 1843393) (lf 1843393)) (node (lf 1728707) (lf 7822320312737077985344) (lf 1728707) (lf 1728707)) (node (lf 942147) (lf 1130537660177088582) (lf 942147) (lf 942147)) (node (lf 3195157) (lf 9002902928456405270596) (lf 3195157) (lf 3195157))) (node (node (lf 97318390292621) (lf 7084333429808762830864) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 138555109113976) (lf 15772262603) (lf 15772262603)) (node (lf 1117020816129425608) (lf 129749619998728) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539277)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 26941189349415) (lf 7896125277042280857616) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724033677) (lf 108862053597192) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429720636300764741676) (lf 1098969576328445960) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112709673787531) (lf 1134996725959720976) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443154597) (lf 100066161770526) (lf 16443154597) (lf 16443154597)) (node (lf 120960574963908) (lf 138001997414420) (lf 120960574963908) (lf 120960574963908)) (node (lf 69827109511283) (lf 9003056020057410568204) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10182981046450943836164) (lf 954858784151855150) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091061) (lf 9150539919346505515054) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1130511270421233712) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 1062939679261392932) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1026919682161262724) (lf 1135023667417153620) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027664485213765386246) (lf 139650862661696) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047258149) (lf 134150821412952) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 1044949469739286608) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (node (lf 105015240155279) (lf 8264852999531353325596) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040730767) (lf 138005219033096) (lf 16040730767) (lf 16040730767)) (node (lf 13503584176538450182190) (lf 1107993268392067080) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 17043571204107) (lf 963856087936163868) (lf 17043571204107) (lf 17043571204107)) (node (lf 1499317) (lf 7895990184446622285868) (lf 1499317) (lf 1499317)) (node (lf 103367511432038389123694614) (lf 138001863180310) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775308983) (lf 7674737325460087685134) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286173) (lf 1144013272338382900) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 9298023803242437673012) (lf 12953575607) (lf 12953575607)) (node (lf 9298167940976408625308) (lf 891820488761327684) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1729451534465302624) (lf 8707908129171172032550) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 3288653833) (lf 1144037461594194016) (lf 3288653833) (lf 3288653833)) (node (lf 57729796874311) (lf 9150539935839179931724) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 1130538762238869612) (lf 15369543845) (lf 15369543845)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 35737416622097) (lf 105563585773596) (lf 35737416622097) (lf 35737416622097)) (node (lf 1513254010118275088) (lf 936833944040112140) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16309182643) (lf 1108013059601661960) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175854093) (lf 954852741804097566) (lf 26939175854093) (lf 26939175854093)) (node (lf 417835) (lf 9150503889449974857772) (lf 417835) (lf 417835)) (node (lf 66526963769429) (lf 891802896575283236) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393833) (lf 96762929217558) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302685) (lf 12886237248) (lf 1302685) (lf 1302685)) (node (lf 12953559217) (lf 9371846809433940754486) (lf 12953559217) (lf 12953559217)) (node (lf 17114587295) (lf 1130538759554515012) (lf 17114587295) (lf 17114587295)) (node (lf 3260681) (lf 8781541988576371720240) (lf 3260681) (lf 3260681))) (node (node (lf 26941055131685) (lf 85771570872336) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 138552693194836) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 78066802081800) (lf 16577847527) (lf 16577847527)) (lf 3293509))) (node (node (node (lf 5033271307) (lf 819734301515366416) (lf 5033271307) (lf 5033271307)) (node (lf 16308936883) (lf 117658213859356) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 85221681332238) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 6494001588452941152268) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11879456911) (lf 954857689941966892) (lf 11879456911) (lf 11879456911)) (node (lf 2056347) (lf 8264961095818015064110) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 1130512369261789222) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 7674638258362913259556) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 13691805772) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 7822338327135587500096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 138002668650576) (lf 1990885) (lf 1990885)) (node (lf 3277079) (lf 8707800059272789360708) (lf 3277079) (lf 3277079))) (node (node (lf 103915728511141) (lf 9150368766067990708240) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 137998104625160) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093896) (lf 108856348950536) (lf 136355080093896) (lf 136355080093896)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 25841409253391) (lf 116557896908816) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 10402594824) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 96762929217544) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479126669) (lf 734173611149213724) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633159703) (lf 109961766567966) (lf 65424633159703) (lf 65424633159703)) (node (lf 134155184283844) (lf 127553751547924) (lf 134155184283844) (lf 134155184283844)) (node (lf 113039213253971786519593046) (lf 6493992582353198022670) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 47832447049751) (lf 13087653934) (lf 47832447049751) (lf 47832447049751)) (node (lf 9298023808193998979228) (lf 123156980039726) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241755165) (lf 1130517867491098672) (lf 6241755165) (lf 6241755165)) (node (lf 1148555359906676926) (lf 9076861023945032040484) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3154436103) (lf 14362001475) (lf 3154436103) (lf 3154436103)) (node (lf 14430052551) (lf 116561655005256) (lf 14430052551) (lf 14430052551)) (node (lf 7852564549) (lf 1130533264412213352) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 8707908152260916215888) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3195253) (lf 4630618117) (lf 4630618117)) (node (lf 7010555477762724118670) (lf 7895981168451274506268) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040648847) (lf 85221546573836) (lf 16040648847) (lf 16040648847)) (node (lf 17114718439) (lf 1062958370958917640) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956875) (lf 10469531676) (lf 9731956875) (lf 9731956875)) (node (lf 2039991) (lf 98967589650476) (lf 2039991) (lf 2039991)) (node (lf 122060220809414) (lf 16845045782) (lf 122060220809414) (lf 122060220809414)) (node (lf 140204310323415) (lf 1044913185855569934) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 85837127663780156267462668) (lf 963870381587324982) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 112162266251316) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 107762542116932) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 7305793455477668479024) (lf 3219847) (lf 3219847))) (node (node (lf 7046832165) (lf 16912769148) (lf 7046832165) (lf 7046832165)) (node (lf 57729259986953) (lf 123158993305676) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1130538762373087342) (lf 7047274567) (lf 7047274567)) (lf 3391803))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (node (lf 4362477585) (lf 7896107269240841109532) (lf 4362477585) (lf 4362477585)) (node (lf 15101206729) (lf 1044920335097200652) (lf 15101206729) (lf 15101206729)) (node (lf 68727597867093) (lf 6493893502061884063756) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44533509398543) (lf 10940039198) (lf 44533509398543) (lf 44533509398543)) (node (lf 1548459) (lf 117659287601196) (lf 1548459) (lf 1548459)) (node (lf 12691900407449987498068) (lf 90170356072484) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528440295513) (lf 1107999865461932054) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1843359) (lf 1144019866924638272) (lf 1843359) (lf 1843359)) (node (lf 1597507) (lf 8265105215404137693238) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 108859906261062) (lf 15101321425) (lf 15101321425)) (node (lf 3244301) (lf 1044931877553242160) (lf 3244301) (lf 3244301))) (node (node (lf 59926672416781) (lf 6420241635954756255760) (lf 59926672416781) (lf 59926672416781)) (node (lf 114362699792580) (lf 136353804124246) (lf 114362699792580) (lf 114362699792580)) (node (lf 16577781927) (lf 882783596853706760) (lf 16577781927) (lf 16577781927)) (lf 3227975))) (node (node (node (lf 13624254603) (lf 918823943845543952) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 9371954881531346681884) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1062934733740933134) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205973) (lf 792710506137124876) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14026940557) (lf 11543273516) (lf 14026940557) (lf 14026940557)) (node (lf 4362575917) (lf 9150449847353957941294) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 137999850078246) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 9076590807967389319204) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 1144026463994478659) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 116561118134336) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1130533262801600592) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 1107993268392230980) (lf 3391773) (lf 3391773))) (node (node (lf 130304812916909) (lf 100065222246416) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 16844488712) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960523) (lf 129749620015112) (lf 7449960523) (lf 7449960523)) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 91277957880799342247591950) (lf 123154966773776) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132620) (lf 138004279394312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598604) (lf 1098975073886666760) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552966797) (lf 810737553593761820) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388647) (lf 116558836432926) (lf 12282388647) (lf 12282388647)) (node (lf 48934106488855) (lf 138004682096660) (lf 48934106488855) (lf 48934106488855)) (node (lf 113039213249465437307715638) (lf 8560036925811680657422) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10256777044239291965446) (lf 1144009973803499566) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592287) (lf 136351119769646) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 1062946279485440048) (lf 16980386013) (lf 16980386013)) (node (lf 8523849793) (lf 8560081975002093977638) (lf 8523849793) (lf 8523849793))) (node (node (lf 819750800901554310) (lf 1144031961552699427) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430036103) (lf 9371909869724328706120) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 1130537662458789992) (lf 16443580645) (lf 16443580645)) (node (lf 3440941) (lf 1108015258624950360) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074117765) (lf 3211639) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715618958) (lf 9371720694350722990108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 792710503452598284) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1144045712696983726) (lf 1044949469739221000) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745239183) (lf 1144003926019784732) (lf 11745239183) (lf 11745239183)) (node (lf 2040001) (lf 105564659515436) (lf 2040001) (lf 2040001)) (node (lf 1108007568553951430) (lf 138004547862550) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372063017957968363734) (lf 1108015258624950292) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1302559) (lf 13087719478) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 136351522422836) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 1130531062973005892) (lf 15101321431) (lf 15101321431)) (node (lf 3318163) (lf 8707746005082144538672) (lf 3318163) (lf 3318163))) (node (node (lf 3154485291) (lf 17046683715) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 139651667968076) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 792710503452475400) (lf 7449927719) (lf 7449927719)) (lf 3375425))) (node (node (node (lf 13356032135) (lf 116561319460899) (lf 13356032135) (lf 13356032135)) (node (lf 105564995961004) (lf 8265060165114212745244) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724066449) (lf 1071941932861472780) (lf 114912724066449) (lf 114912724066449)) (node (lf 112434676557187077582389332) (lf 8559928838321111941132) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 44533509398537) (lf 1134996726899245086) (lf 44533509398537) (lf 44533509398537)) (node (lf 1564843) (lf 9298167914032467279916) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 1071946881670430756) (lf 761931) (lf 761931)) (node (lf 8121032793) (lf 1108019656671526934) (lf 8121032793) (lf 8121032793))) (node (node (lf 1843357) (lf 13422362691) (lf 1843357) (lf 1843357)) (node (lf 680003) (lf 9371954895824997842998) (lf 680003) (lf 680003)) (node (lf 942181) (lf 1062958374113345606) (lf 942181) (lf 942181)) (node (lf 3260687) (lf 7674737355146901635140) (lf 3260687) (lf 3260687))) (node (node (lf 90673421184014633310388236) (lf 94567664025616) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127557309112516) (lf 136354475212896) (lf 127557309112516) (lf 127557309112516)) (node (lf 8121032777) (lf 1044913185854963720) (lf 8121032777) (lf 8121032777)) (lf 3162443))) (node (node (node (lf 15944059559947) (lf 1008895936393117712) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987297813) (lf 8264916051025648255006) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1098963530759962638) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 8560172032700990390284) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1204243) (lf 1135001675037114412) (lf 1204243) (lf 1204243)) (node (lf 4094074909) (lf 9150485876150976970798) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 1130533259983028262) (lf 2056395) (lf 2056395)) (node (lf 139104664527037) (lf 9076689887159191650340) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3557138469) (lf 1008922875703066708) (lf 3557138469) (lf 3557138469)) (node (lf 117111747289221) (lf 117660629778496) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 1107999867945271376) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 8560226107782356140102) (lf 3522845) (lf 3522845))) (node (node (lf 130303739076749) (lf 9150449830861283524624) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 91269867290632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 90165859352584) (lf 16040943819) (lf 16040943819)) (lf 3277145))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 90119) (lf 90119)) (node (lf 8707709974640019669132) (lf 109960827043856) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 138000520839176) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 936839987327189000) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217805837) (lf 13087408144) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170917) (lf 98966650126366) (lf 12148170917) (lf 12148170917)) (node (lf 134704470319301) (lf 96767425511444) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298262528114529304756) (lf 1044912086343942156) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46731190509573) (lf 918829992434565166) (lf 46731190509573) (lf 46731190509573)) (node (lf 16980123837) (lf 9150503890549486485550) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 1107976778201088038) (lf 6510321741) (lf 6510321741)) (node (lf 9335178535360133824700) (lf 9002947946860493013028) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 810742502000967812) (lf 1117009263874179139) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 9371954901322555981888) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 138004547862616) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 1107994367903858758) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3260781) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 139647641436176) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730823) (lf 134150821412872) (lf 16040730823) (lf 16040730823)) (node (lf 1135037413527748780) (lf 1044942872669356040) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7527046286980775231620) (lf 954852741669879836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968418983) (lf 138549069316126) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 91269867290646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204444672215) (lf 7305793436785970806798) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1302683) (lf 13087703092) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 8265006135112823734324) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1130537658700693552) (lf 16980353229) (lf 16980353229)) (node (lf 8389599297) (lf 1044926379995103270) (lf 8389599297) (lf 8389599297))) (node (node (lf 3288653861) (lf 15033983072) (lf 3288653861) (lf 3288653861)) (node (lf 57729259987013) (lf 9298276015816687157320) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1099008061853302892) (lf 15906676901) (lf 15906676901)) (lf 3391797))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 26941189365777) (lf 100066027552796) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388905489) (lf 1130511268005314572) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 130849266401288) (lf 16443662515) (lf 16443662515))) (node (node (lf 6420178585566483398790) (lf 819744752982736926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1007677) (lf 7896125292435443646508) (lf 1007677) (lf 1007677)) (node (lf 66526963769431) (lf 792723704772952100) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372058511608756486326) (lf 1044926379994693654) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 86441664369572064459407374) (lf 1144014371850010678) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575601) (lf 9298023804341949300790) (lf 12953575601) (lf 12953575601)) (node (lf 14967038111) (lf 1098986071620747332) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 891809489148756016) (lf 3178761) (lf 3178761))) (node (node (lf 15772016811) (lf 1144052854756982908) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 9298167936022699835476) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 1062926485121237000) (lf 16577798375) (lf 16577798375)) (lf 3195205))) (node (node (node (lf 4899086345) (lf 783715955024183312) (lf 4899086345) (lf 4899086345)) (node (lf 3691421747) (lf 8265096193911231774748) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 792718756098211854) (lf 16309199059) (lf 16309199059)) (node (lf 136905641320661) (lf 6493992581253686394892) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035389090457605734408) (lf 864785697394393132) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 2056371) (lf 9372062976718496792620) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 882796796832153638) (lf 1810643) (lf 1810643)) (node (lf 136905708437736) (lf 9002758795676143108132) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 15101075601) (lf 1008918477656555596) (lf 15101075601) (lf 15101075601)) (node (lf 1613893) (lf 109964048269376) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1130538759688732742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 9076689904751377694788) (lf 3277077) (lf 3277077))) (node (node (lf 95119232770189) (lf 7527055287578597376016) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 139654620758136) (lf 1925323) (lf 1925323)) (node (lf 136355080093924) (lf 134148203380744) (lf 136355080093924) (lf 136355080093924)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 26941189316623) (lf 112159850332176) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 138001997414408) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 882802288551657480) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95117487743109) (lf 1134986279256612880) (lf 95117487743109) (lf 95117487743109)) (node (lf 1098981675319574692) (lf 8265006123018195828766) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134155184283858) (lf 138002668584980) (lf 134155184283858) (lf 134155184283858)) (node (lf 69827109511223) (lf 9076861010750892507148) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10182981059645083369476) (lf 963865983540813870) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12684992669) (lf 9298113871936450363438) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 891809493645049904) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443678942) (lf 1107975676206186532) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412526040113556504708) (lf 1144030864524427348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 9298276011418640646208) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852630117) (lf 138005084799064) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 1062963868517204048) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221903) (lf 86871887822876) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040681671) (lf 698136016963354636) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 936857579513495560) (lf 17114718443) (lf 17114718443))) (node (node (lf 17043571204103) (lf 1008895937198424092) (lf 17043571204103) (lf 17043571204103)) (node (lf 16711606453) (lf 95669054717996) (lf 16711606453) (lf 16711606453)) (node (lf 135804116164807) (lf 114359611818006) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421719) (lf 891790797451083790) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164980977407000588) (lf 864791188510081078) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575599) (lf 7527172400960118521908) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 1130512371275055172) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 9076843010646034153510) (lf 3162371) (lf 3162371))) (node (node (lf 7046832167) (lf 16644333688) (lf 7046832167) (lf 7046832167)) (node (lf 44535120453641) (lf 9298113888429124780108) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 1099009161364930670) (lf 1892455) (lf 1892455)) (lf 3473719))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 4362477613) (lf 9150449837458353291292) (lf 4362477613) (lf 4362477613)) (node (lf 14027432137) (lf 1130517865075179532) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056519836713138) (lf 1071986461069115400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898509) (lf 954870333990141982) (lf 44531361898509) (lf 44531361898509)) (node (lf 94905178124558540946620442) (lf 9371864818334892130348) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 66526426865737) (lf 1130512369127571492) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440393817) (lf 1107982273275625494) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10671595665) (lf 12885450816) (lf 10671595665) (lf 10671595665)) (node (lf 1581245) (lf 112162400469046) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 936857584546742342) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 9002902917461288992816) (lf 3326217) (lf 3326217))) (node (node (lf 24741897609229) (lf 9150287701274697891856) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 139652204838996) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 738668406630367240) (lf 16040911047) (lf 16040911047)) (lf 3342661))) (node (node (node (lf 2885804043) (lf 900799095143424016) (lf 2885804043) (lf 2885804043)) (node (lf 12282388627) (lf 9150548916650155622428) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 137998239465486) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028069) (lf 7231916387398939181068) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14026940559) (lf 963864884028997667) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150015983770) (lf 100067235512366) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 936839992360697894) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 792723700276658212) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 1117004865827602499) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 112163071557696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1044949473161969744) (lf 1876163) (lf 1876163)) (node (lf 3293463) (lf 1044942872669519940) (lf 3293463) (lf 3293463))) (node (node (lf 97318390243469) (lf 7379508356586416799760) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162635) (lf 85221680726024) (lf 59928820162635) (lf 59928820162635)) (node (lf 136355080077512) (lf 114354578178056) (lf 136355080077512) (lf 136355080077512)) (lf 3539285)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 9150539902853831098384) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 8255111176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 1044931877552914440) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552868493) (lf 774708756574732316) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437260579116744491030) (lf 112160789856286) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761367) (lf 138004279394324) (lf 1761367) (lf 1761367)) (node (lf 113039213253971786519461942) (lf 7674584203072756809742) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10256632915856606773254) (lf 1116988376039227438) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 9150593962542034059310) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 96767425839152) (lf 8389369885) (lf 8389369885)) (node (lf 9408965512754617893054) (lf 7231916401692590342182) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811120685952352403462) (lf 14362894422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503794375) (lf 9150539933640156676168) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 1071984265065775208) (lf 7852564517) (lf 7852564517)) (node (lf 3457321) (lf 9076861048134287851600) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715651750) (lf 8264916049926136627228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159878) (lf 738675560435449868) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 140203773452463) (lf 1098987168514752520) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731956871) (lf 13087506460) (lf 9731956871) (lf 9731956871)) (node (lf 1581237) (lf 100067101294636) (lf 1581237) (lf 1581237)) (node (lf 135254830145746) (lf 127553751547926) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204310323383) (lf 9076861011850404134926) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12684861581) (lf 1008906383028650038) (lf 12684861581) (lf 12684861581)) (node (lf 12819292319) (lf 116560312827956) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 107760394633284) (lf 8523604055) (lf 8523604055)) (node (lf 3260675) (lf 7674728336952530599984) (lf 3260675) (lf 3260675))) (node (node (lf 7046733833) (lf 16912449603) (lf 7046733833) (lf 7046733833)) (node (lf 48933703852101) (lf 9371954907919625748556) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274535) (lf 1130538762775740532) (lf 7047274535) (lf 7047274535)) (lf 3473723))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 106114751783085) (lf 109961632350236) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027399313) (lf 1130531059214909452) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 7305550241306580729868) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26939175837705) (lf 10603749406) (lf 26939175837705) (lf 26939175837705)) (node (lf 1548443) (lf 9150548925446248644652) (lf 1548443) (lf 1548443)) (node (lf 12691900403601495457864) (lf 1044925283906158628) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8121131113) (lf 129749620555798) (lf 8121131113) (lf 8121131113))) (node (node (lf 12953313425) (lf 918844280247222307) (lf 12953313425) (lf 12953313425)) (node (lf 565315) (lf 117659958689846) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 138001997561926) (lf 15101305041) (lf 15101305041)) (node (lf 3162383) (lf 1107982273275953200) (lf 3162383) (lf 3162383))) (node (node (lf 59926403915789) (lf 7084324422609508073488) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 138552827412566) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 891790796242665480) (lf 15503777959) (lf 15503777959)) (lf 3260743))) (node (node (node (lf 11476787339) (lf 954852740864573456) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 136349911810076) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 1130533258372415502) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641074869) (lf 8560081960708442816524) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114910844559501) (lf 13087637548) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362575901) (lf 9371810776238875213870) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 1044926383417786406) (lf 1728715) (lf 1728715)) (node (lf 8389566573) (lf 7674728330355460833316) (lf 8389566573) (lf 8389566573))) (node (node (lf 1400995) (lf 963886874261880867) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 9150539929242110165056) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 1071971070926241872) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 8707908145663846449220) (lf 3440925) (lf 3440925))) (node (node (lf 130304007577741) (lf 9150404794865009737744) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 10402054152) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 792723697592205320) (lf 16040960235) (lf 16040960235)) (lf 3539287)))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 9150593946049359642640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 129752774836232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598572) (lf 1107982273275625480) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6346382602072256233604) (lf 819744752848519196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16577388723) (lf 117658348077086) (lf 16577388723) (lf 16577388723)) (node (lf 65426915254295) (lf 134150821412884) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204444672243) (lf 7674638246268285353998) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1269787) (lf 918833290969448500) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 138550143057966) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 1130533260654116912) (lf 15101304989) (lf 15101304989)) (node (lf 8523817057) (lf 9002803832771928522790) (lf 8523817057) (lf 8523817057))) (node (node (lf 1035927981531652258) (lf 1144031961552699459) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486466154191170060422) (lf 123158724870216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 1108013062084804712) (lf 15638241477) (lf 15638241477)) (node (lf 3457325) (lf 9076861061328427384936) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 7895990175650529263644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 792718755963994124) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1990771) (lf 1062963868517138440) (lf 1990771) (lf 1990771))) (node (node (lf 10671480971) (lf 1144000075715338268) (lf 10671480971) (lf 10671480971)) (node (lf 136352328237236) (lf 9298023798844391161900) (lf 136352328237236) (lf 136352328237236)) (node (lf 53332287348821) (lf 134150821412886) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372063017957968363702) (lf 792723697592205334) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 34636696838159) (lf 1116992774085738550) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 138550545711156) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 1062957274601717828) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 8781532981377116962864) (lf 3326211) (lf 3326211))) (node (node (lf 7181033515) (lf 17047249022) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 9298276018015710412876) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 882782497342062600) (lf 7986798663) (lf 7986798663)) (lf 3408193))) (node (node (node (lf 108862792384647) (lf 734172510832263184) (lf 108862792384647) (lf 108862792384647)) (node (lf 97318457409680) (lf 112160655638556) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229187940496) (lf 1098963530625744908) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 112434676557187077582258228) (lf 738667307118788620) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10035244958226898321416) (lf 1144003926154002462) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1564827) (lf 9371954890327439704108) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 1098968479434702884) (lf 778315) (lf 778315)) (node (lf 136905775554793) (lf 6494001601647080685604) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15100780689) (lf 13423370312) (lf 15100780689) (lf 15100780689)) (node (lf 1614019) (lf 136351656640566) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 1130533262130511942) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 891820484265033796) (lf 3408145) (lf 3408145))) (node (node (lf 90673421238059478307651596) (lf 9150359758868735950864) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 138553498501216) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 1062927584632881160) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391821))) (node (node (node (lf 24740957888523) (lf 1008885487811190800) (lf 24740957888523) (lf 24740957888523)) (node (lf 11363464594523139899412) (lf 94568603549726) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 102762974726248130400632900) (lf 10402054164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040563618513108) (lf 891789697939456012) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1543675923) (lf 1144008874291871788) (lf 1543675923) (lf 1543675923)) (node (lf 8389107765) (lf 9371846805035894243374) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 1071947981182058534) (lf 1663131) (lf 1663131)) (node (lf 1139548161054703836) (lf 936838888352776228) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414894044026257412) (lf 1008922877850550356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840311429) (lf 9150548936441364922432) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925283) (lf 1130538760359821392) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 8707800060372300988486) (lf 3359007) (lf 3359007))) (node (node (lf 6936768500368374268044) (lf 9371810759746200797200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 137999849668616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1062939679260966920) (lf 16040943787) (lf 16040943787)) (lf 3359067))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 8707709976289488437388) (lf 9150485859658302554128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 107762541953032) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590604) (lf 91265370996744) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 81000834017446539126980612) (lf 1116982327450206224) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16443154611) (lf 7896026205547059920926) (lf 16443154611) (lf 16443154611)) (node (lf 134705007206597) (lf 107762541953044) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040562678857908) (lf 1062926485121859596) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 46732801187861) (lf 918829986596020270) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 8265096203806836424750) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 1130538757541249062) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 9076734923155465437220) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682631049378) (lf 1117009268907638868) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172895966150788) (lf 136352327729216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 130852286480472) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 8707908146763358076998) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 9372062961325334003728) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027382927) (lf 138005084798984) (lf 14027382927) (lf 14027382927)) (node (lf 1957999) (lf 1062957271447273480) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582788) (lf 954848888547205148) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135802505322663) (lf 139648580960286) (lf 135802505322663) (lf 135802505322663)) (node (lf 103366625961301253300994070) (lf 96767425511446) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204444672183) (lf 7674728318260832927758) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1269907) (lf 1116991671687995444) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 105565196386356) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1107982275759226928) (lf 14832738461) (lf 14832738461)) (node (lf 8389402689) (lf 1062940778773020710) (lf 8389402689) (lf 8389402689))) (node (node (lf 2617548809) (lf 1117015863829921888) (lf 2617548809) (lf 2617548809)) (node (lf 40136939708425) (lf 8265096220299510841420) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 1130537662727225452) (lf 16443547845) (lf 16443547845)) (lf 3424565))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (node (lf 4362477615) (lf 7527136358968959959068) (lf 4362477615) (lf 4362477615)) (node (lf 53331750395921) (lf 891797947766325260) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 135247849783304) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 864780749256523806) (lf 1187857) (lf 1187857)) (node (lf 516139) (lf 8265060173910305767468) (lf 516139) (lf 516139)) (node (lf 66526426882121) (lf 1130500274499485732) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 882802288551657494) (lf 2039929) (lf 2039929))) (node (node (lf 12819095695) (lf 1144014369366499382) (lf 12819095695) (lf 12819095695)) (node (lf 1581247) (lf 7896107283534492270646) (lf 1581247) (lf 1581247)) (node (lf 2089183) (lf 1130537660042870852) (lf 2089183) (lf 2089183)) (node (lf 3211529) (lf 8560181059691454447664) (lf 3211529) (lf 3211529))) (node (node (lf 8633859947400709554314) (lf 1144052852273938499) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 9371954912317672259668) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 1098955282677071880) (lf 15638257863) (lf 15638257863)) (lf 3227973))) (node (node (node (lf 9740205138888510980100) (lf 810737552788455440) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 9150539909450900865052) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 882790748645785614) (lf 14295916691) (lf 14295916691)) (node (lf 136905641320629) (lf 7305649320498383061004) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956877) (lf 918828892922937388) (lf 9731956877) (lf 9731956877)) (node (lf 1400987) (lf 98967723868206) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 1130511269750145062) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 7231916400593078714404) (lf 1024123) (lf 1024123))) (node (node (lf 1008911880251736208) (lf 13691543628) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 46734412161093) (lf 9150485886046581620800) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 114359611883600) (lf 1892581) (lf 1892581)) (node (lf 3162391) (lf 936856480538820676) (lf 3162391) (lf 3162391))) (node (node (lf 130303739125925) (lf 7895990169053459496976) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 139654889193596) (lf 1663115) (lf 1663115)) (node (lf 128108541542600) (lf 96760244649992) (lf 128108541542600) (lf 128108541542600)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 61026184060967) (lf 9150503874056812068880) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 114359611817992) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 891809487940616200) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112709673787525) (lf 1144003925214478352) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 105563719991326) (lf 1499191) (lf 1499191)) (node (lf 134154714497220) (lf 10402594836) (lf 134154714497220) (lf 134154714497220)) (node (lf 66528440148023) (lf 936826793187524622) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 30238650327059) (lf 1008901984982138926) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091053) (lf 8265105211006091182126) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1130512369932877872) (lf 6241820701) (lf 6241820701)) (node (lf 1148555360443678910) (lf 8707908128071660404772) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1368103) (lf 14362001443) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 112163608428616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 138005219033176) (lf 7315693637) (lf 7315693637)) (node (lf 3260711) (lf 1098992666073038928) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 7084324429206577840156) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681615) (lf 85221546557452) (lf 16040681615) (lf 16040681615)) (node (lf 140203773485231) (lf 108857557303304) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 25840603766799) (lf 1008892084880957468) (lf 25840603766799) (lf 25840603766799)) (node (lf 1581239) (lf 7527082324569524437036) (lf 1581239) (lf 1581239)) (node (lf 135804653068487) (lf 138002668584982) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421687) (lf 936826793724870670) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164998020038606868) (lf 918834390481076278) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 7822320306140008218676) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 936856485035114564) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 9076861025044543668262) (lf 3187075) (lf 3187075))) (node (node (lf 7046750217) (lf 16643981379) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745223) (lf 117661435084876) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 1130537662861443182) (lf 7449944167) (lf 7449944167)) (lf 3506487))) (node (node (node (lf 4764852231) (lf 3441021) (lf 4764852231) (lf 4764852231)) (node (lf 3288702993) (lf 9298023790048298139676) (lf 3288702993) (lf 3288702993)) (node (lf 15101206733) (lf 85221547114508) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 1099008059235991560) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 963857187447529502) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564861) (lf 7896161321232462676012) (lf 1564861) (lf 1564861)) (node (lf 66526963769417) (lf 936838892849070116) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147497) (lf 1107993268392067094) (lf 8121147497) (lf 8121147497))) (node (node (lf 1302673) (lf 13087801408) (lf 1302673) (lf 1302673)) (node (lf 12953559217) (lf 116560447045686) (lf 12953559217) (lf 12953559217)) (node (lf 6510288977) (lf 1130517868967493702) (lf 6510288977) (lf 6510288977)) (node (lf 3178765) (lf 9076689893756261417008) (lf 3178765) (lf 3178765))) (node (node (lf 26941055082509) (lf 9371648630159615164432) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 123159664394326) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 747675606019325960) (lf 16040911015) (lf 16040911015)) (lf 3162439))) (node (node (node (lf 9597722763) (lf 900809545336029200) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 123155772080156) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 1044920335231418382) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 7305703363693911605260) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114910844559503) (lf 1008900885470511148) (lf 114910844559503) (lf 114910844559503)) (node (lf 1548349) (lf 8265006131814288850990) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 1130517866820010022) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 8560081973902582349860) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 1135019264605519939) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 7896161332227578953792) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 1130531063778312272) (lf 1876131) (lf 1876131)) (node (lf 3326231) (lf 1062957271447437380) (lf 3326231) (lf 3326231))) (node (node (lf 130304007577765) (lf 7822230214356251344912) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 137998238859272) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 5905760264) (lf 1925227) (lf 1925227)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (node (lf 91276186993368266130636814) (lf 117657408552976) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117504253868195217548) (lf 16845045768) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 1062946276330831880) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049477) (lf 783715955829489692) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544503578662) (lf 9150503881753393463326) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775721031) (lf 129752774836244) (lf 52232775721031) (lf 52232775721031)) (node (lf 113038991888536552793096246) (lf 6494001589552452780046) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10256777031044682629126) (lf 1135002774548742190) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592311) (lf 9298167915131978907694) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1044931880975925296) (lf 15101305045) (lf 15101305045)) (node (lf 8523849849) (lf 7674638259462424887334) (lf 8523849849) (lf 8523849849))) (node (node (lf 100617059360903) (lf 1117010363385823299) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 9298113886230101524552) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 1130534363923857512) (lf 6778560549) (lf 6778560549)) (node (lf 3375405) (lf 1062977062656868440) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 8781442908838841073806) (lf 94568469331996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999913480043151502) (lf 747682759690207244) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040911023) (lf 1107994367903711240) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938927759) (lf 1116978477548462108) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711688373) (lf 7527136367765052981292) (lf 16711688373) (lf 16711688373)) (node (lf 135254360342726) (lf 138004279394326) (lf 135254360342726) (lf 135254360342726)) (node (lf 140204310192311) (lf 792723697592205332) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14832345229) (lf 12215148598) (lf 14832345229) (lf 14832345229)) (node (lf 17114325175) (lf 117659824472116) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 138001863344196) (lf 6376054815) (lf 6376054815)) (node (lf 3285391) (lf 882802289893998640) (lf 3285391) (lf 3285391))) (node (node (lf 7046832137) (lf 16913031292) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874309) (lf 136353133035596) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 639588113840177160) (lf 7986864231) (lf 7986864231)) (lf 3506491))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 97318524526737) (lf 7822338307344378200092) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101206673) (lf 1062934733606715404) (lf 15101206673) (lf 15101206673)) (node (lf 66528305913909) (lf 7674485122781442850828) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44531361882121) (lf 13087522846) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056381) (lf 123156845821996) (lf 2056381) (lf 2056381)) (node (lf 12691900407449987498056) (lf 1130531060825522212) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121131097) (lf 135247849783318) (lf 8121131097) (lf 8121131097))) (node (node (lf 1286289) (lf 918844288233209928) (lf 1286289) (lf 1286289)) (node (lf 581699) (lf 123157516910646) (lf 581699) (lf 581699)) (node (lf 123709958095056) (lf 1044943975603830854) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211535) (lf 9076861030542101807152) (lf 3211535) (lf 3211535))) (node (node (lf 90671650296583557193433100) (lf 7379472327789397770256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127556839325892) (lf 139652339056726) (lf 127556839325892) (lf 127556839325892)) (node (lf 1908841) (lf 936826793187459080) (lf 1908841) (lf 1908841)) (lf 3293511))) (node (node (node (lf 7453250302387237781643) (lf 954870333050617872) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 138548935098396) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 1071941932995690510) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461525) (lf 8707655913298387664908) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14027202705) (lf 1116987276527599660) (lf 14027202705) (lf 14027202705)) (node (lf 8389140541) (lf 7896107279136445759534) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 1130531060959739942) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 7674737337554715590692) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1466531) (lf 963886874261880899) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 9298113881832055013440) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 1130534362313244752) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 9076861041537218084932) (lf 3473693) (lf 3473693))) (node (node (lf 103915460010125) (lf 8265006115321614434320) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625468997) (lf 90170355646472) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 882795691481792520) (lf 15906726091) (lf 15906726091)) (lf 3178841)))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122137102) (lf 9371954874934276915216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898083468) (lf 138004547862536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 891820483057057800) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7526974222789667537028) (lf 864776894858919964) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819292327) (lf 123155906297886) (lf 12819292327) (lf 12819292327)) (node (lf 47834326425623) (lf 138005084798996) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775538391) (lf 792711605648752654) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 237595) (lf 1008905283517022260) (lf 237595) (lf 237595)) (node (lf 4228309039) (lf 139649654702126) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1071953478740197424) (lf 14832804045) (lf 14832804045)) (node (lf 8523817025) (lf 882796792335859750) (lf 8523817025) (lf 8523817025))) (node (node (lf 1035923583015338118) (lf 1144031966183538774) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 136352864600136) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1130538761970434152) (lf 15638241445) (lf 15638241445)) (node (lf 3359023) (lf 9076870070726705397868) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3277175) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 95667980976156) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 792710508485935116) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986913395) (lf 1107999865461932040) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480967) (lf 774708756708950046) (lf 10671480967) (lf 10671480967)) (node (lf 516157) (lf 7527172396562072010796) (lf 516157) (lf 516157)) (node (lf 48934106603593) (lf 135250333057046) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372063017957968232630) (lf 936838887815544854) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10551816850382935736334) (lf 1116992771199623222) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9371810785588483047582) (lf 139650057355316) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114603743) (lf 1130533261996294212) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 9002893910262034235440) (lf 3449251) (lf 3449251))) (node (node (lf 11745468587) (lf 1135043456478969976) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 8265105231896812109908) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 891789696731021320) (lf 7986798631) (lf 7986798631)) (lf 3473729))) (node (node (node (lf 1140924423) (lf 702640711203520528) (lf 1140924423) (lf 1140924423)) (node (lf 864788446912544912) (lf 9150503880653881835548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1107970729880502284) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 792710503452540940) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10035389073414974177288) (lf 783720904101576748) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 2056383) (lf 136350985551916) (lf 2056383) (lf 2056383)) (node (lf 1007711) (lf 1107975678689460260) (lf 1007711) (lf 1007711)) (node (lf 16712130805) (lf 7674593222366639472676) (lf 16712130805) (lf 16712130805))) (node (node (lf 1581201) (lf 954875276826345507) (lf 1581201) (lf 1581201)) (node (lf 1630403) (lf 138550679928886) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 1071965573368102982) (lf 843843) (lf 843843)) (node (lf 3457297) (lf 8560181070686570725444) (lf 3457297) (lf 3457297))) (node (node (lf 90673421238059478307602444) (lf 9371720687753653223440) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12175328511995280900106) (lf 139653010145376) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 136904835915977) (lf 96760244633608) (lf 136904835915977) (lf 136904835915977)) (lf 3440973))) (node (node (node (lf 24740957921293) (lf 1008913528579162128) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363716799950764785700) (lf 8264925058224903012382) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 102762089264516544363790356) (lf 90170355646484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618513076) (lf 8707754992490189996044) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 115460667555987) (lf 810743601377476654) (lf 115460667555987) (lf 115460667555987)) (node (lf 4094009373) (lf 7822338317239982850094) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 1130534359494672422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703804) (lf 8560226089090658467876) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99517413499013) (lf 14228414548) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 9298122889031309770816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 127553751547992) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 9076734941847163109446) (lf 3408159) (lf 3408159))) (node (node (lf 8707709976289488486564) (lf 7527172381168909221904) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 96760244690952) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 1098968476816801800) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p28601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16f41ab908309461f5c34d90d3900e2102868c5990bc9433e2cc90cd8b8a179285ec173034120ce78088330b8e42f436386e11e0e1b8c77e8f050c7e1bd48648ef521970f2c2ce85e6a19300bc23a908f0cb61cee39d87caa18f211c41c50c582e642ba861c3cb0b3a43062e385e6a17b20cc8398ef51dfa42f475f50bf8e8e019a839c5c7079641ca85ec04706aa00bc0338747215721243e290aaa17700bc84790b78d2a019a846c5c70bc920ce7808ef7211a1b1c0258efd0dc21b8c7838f05214218fc37a87d1109220cc822865a8003019c00080b0905f17c4417508d9dee42342e28f07216b012c77e90a10f9e211c3a2806700563ae2846cefd0096423478390a10f9e211c3a290b6a14b16742f2508da16a3b7c2e0908d0096429485bc067005e17942ce8ef4a14b0d5c3a687b90fb242dc852838ea11b0a3c75f804b06ae126c846838ea1731f4482650a38096428c03350b78ad6179285ac04b06ae05cc2e481a11d7e0a3c1518f072106128c846c7cf0faa211c41687450ed6019c0018118905f1f5c403882f0c513fde2e38ff707963bd41aa802f21193fde1af839d208a3fda859c5f50c3d42c615181a0a15f0acc0d050ad86aa00bc855c36d08ee3ae2822c4791d711a663b9877e8d2b41143e2455d8d32157434a50a9805e423a853c80b0aa1429624a86c0a1471d343dc87d9209942861ab85bd09320e3a84fc229200d42766fc81af00ca427476f5093a126177284ec05b1dee16cc1ab8ebf00863bf424d838f0fae201c40f86db0bb9078e0f881e305d9426e1aa8efd1d72126c23b838f06da42667e687d0a12f15e431d5095801600542c38f010b1207d477a84130141424e1c69091a06a206a847c3550b26423623a836c89731ee43ec838c87170d5c1c544b7896e13b425c508b88c612d2844c6410b4e160a843c47706d9421683d87d4a10716f4251838ea103166c37185e8a0ff20f43ac507d8c821b7c360507b905a1daa83cc541072612c27e5c05b1f9541de2b28693102a212441d4fdf86763f7a83ac3cf20e716742f1507189d2138c19b8710a0df1a9c805468782e200ec0c2468187c210da312c6870ad61a02310c6250ad218823cec8310f392dde32a865716ed41b60dd821ca0d716ac0c650698c82169c33f50678ace41962b4863a94b7020c52d506380de0312830c06f0141417e7dc82ed0c9209c2361c6410d051afe35f85730d85100e1968402a0bb0d7428b8519070d1eae42287aaa0b707fc10381c1013d416625986baa0af01bc04f50558252048c04f505388ca1932828c17503820092827c0190b0541362e0838d86ae0e32825c35700aa0e3a41ac82d106941260b985cf0b05411e29e8436a08b21243a35043a06a1f92820c7cf108e1d1281fc1bf0465213e42787eb908a1faa81ec0c5086d40ee2c186ef0c8e13fa81cc5c30bc940de1aa836aa06b211c3e7503389d613f420b46438dde190a818c3550b120edc1b546438c8613fa817c1bf00ea0312816c67b0e011c4e2a28148814f152c19e87128147028c00680a681c3111c070502b8a3e0dc420b50298dda150c35b8710a04f19dc33485828e071bb4198853f0e22172c182851b0e0617d480b44db8a7e4092201c1bf04aa08e21ffc3ff09b6100a812c6ed06621c4a811c4a920431cfc3c0501f97b61c5c5ef501d97022f7c38d8bdca0371494381501987ca1bc42a3862d0e260b6c2ff50178dd61c0438186410b42160a399c0090e661cc280ac6ed0d3a1c44276864ca0270cec38a50118b3a0dfa807c59f0bcd40367f8874aa0170cdc3874487890a121c27f50098a9a059a803c1730b92067a802c59b0bc909be13782ec94bf147c20d47fb86be0f342e3839c8e6f1cdc3fd84d49473277452f80831471400e1a782628e2b1bb438a4ffd86ba3ff2800c35d02e200fc0124fff88c613fa7fec387089a0e1263cc51f09fd20de42487629053211c414473b8e7620da63bcc7918ee13fa7fdc5ab007e0e0a7fcc8070f951e2642487889fef125426a4ff5804a01de0948076844b089411182ec9faf3f5c1b64ff38102020c51b4ff1905a1fea7f3c1731fcd3fbe28c83e1089e105a7f5c4271fd53f9e0d085c90baa0f5a3becfe70ef93fb637687129fd7109411c41a38dda068c2e785d30e293fa60b981a29fcf21544044fe59a22109c6864fe3837e08e27f0c51f09153f7e37685470c721c4a7eec1730baa068a7edc51908b2105a7ecc7c70ea720f43a94fd7821a3f563e48fd3905a1d92411c83d10453f461858fcf8dd61c0a7e6c8490f893f2e2ea81a09f93208c41e87c69f8f20243f7c8550fdd1fce3b9880a8f3321343cc473f8e7e1fca7e2c52508393f0e26a8fc18f8a21243fc4fbf8f4e21143ba470f8dda1c3a7dec7c510922072428c1bf046917b62e285e28bd717ac2b385ec8e871d0c4284fbb8b961af27dcc17502ee0bb27dbc1bf04051d063a0875f01c13ed63de8773909a1dca3d2c84d0f4921c61b0836309fd21be438886f00493ece23084a89027099c0df830705d91cbe39788130ac91e8641887a08f3f21543cf4fb188c612327d7c7bb1f5b21543be478590221e12429c85510a53eae18381fe8e871d0c3bc4fa9823e01fc0988a0f81c21d763b9884d0eb927765078acb01022772507c07f010a283a7d3c5ff05ce13fa7d2c3e50869) (q (ReplayFast.packedGroup 6 0x42c2031c6392025000675f8eff00c61b8c78286e11e0e18fc00085bf1dfa1b1c028849d05261a5c42187b90ede43b2256c4af0959000676f8eff0002171c02d817303420acc031478f8a3e1232003c0070161000677b80011dfa0ec46fc443d87c213fa21cc43909de10f23aac59308f6197a398c0b1072f211c3aa42a1907a20aa08dc1d30b1e0fe41b5406380020e7c2f58efe800721543d882cc80033bfc00080430e62016c02c8edf1d7e37e474a816b00c61b1c37086e31dfa3c1c78282930b7e127431f8697107e210c41687b90f1e1d2c3b781950232046c00180af00cd018e02c8e951bf23afc02d8edf0b8e010c77e81ab1dd641cc77a8b95072e0a847838293093a17941aa858500c63ae2150ccd1199e17942b587c50d82031c064829d054239a40f18ba586a2098a5caccd10bd242042cc8f051e021b5c37a8475174a2e5429086fc9faf03f4420c477006e0432398ceff0e620002417c47909a91f2e29e85568e633bdc3988edf0b8237e43e586c70dc21b8c77e8f071e0a191424c863f0fae201c42090e30d2d1f2e3988edf00863afc77b85c106ae3bf424d838f0faa20b43b58eb901fa04641498f070b8a20ba3b2c7650eb11cc675f8df91dee1f2c36386e10dc63bf47838f0509361cc4322483b80561f3e3e780669073166485948158ab20e323e7c74d0f721f641c547cb8b9220ba3e2c59d0b363bd48678f04800300046fc449382e63f2a247c48f09ca124a3c9c73b0cbd1e3618181fc8ecf4264847438586ba0e123b2c0b120fe1f4a3b1c7c51092015485c4063806e11dc07e836d02321f0c02fc8470ecd000677f800100c6171c02f85850ec61b8c782859321b23bd23b1c06300be171c2c285e480c7018c3638ef700963bf437086e31e0e1d8c782462986ba00f485d406380c63b7c77b804b1dfa18a478390a109321f5475c8ebf105a03f4149876b023118a686d805e826b082431440639dee018c775804b1029018e02581ab019e3b7c74a81730b92068415190dd1e0d017e03186c71dfa1b8c782805f0eca3bdc3708f070b8e1e3477587931dbe3afc2df849d052604d23c9c5c702e6427c0d08ebf1e060a3c24e85b702691e360d590c51dbd1d963708f070dc63c1477e86c70ec7428424c87318f9e211c3fb904509a915761f0843a826b18fc34b883b1072212442387c50fee3fda084c7090ab9018e063805f00c604d473480d5019243a47758e951dbe0d4408490731dea3bf43b2828f02d642b43e588070f220984104822d032a16ec781436b8be2182a084c1351cd2035477590e91dbe0d440b5806300be031c77b85c102120a3c8758209032a1e4c3dc87d921c1088e3688bd882130d5c15e82731dfa3ae475f849b01fa0e3c3e888490e621d8c004807b021104d6031805f018e04d476f81ab1dd60dac1118efd1dbe3c1c2df90731dea0d540b583510eca0a3c1308209032a42ac3c6476586aa0af41398efd1d723afc07e84771fad088e1b590731dea171c09a8edf03563bac03180c719a2333c77e90ad0f9220b43b283510bca098c2cd8f0508ea400c15e82731d72088c75f5003853a0a840f1436b826a018c02f836b1ded20be2f285eb086316741e9436b9dbe17041ab8efd1d723afc07e849b21360e3c77a87d50b3a20b43b581190526433478342a581fa0462111c0fd021904d6031805f018e05cc2e4819f03420ccc2188eeb213e088c781881520e63bd477e82a51e0e0d541478cd1199e3afc24e829b05da07c409a80a307d20dac36887090f96434c2ae42a58b9205cc0cf82230342334466782a503e2400a40ad09f1e0617240b9819f04123bdc86888150b7220ba218c5c902e60684147805f019e3a541518ebf1e0e437477b8efd086212743e188470ece43b608c80fd1d7143762e48173033e08c478185b70412434486e882f905e3c02875c35104c143a606a80c91dd63a54873c227200d10c603785c706be3bf48568ef5007a0f2c012839d086211ac25a50e58aea15dc01250e18096413286ec5bd071942ee2098382895b12b427f50af8a8213fa846c5b90c51205684f8f030eb316e41c640019dfe20542ac855b0b0a423436390bb1e0e438478086e3215e3bf47828edf0b26012477a80010b8e170c77b8f032142126438490dc800306ac77580490bce0f2c77b90a109321f5c3e787d3100e211c41e88410e8a1d6434b869303221c1c3848f030bea0002870d08d0b1a1b8c78250bb8dc242362c2908d21b642ec76f90e11ded12e625c8792a1c33c1c024855b0ab23bf485084990fae201c42090e11e0e438e1498ebea1c33bf43688696a1bf126486ec7d721a61a4a86dc585219942ee2c290b58b921792419c69d0b05191602590a0854f191417642a5854a0a9c17648159dfe20cc2cc90b50dc63bf478290af1dbe012485d8ef5102a3bdc2e390d98796179a40ad0b50dc23c1c8578edf0b7e01243718f050c7e3bf436390a1093220543eb85c3100e3c0c42087090d25205685a86e1215e3b7c0d58eeb1e0e16fc024816b0dc63c1431f8efd0d8e0d5c85084990fa21f5c3e787d31092201c423883d102a21043a287590aca1a4c34b85ef0e0e1c240c88f03000318ec11680011d2942be0b985c9215d433e02390baa16b20cc2cc908d1066433c78390b51ded435e0758260a1ab212440a85648d37) (ReplayFast.packedGroup 6 0xa7c2b381e18316062414481e105d90d167288dab1b5243ac7ab80ef1d7e3cbc0d38f130b3e062c0c481eb03c20a14176822b068a0982875ce511b5636a40d581b11e5e3c4c02b90eaa1fb00a406490fca1e316e4025802901ae1e26820838c83ef3e7c7288dab1b5207dc78981b5034e06c40168f9d1e5e3d5c75f85c91d6a3b6488181c903e2068402d8f8921e21d643e887d51f9a1e247f890fd018e03447ca835104c2065c88285e5057a1614139817ca20b43c436386e31f363e8424d908f09aa3ddc238840b079e0e02878ce51073e0eb41d390f0a1fb011487e51039ca207dc78981a71e5e06c47ab81b51f3a440c1a580f104c5440e2e48dab1b52068475f805b0872440607a8ba483ef39440fb8f2f035e06ac7ab8f9d03da43da0fbce511b5636a40fb8f57036e3e742cf85c921ff062c112c2b90bc907de0fb81ed03121a1c2b38569050a06841128015033a071c14f82eca1fb1d64820d04100cd07de14481f6a1f716a40c550f989c612d287bc59f031143d623190aea1e711dc1b641f783ee0612878cf951eee167440350ef88563e52876c3f3141943ae2e4859f217a067c0c58779031143a62d5818aa1cf0b6c10150e38b560622870c49b1f3543760f681888e6f1cdc3ea50db81fa01a4018810986ae042440a50b9806e0d5407e80091fad107e2a084b088331064273841e9fd300dc85c483f8baa02ec0cf42318462173c7f4482b846220fa40ac0531055200633185828bf318fc847869710021f22038c1e90bf201c23f2c03307e6112c3f387e51f9a40d440a50d9838a160a869c4f309fa10da867c5710c3543262a4814880e301c40e34fbd9f7a17727ecc58f00d200cc0e980871fb240da862c5c321a140c61f89030a023404422550bb88ee135285cc47706d142c62cd85c50dba1792856c5190aad42ae1f08414a13b0cdc176509b9fe21f52843d0a10932421a84cc51b0df942562c385dca113168c1c350878faa3fc426b50858f6a1dc2841c47909b141ae28b848aa087410c225484d8066213282cc59306d9414e776849d1de50cd62a48335029141362ce8382a08b1714816c6e10bd140a621d83e1203701cc04f45598ab240da809c3e1082d40463f487c6a01f01a43994ffb8b461daa7eec5c90bcd3f2e2a581489f5314fc2ab4ccd9996333427f4815902a40da7d3c5990bcd3c1e39687c29e0717341ce48558b32178a426c3f3206121262d18382908f13b427a8436908b13b42464843845220fe2e7819e905b138c41640099fa6002241ec5d5073920c62e3839c905b139c21b48198ba6416240bc3bd2191204617f8fa88d37014c34d41a382e6068a407c6f11f4d201e1ae8842900b170c2f3480386ba42223e0c35721051c0e375902c89b71c0c26d412f823e04ba09fc121027d050e09081428def1b9c37b417d82d205f2098c11f026104ce08f8132825b047c096436986aa0da21b7c35506dd05160908144828304840a0419582d606521c7c357071d1c2e374870a87230d5c1c847b787761eda3c3c7c10f0d1dee3e0877a8f732044407473d8f721cf23a6c7b90e991ce640387388faf201c3eb476d900e1db23f0c8310fc11e5641887948ebf20c43af47a7908a1e9a3d9c84d0f651cd642687348fbb21343ee47b590aa1ed23d4c8550f512006416883e8fd320f43f4475190921d421efc84707bd1cb6423872c8acb20642b247ff902e1592270c80509c11ff640084e08fb7200c27047b58ffa13823d9c7ff09c10f7e3ed83de859b1ed416647358f660b32004c73500111cb639680088e731ce4004473d8e7a00223acc04f0eb119161d886449e0305c48354eff8dde414a77ec05520991c4e09287129def1bac80d4eeb86ba404276fc5c9201d03fe09380fe8c9b1bbc32641c782ea071a386c6ed0e191c463768710833f05cc0cf419d82e6067209cc123027106360b8818c831705c40c5418782e2061a0c4c1710311066e0b9819a87030d741c0438786ba0e1a2ffc6f10bfd1c0637587008dff1bac37f46fd8dd61bf21cec35f073909c60bb827088df0d8c237418582e206120a4c12502911c16375870487070d741c1437f86ba0dfa031c54700c53afe02b90e69d730cdc81440a78dda029a6fcc05b1fb9333e1ae8ffa9087102c1c1420788c612c2100c20105a6081a409c721167d1ede01b90128f6317d430d46298b4618a23bcc33310251dbe3bc82cd10221eda3b5c3e10835045609d838d210a0452084c7330fa100066fc87b11d7237e400081af1dbe1dac02d84af1e0e3bf43698ebf093a333c77581730baa067c1148f031f960a3c152876f0f72210c0844ef5841202c274ac1730546174c0ce476b9d7e1dac75c4e698a9220ee1f08434834305cc0d0819f053608923b5c0011bf23bdc0d78edf02e6333c775876b00ae20ec78382a30ba63c040ce483b800237e40d78edf00ae3a541d984a31076032477a8e688ed737e407e80011dee0ecc1ab81af1dbe05cc6678eeb095e3c1c84184a30faa20b43b58119051e3bfc0d044af82e612ba809c3550b12421a801c13b02cd3fde7da834290570d5c4154f0588f60db61aa836c9e0308a421c4eff8336173c11384389deb031c6678eeb0002425484e4cd18b660e32667c001036e37e25cac5170aad20ae24d838e8f8b05cc1518fca8f63011c75f44af8ba6))) (q (q (ReplayFast.packedGroup 6 0x12ca8a2c5a30b4212228a1c6f10bf717ec27f514182ea05cc119513f8cd619e42c1513d8ae6159c341513b8a1244e2161c06501c9077e27a84ef0969076e0ef82c303b544e617f807f02612a462988533152144de291866f226144d605a839b087144c61888700a21b14a48864f0f85e6090c8984ee39bfa3c3c0d78ee284771a942a18710846f08ec16d8236a2671a94031513183760772897c53f225b0cec7f6512b8ba60672894c6590501449e23580fea24b0e6c3405123860a3f3a0cdc057033544862498438a23f1e9c13f511d8a86409288dc5a5031136ae7e785a11b56187a84bc573212d44660e5827c8f2f000c3cb81d8a22f151c81251158b4a061a889c6a70e211e8e3c287a2a2230b2c13f510f8b521694382510d86223f3a3cdc7a70f3512a623084c10951442e338870087cf1684859407787ce02cc03b50598a360c3c29f83371f9e1c447f6860f20b1441e0469106a21306fc12b80bb0c720cec11c510781120092881c66f21dd44062d18384a1df0c3c870c51b0e010516190853702261a3c0a2829921af1eac3c0508f8b9e0672841c057047141662e590169feb119c07f4f1b834e3c6a7e1c77b0fd93e862d2818a9f3f118c259429783220a5a7cec05700491eb63d087ac859b09940c882cd0f4208627cdc6430d053e5623184889f13181453b427784ee000a7bbcf7707f904ce17c850b010a041c0994f778fc21dda7abc5a9030d3cbe0fe81c30c353c4e2cf818681c3020c057824502860384761c75f0f053aee023804900963b0a75ac47709b23fc401b87c921e53a3623b80371f860db2118c0570461394629f87108eb71b6441741e188f64162030c1e100c239444158f2f034e1d6c789482b80ae20aa3adc1e100c239440d781ab1f3a3d5c2cf822d0eb640e4746818b056e435a746c6e31f423aec7cd84790d8e0784030803f1eee3a343e48ff109b2153c8774e8d9ca200bc3718f9b211e3e826d5c5790d051d2e01583bd21e507867288ebb03c23cbc3a581af1f3912e62d584b88e9707847978e510e96069c789474b80c2170c728802b1d6a01142cf8dab1eae1d6c81c86c70dc63e6c7d084791d1a019c3a3874b1f9a3fc484784d91eee153c0f58f949d1b394406480d11d1a3e540f691009b57078479781ab1ca107866d58f9d1ca207847ab80611f1206c47894f898b9e167c81c82b3057242f4005818a9e0b166c37190389deb151c3884dab83c236ac7ab4ed9833e1de485e4dab836e3942403c7f1094917f601e8380853f16ac01f8386853717f40e341e180c208a42e7819d100e018411485cf033e002c0ce8e511b5636a476c8f9d036a3c4c14f829b03c13b6603082b32071201e2b4863b0a8e1f6e19b87108e630a2c0c544b9807e0e12200c59d079e0f8e01e8806869710043f087da868b167484141f78fd21d220f8c3a7071907ae1e785e683430f8c2ff41158b8e0f2c84040619f3e39446d58da900c2002c01381151f3a07dc0f58e8d007a00ec7bb8f131d76069c0d885971e5e3d5c2e48ebf03423ad41a581f1008a0d147ca80d100ce1d1c7e690f31f350d1607a826283ef0d140fb8f76868b16743ad41f79ca20ef47cd41eb822a3e74013800b1ca207ac7ab81ab036203547978f130b9200fc85e8ed91eee3aec147804701fa019c3a2874900be1fa408c849503ee3e543fd90e11f1107de72880d507e6112a0f5c1151f3a009c0058e5103ee3cbc0d385bb1e2600fc7bb8ebb068a3e240f581f71e5e0d147c485bb1ca201243c441eb9ca2069c789803f1eee167c0248027001e36ac6d480c701923ad41a8826104c6082411581bf02fe07ac17687310ae609c414784b903291cc62f286e31f363e8484787c3206a205476c43459ca20d1406b80c91f2a109c75a43459ca2012403387470e8a3f341cb83451d6a109c7ca83f31fd23e6a1a2ce51009201a410a80b083ef394475f90071d6a082402280690192019c3988744822b009c005800d1ca206bc2d781b7036a3cbc7ab8f13007e00ec7bb8ebb1d1a0efc0fb8f891db2394402580fd21e243f47ca8eb5044e03bc0cd80c5051e04520fbc5891ca20efc0da8f13036e3d5c0d78f2f1b5636a488385d51d6a068402280c903d60a2403381870e8e16a47e68f051f4101867cf8e511b5636a40fb8e8d068a01847898ef51f3a06bc0db83b31e5e3d5c8848f889deb0184789859f0eb73e6c1cf8e51076243047c440619ca20184032839f1d1a36ac6d481b5034e06c47ce8f2f1eae05cc2e48ebf1d6a3b640348ef51f120d7c02d84930342067c418828f05a6082424a854101621d6c83d8119096a03ec27a8ff49deb39441d88f9a868b39440148dab1b52440c7c483451d6a011406480670e8e1d143a883971dea3e740d781b7036a3cbc7ab8f132213016c2ea81a103d60a240c24ef59ca20324034804522123c4c0d38f2f00b63bd480351098b8e3944014859f0312072404383e921063ddc1f98f9521d70f342f3508387960e0a1a2ce510052441c7ce90eb068a3d5c7ca8ebf01ae3cbc0d380491e26019c2cf87470e96062c7e68ff105163aec7d091090d8e3e6c2a79082a21341cc7bb908f1f35441e02c8e51035e06dc7978f57044e44162ea819ea20739446d58da921e23e5487e8eb5068a3e740d781b7036a3cbc7ab8f1300ae089c0cd819f0536) (ReplayFast.packedGroup 6 0x2762518c6e10bc9276642085e492f311d439b48419a2a0d7c686835d1a1213cc27584f90dc61b8469184891a4e12c423a849912f1205e33787008c7b30040b88cc502e6069c6704377824e04a48724049822a30f417382dd0026004401383771a12300468a83bd102e18f42e185c90b8e171467082351a1a349c02488410ecb4104322463d9802342468a83bd0eca166417382dd0bce17941e6863d1a1a17d402589d900ce210411a8a0985663f9a4ecc3bd0e8e1d147e690352152191469186dd1a4d1d962cc876511d311342f3476585ce0b742e185c90b8e347c67082351a1a012442088f518ca01a410a8764902f0ddc6848c3d1a2240cc1f988e88c7b160c30d86c70c7a1bcc3318d230b26205a474cd111a2a13cc27585570a9e2eca1bbc03f198a30041bb8c84908304a409280c70192031463247538cde12321bbc4f309f2069c67084af0b9242f46938ca7051e011c68a84b5093a0a9483d87d50c8a34341e58830822b0b9c16a820311d2045468d8c3d0ea634246008c851a2a00fc66281d5024613cc27c81b5034e0ddc68b8ce1095e172469384b5194e42f424e8a33159e041c1558ab086ef300401f8cc509d613e41bb848d036a069c68b8ce10b9242023a9c115187a346c474802709fa048c27584f906ca163c1fc841d0ea630046428d1509160ef43a584770f9a295c3a6807f00ce28240258049008a3434670883f18c91d4e27584fd06ca107408a8c3d1a360fe416a82e7040632141b284eb09f2455c68a4115822a307408a82d505ce080c3a981b71b211d4e0d8875319b11e2e1de8d828ea7167c0d5818719f2172478290bc82fb09cc420411591d2045456a8be9155e27640be83f922b6301c51883e909d613e4775908d091905f656a811511d20b54173820317d22abc4ec84251816304c0e980271596456c5f8817d0f161d4c8af8d2f80d2032c0434acb89fa13ac1b283a3083a2afa4ecc8e915aa2fa455784fd09d62b2c1b283f9083a2762565d15b180e0f3c518c1b3183127661cf88e9022a2b5416a82e704062fa45578c1303a610ac5f680cb1a5e28c44ec4aaf9826074c16a82e7040613f427984eb0836303c1fa85570a9e2b1a518c1231462301c5f883771586041c557816105722b1c2658acaa2bf10ac5f6417d8b2205e40e9817d22a206cc13d85cf183242046125157891611dc5614fd988ee2e4a56acad5022a06dc62985c318a60b541738203035606c461b8c351fb242f256ac11511d22b548ab915f22c206dc2158c6ea2c306dc8b08d39007e458e0d88cd4a2c303541d38d2ea2bf10940db8d56a2af13f4275841b15aa074c16a82e704062b241fa81b71ad92b560d88ad49a9b455c6a683c31aa1455e1d683b11acd42362e186e320e92b5656a915103a60b54173820309fa049c27584f9025240042cf841d229612440d58ce5190234041fc847b15852b5608a85c303a60b541738203217a2b547ecc59f1e263c1615685e49a5f0fe47ec4ad58b8642f416a82e7040613cc27c84af1946337c7828cd3096a337424e86cd05662b52410c2e309f212bc8af411591d2004400982d505ce080c27e84f305ba13ac17184f9101e455c11a8821036206dc846811519b634bc6ca508d85c613e461a8c531a5f167c2e484af22c1045627584fd11d213cc27c880f05ce0b748ab8235104206c40db8115083a08e4013801100260b5410180d5211a458c1fc8d2ea2c7074c05d89d8a11b423469c858f02360fe41d38827904e3fe481b508d83a6172417184f9095e42342cf91618b06457e8a5864ca11b13cc1c484f9097633246518cdf07f2128c56241158022004c17184f9007e30d466a85c90b3a12bc2c1864d210204541cf83cf199643c4000482185ce0b748ab823509d613cc27e84f9101e23a4008801305c620841b2915b036630642e4859d095e160c3269081022a0f3c21a482197d2074c16a82e704060b748ab8239184217c410484fd09d61074603811b07f2208441480bb13b242348aec2e705ba2fa460580d91fd6303a8adcc07007e2fda697cd2b084e34ba8abd15722b62fdc8a881b7033e172466a515ba2ae45440d881b3033e172460c5159808e0a928abc4eb09fa04a40939001083a0b54173820322ae2fa40d58c37033e17240db8c52a2af074c8ab83f91591455e60381ab19ca067c2e481b71a7142861e38d3291eb04a40928451018923a616a82e7040613f409384eb025223d468d8c3d21423314474841b083a0d74012817319c215dc2b781a903d6345a474ccc503aa049c09488e907f234241ae802502e633848a6c1a71801428616a82e70406454a47ac2d505ce080c8a690a1024e04a48ab81d311ea45528a9c1270252454a8abcc37034a06b461a90f718a545564788024a2a706240b8856d004923a6093812911ce23a40124d2f9a5e0fd41f88c429a5f312c1fc8d2ea2a345440d281b117f5454666081ab17ed453e8a781b3035a33028a7ccd5034a33d28a6c2d505ce080c8508127025233e48a6802502e2453a8a6c2d505ce080c8508cf9229a453e0d28cd8a29b15b40c450a1824e04a40b980250ada42848a6818919b145360d88c1ca14342840e888f4a14315b485081d311e942860c48c348e07148418587028e6f126439b90a0a2970a2c0c35149810a04c2503c4c90996281a8a3c36306be)) (q (ReplayFast.packedGroup 6 0x1240d880290092015462581f709fa13cc27584f90ab2333402590410d291566024805512b207dc03e85590252049c80081ab0ea633a22acc0550092312c82180550092312c4ac81f700fa012c0948127200200a441f89571dfa0e342ac8ce492af04a409388f5a0021d4a41fc04b216d1d4e1e98ede8d43350464c81e1229636b234ac4fd09e613ac27c8ccd00961a542578ca30f82337a34acefd1981040e41c843480fb13f4093812309d604a46298c191ada355c0148c4b075a0d5c02586a10d2a073c66a9001082e0f5469c8a5112aa01f464990bf1f9a1ccc08183688d2b314c60c8d6d1aae312c350804b075a00a427e8127024613ac09481b119aa05c4800841707aa34e45288abf12ae00940bf8c93165a041c033869506d11a86093812907e623d469c41f792b2012409381290d42306447a804912b201543508d6d1832312c6298129024e0d7c3a98173004a009c69c83b907e607dc65a46a18ea6015408a86a1107d282e331864c8d4316641af85f52092175427e84eb05c613e424990cb218a1a8420b864d0cc6186a504c1731fb920fe094812706be1d4c0b98025004e0e2402a804909fa0b9c27982dd09d613e45048417220a12bc11c8715096a20c441f8a0b189630cc6ba8d67195a28646bd4c3389e613e425a82dd0e2a30cc6a08d331a9228646544c3389e613e425a8c3321da313a619c39f05ba13cc38a8c3318be32fc1f981f7808e112c0fb8066986728341f98c5b1866286624e87091431282e27984f9096a13f4275841717d2303c6038bf522ba304c61483f3093a282a504c7530baa432a3a9ca0917f601546078be90ea6171c08a835f009213f4173812705ba13ac27c812922a205c48008417180e2fc42458c1307e611dc7ee82351842083c57f4fdd8b320b8c27c85f5218a160c37186e10c99282602a8049024e04a462581ab22a230dc6769001005228246728c8119e20fcc7f487cd0e9a32940238066941333b41dc8ce48f13198c380475392b2012460c81ab19e9015602489590ea630643c482e700aa0b7421382390356441467a478992b21d4c60c804918a60154093812911ea36546ab85b9183203540148d39074e012c3c448f5a002458a3a9c75300aa13f427988f50b8e10fa47ac75300aa04542cc90eb22bd23a6014802f18851d4e094812705aa0b9c3a981fd200204542cc805505ba049407680c5046a172476f8a090bc91d4e08a859900aa012417382dd0ea623a485d844d200e3f9c7ee88f4a00f015408a90bb089a166417382dd200e3f767ee8234a00f42ec2268049228e401c8ab515f89fa13cc21f5157a2a217ac15b8f12a28f42ec024845113d227e4872c24313b542ee08a82d509d6188485d8700991f07848548c8ea17704542cc861f0ae234ae37185e48ea7166427584f908120f3c1bf861f0c4215c43a9907491d3012402a81150b3234ac310861d0ae223a2695cc071842166417382dd09d613e469590bb17f608d4107914b184a2fc4248847b161142ee2e485e51e26423615690bc9a57166416a84eb1a5617248a84d2b8bca2086371870080ab045402a88210b3234ac8594acb805a00a461a4821822a01544ac8049183217d40d581b119ea33540b985cf0b4a454c4108a318026160a02ac95900920b9c16a81fd159601545188c53005203546bf81ab211a33d46ce85cf105642f4637828f196a011424e80670e8a017c1528c92a11b06ac2578cf49463170c08a85f505aa0b9c0fe85a502e213cc16e84eb146242ec388908d1dbe113430d87010cc619c42c18013031542ee2e185a50bc9423617382dd0c7610ac1194a318b86045416a82e703fa16945184d2b8b8623a202ac959022a17d416a82e703fa16945658129024e40040b88c071832170c2128c0b182634ac2c18bf10bca11dc363908d17f601543708c1318161cdc614508d8d8e304c60590bd10561a845f68c29009e1cda695c4251826302c2e185a509e613e42f286e1185212c424c8994959704a40939001084a2ac46058c070746304a558cab1074e0ef46a84ab19a560ec46994959822a0b9c09382d50252256484690bb159640040fe8ab09597109487283bf07662b2a872cc0b074a301a846d08d2177256485d8c0f0782304a85dc3c7078a359a846c049036e423456a8048a143302c1d78c12a11b256402482e7024e0b740949001211a301c1d28c0b084e08e40d6910517f54236094812720022b3e1df90a09563168c5584959959e2562625c0db01aa312a7f3c0cf01aa30b24acc95918253c1627e84f3086925660248127025225645678c0720022b560d98bf6959f06dc0244acb884a34aa558c4092165256602486db12b12abe025838e92b306dc2c481ad17f625643db8bf092b312bc61485b11f79162e2fa904880932b2c0248d17022a34542c58ab1194e049c0948aaf004a0d741af8d0d07ae126c4ac4aaf955e345a565c0491a2e162c09384f30252451c0128aaf82e205cc66281a919c1162e68a80491a2e13cc27c8aaf19c212bc6938ca7096a162c1cf83af107a34322c5c49d0da630042c58127025206d466290011a1232143a58fc121752ac61cf83bb0782342468883778b460dda557c1af180127660da8cc48b1716242c58d09007e331231ec047194d0dde2048382809304a409380490c7a00941bb81150b32) (ReplayFast.packedGroup 6 0x21be4fb8d3d033e3644639886f13f70efc60e486f8bd2279c62b8127025221bc0648c1c93ef04a4093900119b2067c4fe8d908bd317a44f3c6951ae203cc0cf8d9113f6067c6c889e71ab60d7c093812911d2009467c8171035233624f3c19f1b22048c09489e713f602740f689f693fb06d460e49fb807627de60e81b519b127be01e840b20a9279e0cf8d910d2a35c44ee840b1a7a0e9434a8d7113ba102c69e83e9033e364460e85890b6600bc4eb903693bb0b9c16a81230252027c051803b03fd275e02587c3206a07c22f4c1150d2a03dc6b8419f983a275c0cf8cf90356069c68d8cd9007607b48a9419f8d2a35c44eb84011a7a0b9c16a82dd09d60b8c27c85c9033e17a41af8feb11d203d401d85e719b2325c2cd8da5051a124413d847b165e01944f745e98b9242f44eb890b1a3606c466c803b0b3e062c15685e893af275c6ad86951ae2109c6398c57183a03242e3811509fa0b9c16a84eb2196179c20e8d3d0b3e081407b81230f1601224ebc1150712242c67c89591dfa1f447e685eb183a049c09481a719b21b8c8008d831b4a42a469e4959983a0ec46c1490b89fa13cc75f909f087d16e62dc85c10b7a368467c8da904523a52474c127025205cc02d80248d2b23a434a84f309fa110421b48e9983a1a544748cd9088213f427981b1034e346c67c805b108610ea34ac8e919b21a5462b8129024a275c68d80e912160164062822712b233e2485c69518ae275c68d80e911d2336422089dd183a015c48549dd89fa13cc0948125018a08b421a49d791d21a5462b844105ce0b5411f81ff01ce255e27e812309d604a4051809d007a1052474cc1d11d233e434a8c570882275c0f681ab1a3523a622084fd09e623a402b895693af00ec27e812309d604a405290e3082923a634a8c57007605c422084fd024e13cc094802506be10dc34a8c57025200ec22084eb09fa049c800841501ce415234ac44100f223a4639869519f2015c3f281148d2b30740d58d1b11d231cc22083510d2927360da8d908fcb089c02b88430fc925660d38c1c9217069c67c48e9983a02a422084fd00f213cc474890b000a255e02d8436921723a4054844109fa13cc21d80a9088213f42798229042210da47ac731091923a667c8029008a033403480a9088213f427987e70356069c68d8cd90b3e23a4058907f0e9210ec2e185e7073e019a474c44105aa13cc16e84eb042a368481c86e11f9e155c3888d830a9e20fe1a8901c907314e40a147e799f206bc6c847e589fa13cc10884348ea71d4c4fb8a1d0e3e287a3a9c75313fa1ca451347538e421c744fd4695824613cc275812501d6155c0b345599a3e06ac67e43919a2e0ecc686421180b64412106c79d0f7d07de66d81b51b29063e4ee89cc82fb048c086c12502cd04260848ce1036e33d2084c1ab035e345a081cafd16d2091c67081911695010e00c801b0b863f72018c00500622fb45fa80591816015427984f9182612cc24d80b5142d00c660080050206302c02d8bfb006206b460c4031980200140818c0b00b60b7405482e704662fec106816b17ea2fa4034804300160b540be8599021207f40c5827309d613e41458c1317e21234612847901fa00c44858009801204320becc01000a040c605805b05ce002c16a8203021343dc8a8410398260e2405484fd09e610dc0818bfb17ea126c27984f9071212cc5f48c0105ce0b540848209042230840be80050b9e2fd424d8043211e0a3c0c7838b0faa41ec1528bf08333173c504418f873e0ebc0fb4109800a040c5fd8bf5093613cc27c838909662fa40348055008604240cc818f016241fc3e98391071616cc1cf81f79f4e30620c7c49b17d2300417382d502fb080c60e81d315a504265fa849b09e613e41c484b300aa279c0848c19075e115457b4109824613cc27c838909662fd424d8a3d00aa279c5f482e705aa11542288edf160207f40428aaa82070e240548005031e017203dc6a50961015602a807b0196033c5f4407b80aa001403d8be9185a015c0d58c3680f7015406a8bed00aa0354609805501aa001402c8c0b00ae2fec2e08bf50086126c5f8807b052630a45fd805522a206b460c859f00fb1b84866407b854a1db43c88249032901560028c3d00aa31940648c0080ab010c005812309e613e402c8057180234346708ca701ae00a40b585c11a22015468a84b30762126c529807b021203f464240559a2a0e7c2e088150fa220dc0d781a71a2e3314642859f079e062c07e817d1a1101264ff89c9010a275a002c055000a303c0fb804909fa13cc21a8437035620ac6764005822a01244ac805503ee01f427e82e7024e0b542798129000a0fa40818c4b0ab210d421b883903fa4004558882b0d2a0fcc0d58ce48d2b311c8518c368ab3049c0948acb200223a2081c00507d201244ac805503ee01f408a84fd05ce049c16a84f302522fa41f98c07200207f40814005822a01244ac805503ee01f427e812709d604a42ac8be91816036434a8bf72002105c6038f05107207241d0803308961f943f380050ea2021a34ac55903ee015427e84f3086a0b54173817903fa2fa402481cf022a256402a81f700fa166409381290b8620e4819835d0bce0dd48aa455980aa07dc6a6804900aa25640fb807d024e04a42ac81ab036230dc47a8c348ab3)))) (q (q (q (ReplayFast.packedGroup 6 0x3d41e9803d08260292028c4fd09e6189c21f4035824607d42cb80a3007a10341e9402d8b320b8c27c802d02e60e5c2f485c917da0e7c03e8d2b18522fd4326804d006a0a3c24990bd033a302c00d8043041216f43e0858318421f4c2f78709054218aa01ac59900fa30a401685c91a56309431f84f317ea13e425a85e9073e0e5c01a805b0086302c61087090d3500d684f890b09fa13cc3fd843a805b16645fa8bf101fa304c5fd805102d6175c11f812309e60b7417184f9024a01f425a82a9185216fc149849d148604644998a870ed21db41a887911682065417a831b068608243df82610f2a03ac07881b917da2fa401a900e805700fc02e40078092001c0bc85a500ba07bc8a58027007e061c139802b005a456c60c8c1317e216241dd90f30f923f4c7eb8bf4805b043c0168cb5035e3292087cd7f035e33c2016c02d1926366469c8593023900b60d78acf190234040878ce48057012400385a503de061c139914b00ba00fc2478027001600ec0bc823f09e60b7427c8397095e210c38a84b5005605b40168c6f18d6318463d8c67159e043e08790a882db32d46548c7d196232fc65e86d30b121d2c23b863f0f2504f641a865e805b01140168d7f1a66313c6c58acf019242dc647402d805a12746ce8d491942162408ec74b021f3f547eb402d823a048c092802d02da05bc47688a9119e266c17f813d0dd21e5a016c10f194200b462f410f808a123c09285b9192632746438c2f159e16c436990a908ea17e41aa80690f9a2a64087873c8b7300b46298c5d18862b3c36990a90c7e1cea016c045019201a485c8d391a8a2b3c3ad900d00cd00ae27984f9096a009c8ad8c1317e22fa45fa8bed18520d547eb847701fa01a4026849d0ec225d4396400789fa13cc34a800717ee30640b4802d072e00ac2dc884301ee10ea2dcc695000e30645fb8169005a00ac1cb805b01ee434a015cbf5072e2fb40268c130056304c5fa84f305ba13e425788430e2a30a425a8a1918410e5e3f280570f6d00b6063802d17da015c2dc402d98262fd427982dd09f200b425788430e2a30a425a8c21093a1cc2016c04d018e00ae005805b0b2e302c8508be90b66436c5f840078d2a1cdc01580070016015c3a3802d018e03242cb8c52805b1a5439b802b1afe001c02d8d5709360ec466a802d008e1f3a003c6950e6e00ac66a802d1afe011c27984f9095e367425a8759000e1d14033839f076220f46ab4007893a011c81a839700be19146ab821109260824113828f0e8e001c08c47598d2a1cdc0158123018e16e43a380c901a2314c6b681f783ea1034051402b836a334c34a8759078e13f427984f90056002c01e84af108630d425a81f70fce332c108883d044e0f2421d47e7a1e243f40008c630f6f03bc2dc402b808e06d466986950eb231fc015835d078e05cc27e812709e613ac27c812911d2009466680570b661d1c40a87d90e9a019c06380c90b2e30d23acc1b519a61a546648c7f078e06d427e84f309d613e43db84770f861f2481a8ff10fce337c2578e9500b6015c1148ccd0e8e1d640fb47e7878e1b4c26a849d1945165e09181290b2d1e2e67e81a719b51d5600081a719d91cc63848bd68d2b1cc434a8c188e771cec3aa474798de06d46314737996a06d465147318e6233d40d38cd48e6306bc0da8cc08d2b2fec0d48bf68bd317247d345b98252049411380c48b2f07d404e41eb8b4a07ec0c4419f990a11dc68441158b32430202ec1ef2235012660e8d83033e356c02e8d3d022a33642cb8049073e32e424d81b11a3616e455787d11f9a1d2c64b419f822a336402486951ae20f344e6411580ba34f4024839f0d2a35c40cf800b004e00ec08a8c1d192e07ac6ad83cd1b0636443db85e90f9a1d340d7806719f20114882822718e507ae0f58d828bd3067c60e800b0076045462b80c7019227f463941eb833e3074025800b007604540138049073e1a546b88123024a07ac03380c708a60d440b341eb833e01241c4805d07ae167c69e8c9708ee30740258027073e1d1c3a28fcd206a07843228da51b5217a4866419f833e36440f5859f0e6117a636386dd0e6e01820f5c6951ae201240cf8d91183a0f346ad805d1a7a360c2cf839f1b4a42a43e190350c8a01f46d4419f983a175c0cf8d5b06be23a43f3419f80ba175c024838907ad04062d4873080bb1a546b8805d18ae03cc4f7405d8d2a35c402483c91ab6307402583cf1b2216cc6c1839f024e13cc27584f90252017466c9001007e16ac64b87e700ae31cc65c84b30e62126c86d8da5091a11e44ba405d8d2a35c40248c1d079e2732024c049033e0174639805903d5017660e85e9009202a402e81011a7a430c3f345e9833e012402d81eb92b2356a0cfcc1d020234f434a8d7109e60b7417184f9033e36442ce81eb0b92171c2e28cf91ab6018415484bb1972128c1498b46833f040469e8049001613ac27c81b519b216ac398848d070904060808d8306ca13ac27c8c9709163f62080c78b183901260cf8d9113ee34f44fd89e718ae067c6c881150bd227dc69e886f13fa31cc034858900660d5427584fd083a0b9c16a8123183a032402489c910da08140bf8c9713da041c080836d008a3c1a4fec129024a27f2437c5e913ce04540cf8d910252049443789fd818a089c67c81af1839) (ReplayFast.packedGroup 6 0x191c2c147658a8e1c323b0c2b90ead1d6e1288ad68eb30dc42474285850a0bb23abc72517b518d631a85828eab1abc2c141a1838606823a9c53702851d4618d81428e9b1134815474b86320c5c58c877916b51d2601d90dc8e8f044c29b81408e8b13d420a473d8a2a44e239dc201040a06fc1304737843a1e7c3dd47318a8210ea350c393096d038619280e082130f1c084439787c20e5a1c6c52f07191a6e2d790948ceb092c87241f1809607c231ec3ad21e118ae01b90f287bf0d641ef43cf85fe1562150c53d079d067629e819c83ef0c2c15041eb860207aa0dcc5470371067e28c819e81eb03d40fb45ef8b52452a2f4c3bd2151078601b81e08b7f014c3e040c38a92030a2dcc03f21c5165e29491308b2b016c41e4593807e3c022b0d11103ad1566289914889fb144c7fb9148881b333c31481fc880f14fc3ed43cf87c2113c21d43cd85e609441a143398a1e44e20bcc51302f1030e19c80c302910e5e7fd84168723408c0a040e382863b0c071438d897a3eca1bbc54b067a1c42171c67509190a8633886fe844708d411c806f1f3907ae28a8130837318cc351870c833f0f84227841a833b146422785568333186477b41898c5a160a0bcc081026105be1988b6482db1a8c419411d95f22d941258a0482330cf47e5410f880e103c27f41098b1242a436c8fbc8207147c1f090f481df03bc08181b7035e3a5a081cea103563a6a077cdcf1ba206b46ed40b19b9e06946e64067849201767498e97034e374201ac127025200d2028c44d0d01011e00d904e808b0f3c1bb404389e60b747f6403582e200ec012403189e60b74388402987920dda013c3c90812333a003c049000e009c0188109006a00b4002805b004e00c401a802d000a042402b8028806b00d44ec8d16806b06dc8b14029806213f42798029087d00c60138031180230640168ad4805317d401382e309f2042401a81b70362355c6378cb519aa0d5c02580cf0b4a00b40028c530036002c01480692092062c0c4828b0392324c32680fd1d2a0824058875720fe1d4439987d30e9234bc2b081f100ce0fa469c839f199d00d601383911a1a345c31e81b50b6633141c6802d0fb2015461e874d0052019a013c045004e00b4002800b0b32062c01880471a4e06ac68280430b9200d415690d0808f13ac013802d008e17242cc80050016062c14582e305ba0aa427985c30e2a01442e3857105aa1c0415a82dd09e61c54013802d00aa166427e85eb0c3601741e78f0480bb0f4c7ed845b0ea501460138599005a0014005818b0062172414585c30ab20b9c16e82350b8e13ac27c85df056e12348808ab10e12040a023c027005a0014005859921fd00d617382dd00ae08e40ce402d807607aa013c4f305ba009c2e4803517ee011c8628c2100a23fb46148bf509e613e425a802d1825011e5fa84f309f21b8c37084b5184a30a4609849d09e613ac7d3804701de303a023c39f079a0f3c6058c0700a61f0401c8766806b009c2e484fd09e613ac27c80351946011c02e86c70dc61b8425a8cd319ba337c24e8fa7073e043c1e683cf199a25e4664410f99a613cc275800101df155c2a78bce80bb328c27982dd09f243140288cdb1fda337c25a802d19a500d60d880ef006a014617382dd1d2a420c257403585ba13cc0778fed1a3e329c0b485c902e6166417184f91a4e014401a85b70e12343425d8d230c9a0d5c251863f0b2a1b2402e40ef8b9205cc86288411fb9017683b899f0bde160a028c2dd09e600d46938ca70b920b9c27584f907120d7c02d821111d2282400282391a2a12d47f5803d1fca067c24e854f0aae12245df40358b921664695402d893a043a013d15119c245346624007809213f427982dd09d613e40038599005a00d402280270c4e1c54028805d01de1b8c2f285c7096204740d38ccd0232337a08ec2dd09e6189c38a8d0519d2046624c810f8e12088a077c02d006a014402e82dd09e6011401386270e2a13f427584f901de16b42e384b1021e069c6668cdf0762126438486d11736177c5ec410f9a023414674863f0d9a1c2486f864481df00b401a805105ba13cc02280270c4e1c542cc82d5024613ac0928fa70bca1c040778755079e0f34087854d06a203dc0b3410f8d8e13ac1cf805d09fa13cc27c8ebb021e33348438cde821f069c6408d0119ca165475a40ef80ba13cc27584410a9e155c41f405d99e2069c669405185ba01140138627006a166417382d509d601740f7803b0056061c028810f0bca0adc131825b0e0208f431080ef2065043e2cc82d509d615c4380861c80a316640f7818700ba00ac01d80510ae2187430f8671206611342f540518b3207bc0c3805d005600ec7d385e50ce218842269032804f166427e82d509e60b7427580270bea170c8628fa70dc61c44380863b0c361874116844d03ea10dc1e59012804f00d401685990f16361c6d8805d03de00ac64c8027030e35048a58273077a36b4350863f0d9a1cea01ac4fd09e60e5c2f4811d008a043c01a40458b3201f201ac051023a357c2f480351b0e13f41cb84eb09e613e463b839f005a04645658044823b210c00d8198808b011462d8db101921d9208cc5990b92179402e81ef001642340c3405189e6189c2f4839709fa0144087c3cd087501461cb8050806b048c09481f5006a)) (q (ReplayFast.packedGroup 6 0x319256ac33d0dda04947dc8ad51f9d3326352908a998b273452d4ad58c1e2b52660c6b7211532fe17d8c651f7e31ba325c64b08d609c2610c01d001e027a141c6ff0c9e0a0a29ac535184132f61c983d899730c3c0cc4cb59f6a3192658c42b2191205e2908816995b193c37f4281820e0a02654c16d194314946504ca78c02448a652c5210e01328e18287009943184c33686fc8f830cdc3e048018a4a3bdc380860d0c26200264ec5c70b05326633786fc992f121437e4c938c021bf22acc2650ede15624acc33712b1323e116825e845f0c5c1e64075845e01d2643c7710eea000c3d391188397072c00149ff837627fa642c26d05d932060df8fb718ff07fc63ec03b0f7f167c0c542c78cca3bfa10fc6390f7d086e10f82c7043531ee2cf820098ef30cc27a902a98e715048454c6f820e44a2635c6730cca18d2633c5c90f99319617d850f020e04ba3a3c3210e8d2e6e03f8b9b0e79318e01f90e884fb1dd43d3827c8533044c29b829921ae0502630c17b15ad0a067df828098bf19cc2c14c5d807643ea330c01f0022027a32ec36306ba12222adc6610ab619720ecc2f303b118d6317863498b717dc21f4067856a019a62bc5390652050241cc32910712bf657e823c98a7309c37a8c1e989718145d94c47862e0d0a621d01f17b930de1c9890b8a82242a55cc253049e2ae261ad121046d30ce1b88fe0985f05d40b982349853435c14a4c258b4a1872610c6910e15307631886370b051ede37787b697f7093c56b4bf7847208cc2e790bc97eb27dc5374ac78616442a52dc757170128d628f8ffe8537296c51a8081158d01d603a829a94e73ee45f84a6594ca29cc06480d11ce12fc62948123221a2b542fa80a697db149477b860d15a9296e03f8a5a97d319443974be188d613fa5ecc3372225077645481dc978f2d4c5c04bbf8a3e10524ffc3251f5a1e7c0a1821d0a5a27fa5dac11f0edd2e9e27b84e909152e6e3bb879d03b52da63b883271f5a1e5a5adc07f1ca52d4e3b08bde9697152c43847158b861c525a3c68f168311841c8c53707212aae3168aaa965f1d74072499b85ea266a596d0630016415a58cc25317012bf6249843e959f2b3c7778f1b1c292b3e56781af036a3b7257bc39309652bae19080e295bb3ebc3cb4ad58dd60ddc053854b0b961d6a567cdf503523802565c387053e00f40fe4abf8b9e18ea557c5471fda1c443168754955718cc89f4679860e19e430a86fe953302040964a8984922c4a543c30102f129fe1ca84388ccf11a434f866704d513e62a1912c89e713e427984b294f7386c37a8e16817b02f4864406780ce2e02539cdd11ca6035c74e4a659ba236ec0668e1094a713ec21f47158b8a1c52528d02f20c6080a521c393147b150421a4a278ee607aa50fc2e103f901be2a0806e943b06445ab4a198bca40e42e2870e9413189c88b41898a8e06e40c48fec93ff189c7f649fba11e44ac38749e79ce6384c0648e9e80cf0d0403349cd8d4e0dda3fdd08f0ff5242e42384b290db44ac6fc84b68ff737e40cd84388eaf1d5c5ee47c18d6e1c52033c2b900ce1d8638f8bda850f180437f420d9fbe2f7a033c2b900cd07ee35390710e01071e338859680cf0aac0338bde821b0e541e940679fbe019a037c7fb0965019e5ed8b130f8204344fd814b061214a409c80790ec22734886860103f60834063825f0b2e19e4335883f02460a2c033806f10da18340e3828683f727ec0868761139a165c33c866b221a052c18485290272048c30781f503d207ec5898287907e1f040638a9f050e019c1769063008e0cfc05785470c661c3434486b312161eec1a182c116ae05145e74067815e3a7c3688ea31d2a019a106ca7f14f60f341068f0e89bf0e4c1e942918522137c0a1410d855604324e4c82b02311d6e43890168e97018c3f385d3046904363b089e7021a2724381875b1fbe2d6c5398add178e0c5c17a83431f6a0ce2086c25314de0c1c3b089cd13ce27ec0cc80c7021a3f7c17a8bb50e9627f67fb817893f71d845ee49e793ce1d8441f87c117ba29bc17a8ff70e0627de56b833917851e4e29285210f25068e19e854b0345279e4f38a6e93db020450749e7860e1d845ee819905ea20fc3e083430f7a1dcc0bc8bb293b30b6c10249cd8dda1bac5f049c99fbe2f823c9c2f50f2605e419c8ac6933f0bd40bc499b8a1e04c24bcc393087125d627284f5083920ce0bb883283871bc40e182ec852304847d6879f0522000a3cbc5390f2d25663538ef490832b5c39e8a6e8a4f2104589409b8136149a3a0c5471fd902fe3a08782817b02fc05e490b9f5a085c54488e916a5085e3d4879f0322085a476c325028523a605783250ea5233e78788a98f3a1dda437c0a90231085e14b82cb042d21b6831800b20c1182e7e4860a908302bc54f40bd817a00920d1c1a300ae046241fc24b162509ae135864c907b26844d28582906709a401247458a3e0dc43a284888523085c148813e8a4f149c09c47558d6a1d523fdc4f508691f9e11a87cd04711f9601e83da8fb73ee486c82ec8fb30c6c18b8a888fa700ec87b47c186321f023e7c057095d1f3602b90bc8f830c5c57547bf86763f8a3dbc26b05d91e5e05781428f2b044c09f479394ca05e45d3478b8ad6159c360476d9f5e0d0a3b4c03d070d1d863b08b808ecf) (ReplayFast.packedGroup 6 0x324e1df8f66990f0bd40984bf597ea3db41d38f8098bf05d40ff4c4397ea388c5fdc3a51c5d2fd61d983bf1eb92fb6282850316d52f663008006973711ac1344b7d8b3a0e1252bc5090a0a140c52b4b6f85fe093427e4b679b8238f41fc8e209513138c5444b6396c6381c0d28dfa96c706c40d58ee0811f023c0124a69801a002c06245078a0e14242818a6896333de47c583b31c712ae62d1837e8ed3168c3b442898efa0502142c28905092aa637682672139297e52f8aa9035206d47034aa99bf606bc7704a5f9e1239040d38f24945f0c1c0c0859b03fe0b841464a1594be2df42658b6e84d309a407f4a07810228ba4eac46321ea108425949d393a62752500ca07142a133c50049e3819e034c71c49d593aa2aa412789e293a7094c4e94a8989ce10d2539ca7316ea13245b34a73899e132c5b14297863e0a5a52fc4c5097a2dd221fc4f5087d274e123824d13a528c629784a493ab092412089d4945713943264a1d98ca286634c8746827f0c94090813e8ccb199462f49ff87c202542288a5e84630cf411849fb8a42151c80c86fd1f9e409c16786331fd927de2908c98939306e42a389c90c1a40624e4c80119520b3c38849a1823e041c6438c648433090410c43e78b2e0f9c88647cd8b42187a10cc1bb0431164e2758ca7000d149e29090270e0109f6083827d18c90a0681c85c320c9084e32b8280827f3eb43d48003027e084c14a428380ce286a0ccc06702be286a033c0670332151c141429d84ca336a141c59303321f3419b833b062a2c641418b8116722c4c293829d16ae0bc41a187bb0f3e085c10d86890c4e1c323e6c7cd03320a0c7ef85471fda1c44313868913411f3603a89c9061a0664376807502463ee42c985471fda1c445ec862d0c661f3452d49c98b262c64141819917022a7c56b831b079a1eec7ef8b130a4e27fa4d0ca891626149c54f829d16ae2ce4192821b04ca1eb414b47cd824614a43ad476786623bd236dc5a90cfd164e0ac8074853b2874589429b867a048c376831114e50a0e0a5807484ff19640838de480eb031c141816705062c6414d806700ea0664376812506ee029c19e85cb0b26272452d86f3061e334c13f82bd053a2b3c35781c30db6004c0c1858284ff2864862827e8db743ec0c585a50dfd164e0cc8283014e0ddc14d81190dc22c642c9428383320cc415d8283086206642a3902505360cc40a882af1fbe27ec36d852701dd1b6e5448593885610cc1ec8b9d00ca3382141c19906623bd414d8151055e0aec0cc83311fbe151c54489fb204a2b3c2e585eb143215ac3608393050610ac293805c8863167c50c429b8332031c1a8829b04c110be438876709fd0a6e14d8166862704042d48a308563169c342429b814e08b408c41878a8e109481241858c2a19b437f4075830a031c0b3818500ce0ac40638263157201d40cc8377014e172c18982bd00ce1b845678687030e328414d4313867a1f347e542b1830a031c0b38199066e0ddc4e68119054606640538185018e098c0338ab900ea32c4217843305062b3c88a86870b263f1414dc29b1cd636ec0d78e74850717ac2188a18846304943768fb917d906160cc833100ea0c140338bfb05620abc0c282bb04622b3c7ef89fa84bb3bb436d8eee84630cc41828a190b36166437f41858332031c7ef825c80eb031c141816700ce066419e80a706ee049414180c704c62ae437689a102320af4370823100ea2b3c0c2831293430a0c662819886270c4c82f46498c9209c2429c26505330c8414c428385762fec0338bdd14de2ce456b828318c22f6c180807f0eee1dd432a879d0f4e15820c2c00f0309210608f8121145520fe29084888f37139483c419983322f7a04dc30d01350666033819916711e5e2918097861a025a3c9c2fb01022cbc0bc427f8b361bfa0ccc27f03320d04129831d05e22d4c80e89a513420c3c40b8bc306861eec3de8fad0ee6319453785290b2e44343c4866d0c1e160c41f81bf02962a7c41c80a90c6e1e4c11c8237066617542e98b57096e33523c9d10d0a520c3c0fa81388e170e6425b4535835238ea191c3230a690c9e193879683332e040ac827f060629bc17d879303322ecc0bc87711f5a214c15d8151153e0ca454f8839015214e45ed827f0f2e2c4c2018627055e1c2c3468b568f270aec621427f80ce09fc59c428390822f7213fc28305e20c741a08bfb16a6407456b817b06861ef43b987990f4a1e4c2cb910d0c9e180413f82cb03b11e4e56b8a6f17ea01fc3c9866f1926076a158cf57222a1bfa141c28302b22e02141c06705062ce46218bc717f60abc5ab8265060a29bc56b82fb00fe05ec1588bc30a42448c38086010c9e076c3cd827e85630bec083827d06710a0e5fd806714de2ce45c08ad705f605ec1418bdd056221045ab8b9b0eea099437a911e85072b5c03f806716720bec1828817178627dc08387770eea1e743d381db03ae1804165828299d309941404add860a205a41fc83f063a019c59c814b05e22c4c54f8add0685339634f8469096133867098e15075e383a105c20b0529337e23580ff05ca13fa66ec5d12075336e0dd82f90e691bde17e86f6812f025c09c4cd98c861a12625cbdd18962b5a66ac747179d1e26187878899a73ee418789a8999b0c3c1764ccb8b4a186a140c2fb0502))) (q (q (ReplayFast.packedGroup 6 0x1b246cd4101835e340a023c1010b3e009c023841d0ffe0da469b8d8d192207843e190350b7e32ca1b4c0470cb6009c24c86450fa21f547e68ff106d21b342f4882f19110da632d804702021a2420e859f0ffe19143e88fcd004e351c1b48477193d0da6017836d06d21f4c1f485d8883b167c37886ef02e2177c2c184f1071213dc34484b1132a12642518cb2808f1074080865b0b3e1bc437781710c56177c2c1804700261efc370908d0b1a34a2315c41d0cb618ac1c486ef09e21bb427b8d0b1a9620640d58ce68c57167c20e90cd09ee13a42cf87ff0912196c0b88d291b1e36d423a862b0de21bbc2c186d7130d18ae2e4858d8356341a20ec65b0b3e0d5c27486eb09ee309432f90390bca42d42d685c50c561ffc24487d30be2163420e8d4b1b6a363c68384750bd205ac5e48bcb17d21f0a2c6c58f0b1a351a20ec5f109e20e2427b85c5096216b4376868b083a3632345c357093219145e98bd7131e1f5c34585648fa713dc274848909e20e242588da71a7e36143e98060904b275c2f447ff8dde1bac5d3867c8c57009c6a18d891b4636cc2c786450fa23f343158c9a8cbf04042cf86f10dde05c42ef858300260ae43df4101804e197c3ff882502021bb422e816317461bac413cba10e362d92412c59f100a009c17482df1b063b7c11a8af90dda2e8c50282490e1234a23ffc59f100a196c3ff8d211dbe06ac67f47ff8cbe167c402865b0096009c08085eb1b0611743638db30a9a421c6c4465f81da197a32dc59f0cb61764612844d180a167c01382e905be201476f8c2317fa08d41078af88cb7196c60f465f89e20e242cf880514a5196e2cf838909e213a427b8c090b1e197c613865b0bca17142448c17096230ac3e9c4750d9a12645e0465b984e30242cf86f10dde13a437584f702e2196c61585c50b06122460b8c5308ea262a32dcc271812009c31f8bf30d8e309c0f0847b0f9220d4629865a8cbf30242cf80270dde1bac5f98ba7182e19f436386dd1856126474645d98de21bac30d441d8e121bac37686f517cd040627d84e9184a1f4c20e4027804e0e7c08084b91b310b8e27d84e9082e00b420a410182020e7c2f5802705c6318c6cc42e389d213dc17141018202009c60d8d5907623672080c02702020ecc6d041019b5a3032013c101004d16e674981710b563384238ccf70356346209ec4fb09d200ac413841a820304047498da51a760e7c25c8ccf18c60a2c6cd84f70c9e1e3a080cda5073e0f141e385d90cbe06bc69b835f07121bc427d82eb09e213a40b8803f0b7216ac6318d8b199e12e40e48ce119ba09cc2e683e908e236c46838cff02020dac68188250c7e04f232fcd370d9e13c41af817109d21bc427d82eb0b5633746c745db8d8e1b2c36d8d46804f3a4c60d85d91d26306c6fc80270ac63694604839f097211c463182731d26306c74d8825106a176c32f828b184d009e0b88da5181216ac6708bfd02d6362c2e68c2309e20d7c27486f109f60bac66e8c2b0b5a0e7c01f8e931836379460880271d36307c41185f10ffe18fc0808c269d37362c2e68c23199e0fa42dc81c9004e0dac60f4e9797fa3a560d68c049b4b36941dd83bf182d36967498da518353a4e0b8859f1939394e017903099c31bc4377835f19c137ee36c8c168db71bbc37586da9bf330446f2c3c1182d373e6b186cb1ac91b6e14586da993b1bc4377835f1939373601d81ed01d303a48304db787f240da6d8ccef19ce33ac0138cfa984b1bc43758c249b2b17346c58d949b5b0ebc60b4c2583de30926d4c425184536961de8d809b430f1c6aa4d9d9b020ecc60b4d999b32305c6aa83a71a6d36666cc8c09076234b26ccc3a3077a30326cac4251a61364656f8b1b04862e1a6c5c6f10dde05c41ae85ab0b051f8e3f1877b079d361e2ca842121e904fe18d82f104ca0d0c09f87ba9b071b842f54d7b8616146c8854d7586621c4263cc3e118f10db6017858f06d931761458c5c904f07b42dc44d5893613523e9c1ed0fa517062e0904a82370fe40198827023535c6126834298c3318459c4cb5996a0d0a6b6c4f509ce12226b3cad10c0a2ea26afc53b1f3d356e27685569a9b35345028443141935362248447171d35262ca86ab0925351607b80f1083135063f985509a7b0c1437f4d2f8a3a04e2693c5171f6110be1f0854b024a1bac4fd80a706ee184c3068633085d32a64fb83770c1a32a2691c33b0e1d347e31985470869346e2a6900299eb0bec097443999ea10e25f8c31117e12a662898a988ec31c843b04abd85ea2af20c2c30f03091e561908794985f0b9c003860105aa080a166c31f0599088e61782228ac30be42b045f98d9a17e227ec2ff09f9345e5fa8b19076f388c1db8e409a2b0bfc0984abd85fe2af2688c17f0081343670881a71e2d3426278843691db02bc4764d0594ca033c06580d31b81340627884fb087533f62a084b299f3036c06c8db6887f13b421f4ce18baa160a4f3c9e719c2376406a8e5899eb1cc41ce476988261da2678c1b5034e3c8a4f1c9e319e2036c6ec41f18d3642440f84cf193c63aba5fdcbf51c462fec7204ced8ace0e72670c0cb019e370a66ac01d001e0282669c1a50362381262fc17118bd33162948704850b2b3c1428d19180a06bc6714ca789e213ec21a4abd86022af264cc46704d1) (ReplayFast.packedGroup 6 0xb8c1b6411b9086089c68041019a0613a437584f709120404679410982120d7c01386f10dde05c460d8c23181217342c185a9184e37ec08d9095103a3f341f9411b983616d42d88bfd0f8a30aa084c04f004e17c460d8c090b0e16bc1f88109180a046c5f5884d0f861f1c7e688230fd2207430390950d922fbc0c58bfd044e08420c5cc0906aa05ac397865101d2309a08dc04f0c4e11041718dcd1a0104260278c0907e2306c2c3862706be1104171802705d20b7c17284f7047e07c408d8b0317d600ec07f8222820311d437a8bac809f011c080804f18363a4c606404f8202013c0c58047004e1bc437784e90dd613dc0b881091a5a35641aa858f0b3e03a464584911ac6078423d87c3026a0fd42c141358b5a170c2e285c91ac2359467585f10c7e05ac3974109809e062c74981010212365c2f88d3b0b1e03a46cd8d810bd211d43e387c9104620d437a86d70c0e18242ad83f9039209cc3438c54821310940274101808e04040848d2d1b2a350a084c101009e04246d48047181904262eb804f0316011c013810901d2358c27486eb09ee35541eb84890c890426080804f01d210946d7813519fe16d4084413589260a8c6d985b1021304246c44101809e04042d7818b0be2009c104881d10363f3441480e9026a0da46048c2707e707845f94135826a08421b4c0e91f9a009c0d78ce71a06078464142098316161c01385dd0d8e1b6c10486d5184e36d40d785c11a05082636386db0bae0da2080c5af0316161c02380271a5a30340808fcd103a06bc2ee8ceb0d8e170436d8dce8203009c0808c4918ba358c0f08c8a83e30824107821117f9062e023818b1aba30340f88d59184a0c4e0db8d0e83e3309468785a50bb230340d58ceb089a3b7a0c5c1711d26062c6c985a5184a338468c8cf70356306a0c5c4250316309469f8da30b5e309460f802f004e1bc43778171035e33ec2ea849306260a3c1518cbb1b4e01846c2849d0bf1062e17482df031607c467181af083907c60d6865a83173fac108404f808e353c7498d6f01d235e40278d310b12009c0c58cef09260a3c1518caf1afa18fc2d885dd1036431c34b849d1ad5062e0238d4f01d235e46988e931ade16d40278589004e16fc64640e98dde1bac0f8404f8db235aa023c04705c60fcc0c58d6f009e31342ed838909f613c4074404f808e0b8c02783f3031635bc1c485ef0cbe182c6b985b306ae009c2c481011f9a20747fc83f91af213a437584f7191a124423d8ac312be2eb430185650ca2177232fc6230bb5182e0e4804f008e0fcc0c58d6f0b12009c6b9865f1aee17c43458c4d07f2182c080468b87e6011c0c58d6f03da176e2ed8d128cbf0fcc023818b1ade0e2427d84f10cbd17be2c4802709f613c42d485db1a26188c3a48d73189a0fe408087c7104617bc0e4836b1aee197e2c68cef035e30422edc1b71821062e0238389194e167c37886ef02e2062a1fac6f513150fce37886ef02e2176c1f9859f0317170c2c1801303160ae481c43f38bb6013c32f83f107e6011c171838909f613c41b68d9318b203a41fa465f808e0b8c1c4802707a22e3a1fac047071213ec278843710560fd4671865b836e2ff21fac1af1d2903a601d81ed01d210da027c04705c61bc4375804f1a76167c32d83f50bb70e240238ca687eb176c0278d3b0b3e011c69882e30de21bbc0b885c30b06197c62283f512d5197e0278d3b0b3e20ac67387491a1606ac60445db808e0e2427d8d08809f011c17180270b66197c634804f0fae207c3458d0b0c4634fc84a86c70bb6352c2e08c090d9f06bc67346c987ea033422546238de21bac2d281ef0c451a2e0db8c088cbf011c1c48c09035e339c4158ca6809f013c668465b8c3634fa2c6c82b086d13562e18ca686db1bc43758cca845341246534101806636da023c6ef0dd607c41148047020234ec60d836d004e366c23a85e90f923fc426a8cb68453011c080836d004e1b1c1148d9b0d9a16346cf410186da0e2437784f10dda13dc08086c70db21b4c1148c271b6a06bc40c8d02845316a43ff41018b660db40138101181206bc0db8ce71a1608a46128d431a7e1a6c40d9035102a32aa080c6ef0dd604040f8c5a905162e9c342410186da16cc2c48027020230940f88c270b7e2fca0f8c1b702123492080c36d09ee13a4244804707120f5c013810103e2309c0db8d2483e3196c60f81b71a3904061b685b30202369c4128c1e82030db427b84e90912011c1c483d703e2197c0808c268cbf009c32dc6eb0c8b11d437a8b9683e30db427b84e90912011c1c483d7004e1bac11481f1184e11d46298b9683e316cc013864503e236ba322c5b3021118ae7e385508b831bbc37685d305461af22c6cd3b192a07843e190350b1a174c77e8cf68b1b1bbc37686bb0d7a125415185c119ed0db61b68047004e360469b8d8f0b6616346c6862b19220e2437784f70dda13c440c8cf30ec60782315c58d1b1a34dc6c08589004e1b1c64885bf9f7a07822c6c6df0db50db60238d8106da362436785bd004e10ac31587d7103e16342ee85870b7d18ae0138cd1009e31b22dfcc751a7e013c2c490928b1b009c37886eb0dda00b42d2861b1fde11345d18ba10e322e72114c6f10dda08a455f441d983e3094602436d8712011c01386ed0e120f5c5d143698d9e)) (q (ReplayFast.packedGroup 6 0xfbe09283ee87eb0cf411d43f38efa15421f7c6ed16950db66328fc309010dae3de83cc86d3151c03a43618d3231921a9c33104750c4e29480f305d70c4409c42bf8a4a2b1a15bc7e107fd0506132868f053104b67788ee5035637fa03ac6eb024614a44384037806e253c0a888d7025a01ec03a854712b235d449d89950d12214a096c6f30546042203ac03700a7253c15b892480370d7c00d8361004211042a38fdf207900de151857b0aea15b42bf87271079002629485210a4a253c28082a306be004c1ae8021013e01d44be88770102154473c8e7d1012202c7d68773025a05e401b82bf05f6216c1a98151119a05040a1805301fa02ac0044075802614940108529013e0d7403a82eb1cf211cc730407580ea0bae040888480eb14a415182eb00ea21fa175c5010aa20d740098525004214a404f8e7918a2047c280880910161ed43b983ef1d0e1be4744847b02590b96744847b15310b8e28d87ca85470b8c29e835f00360d84010828508a610dc1518fdf02a60312151c28508a614f42ab851b054626da171c0e906be0d7422b83d312b90b7e28d8fa8854726f438d8163129d0a2e07b80f300090a16074895c8453235c0578912836706cc0d28f24808f011c7a241d59e923ba40ea8e6e844f0cb481f42238a76155a074c39f0aea15b41af835d01d2179c0f84209929e1c844de41f197ea0ec41e383bd1ebd06de2a184fe83170e8c1d78e24827b19bc0f840e9873e15d42b6835f06ba03a40db41098af615d42b6857f107a26f438c89b681d304241af813d07460eec718856d0aea0e7c2f186dd01d2062c10484c3132908262bd85750ada15fc41e41f186ba0d8c41f41b79886179c720410982120d741af8c431c820e7c2b685750bcd04262b6835f027a0e8c71a857b06ba0d8c0db81090912148430d8e330dea26da0dbc13d08ea260a0c5c35f06c6107a09ec39f0ada15d41ae8e2306be387c1d785e71c4901ee2a3807a81d30d741af8d99031603a40db83a30762301c09e41e1877638c20dbc18b01d20d741af8d99036e302c09e41b7831603a41ae835f1b322ac409e418b86ba0d7c6cc818b036e04f61b08363027906de1af835d036e388c71783a11c7106de1af835d036e0eb41dc8f5c836f0d7c1ae8f67074e3de20c5c35f06ba2ac4609413d8aaa154c27f40e981d20d7c1ae81351c3e0ea47104135876a0e8c71640e9877a03a203dc35f06c601ea080c4550201046e0408f768213147c32e410186be0d842a480b9086d03a61af835d07860ec47ad40479eaa128c765402d8ace15c430f402b8a36328a013c047005600b46b5802718c613a427b828b1af2123464684790dd61bb45e482b7009f2f345e5871b16e5011e015802d1ad6009c6c58c63051635e436c86cd1afa17146b7402d804e318c145802c805f1aa4258402d804e16ac27484f7091a00fc7fe402b805e009c01680e9008e013c74985b90056364a027c0271b1635746ac802b0b92343c0d58cea808f03a4013802d005e011c6ae802b0625011e2208027009e05c401385ab19c2175c02380e9804e00b401785ab02e2307c606802b1d2604d2016c10107121104378802706ba1bbc2d58229005e009c6c58109023603a468e8d19005a170c620863d1a4103a60138d8b0212046c09e85c301d104f601781ab19f633fc016863d1871046e1c4844109aa306a023c04718c504262eb802718c6011c74b402f8882009c6c585ab09f613c40b8802f0202042460d8c05026a10d42e7811a826b301460d8ce1023706b45fe4109804e11046c58e9309a90346510805b888e2eda017c6010882009c6c580d1020216e401783d900b504060138441009f04f4027829e805f170c01740d18c0211040138d8b0bae016c1ca83d880b7009c27d84e909ee333c25c841b18ba1e3a027c0270b5600fc27484f711e9011e17482eb05be06dc142402f8882329a013c04f0882011c068821100b6046c0b8804701a233842c281351d2604240278027020234ec68c802f07e240dc06d9010820305c402380d119c216a42c28493026a042402780270202394c7e6881d036e34941518d290b621b2c2ee4101821206dc68540d18212011c74980d108e206bc0db8ce281d306ac67b40d1826a011c7498109009e009c0748d3b005e163c1f890370f8e1fa422580471d260424027844105c6034406b8c711b9a3152074c1090d9e013c09a810908820b8c1f881af01d2040209ac0471d26013c22083db008e3a4c084804f08820b8c27d81350c46364c0d78cfb0422175402d8843044e10e209ac135008e3a4c08481711a3234740d785a519c2338a09ac0471d260424027844105c606dc1b68d92808f0424027844105c6011c09a8d590316357431183128317011c69681351ab21624027844102120f541aa82e3004e13ec27886eb07e2394c5c889550f863f340d7881d19d603a42c68d631ac217c42d78be90d3504d608480471a5a00bc027844105c6009c0b8859f031635742c783f1206e1f1c411813503920dac0f08d60826b011c696804f031635741f88109005e009c2c790370f86167c1aa86f10dde05c478990f70026160c09a828b1ac50426027844105c6011c0b881090b3e3a4c696818b1aba0fc465381e18de21bbc2e1896b0b0504260238c0d009e1104171810906da307a0c5c04f0882) (ReplayFast.packedGroup 6 0x148438e892b0cae2632364c64f123e195c652897a834b058c15d81a50dda1b2c36489a70e2e26aa365c1a50576058c37586ed138a26fc38e89a88d931c8c38c89c2869b23c44d9860512cd06961a681a48d7705cc0b88e6b1b76069c73241a582ea05dc176815f0d7504b609681a51e3a069c70d41ad9dc206b478446c182be219a35dc0110032007c091809d0009195649089ad0caa26ca359c619061e317a0d2c1b1034a382a343c687136516e612888f08b1714ec28b84631f621b7c25a413f82c6162c4d9892102c2054c469894b0d0e1b9c2c18fdf110216e4488815b04ca04fc4588cbf022625fc32d899085331a4414c46a7862e0c64480469b84ca32fa09fc24b027d1a5e21284b68d0f1c6c4dc458b82b6162a332c89501062282303c4590aad162e49085770ade054c0b181610cc2199444988c710c20bec15988c504a60c5c1a187bd0ee631944cf88cb1192205c4fb86070b161a1a332c66512411986008801f013a32e4330468b8afa15bc40b89f7061e187a332c65f0636058428d82b3033a16bc34588b10aee15bc2f382b3126e058433290ef0c9e19bc674897e8ccb2e94332468b90ba21a4439868b16de43bc431468b8c9e19bc67488748d0f179c332c17302e2094c567465f82c6252a32ec66f1f61196e2a18cc88ca3048c37583111f71191635985be8c7b29946828cf91bae035472b46358106020451d4437824e04a40128021228108e611c84370465188e24980e8826b07c468b81350c17062c70f4015802a002c04f40518a820e4c028460989822d1a303c51706e23f6c27a848a8c071b9c28687b28bf32d0c393872516ae2d742dcc091148a2d0c2ec8b55151605844f985f911d216e22fcc77f0ee6267c0ce8b4c8bb31a942ec85be826f11443b54091812204dc5af85ef8a520baa09bc1591686056c3938b568123056c5ab815916860244049c72716bd02460ad8b5700f217e45458159168602444f985330e422d840498ab51fbe2bb42f788ec812705645a1815b16ae1ca45ae872116c204dc49b81b90b0902460ac8b4302b62d5c04880930e4e2d7c07380f30e42165c8868b610b4210ec30f45f982b62d5c0ac8b43126e1c843938b6117e22d7a2f7c1591686056c5ab877f0f323c3c3008727221a2d7a2eec35d0e21176e35986ad05d1176629e84b7096a109427285568bab14cc47641dd80fe077489d45c1872633f2104c6a50cc607e42df4053837e014c12b82331f6e08240fe45bf8a861c322dccfdf15d916d6294910d0b2e16143e645b18a3616be22987ca8b5b19bc69345ab86161c022c7c53f0a361c441ae8fec86db143c083836c83f318cc31682e883cf079c0fc82ec84371e8c10d458d80ce21ea2c5c1f3060a098a2c4c84720f1161e03e86e10f1516161878789030a3f3c30782e886bb172c7e785f506b9160e35384068aff06fc42882cf03fd15ee2fa85cd05d1037606e875d026115d629d8206851314cc14485508877151c1f2862d087515b63608aa90d75159601e8769070e169c3824009801232a2217c009085d156e00488328a4f002429345538012272227dc00913f513c6004866489b7002440044d580123072248c0090c6912060048c6a88f7002455541898012062205ec009017911ce0048aae88e300243ed444b80121d520b6c00902d910de004858a8853002489f43ef8012441a1e8c00920b10da6004905086c70024813435f8012136a1aec009202d0ba60048582804b002401242a38a861a94386428580960ec48434229804e06bc0da8cc2844f336c3de420f804e338c66381a71809076e07980a2811f05ec0ed408b8012022c0474209801216942c54035801200d4002403788aa0f6a00dc7eb0fbd002601b800900360822029c1bf04ae08e200dc0090036014a084c53f0e19040619b8fec81d30cb412a885080f73e8c798820f1eb1002615189a5057601ec004911680f726c438e89bc80270ba400940758002334c686403785462692010c0eb01ce0012009c02703fd002615189a50012004c010801b137900861ae828506be0f442ba856d0bc9004e15189a500ea006c0298159116a00dc0638285089a0084009809f00ea0a8c4d2801b12d610ac31c85470dda02044d880e902a201ea074c2a3134a3964616810110e101d64de8009806e031c15189a501d20d7c1b187070a621c74390810912ba253c4d886eb060a205c4c18593044e1104214844d00ea21c44b588b5001212f42598994844f03a44ae835f06ba0f4a01bc2a3134a03a42bd857506be089c383871d0e4218ec084895d110a253c4d880bb060a115401b882d1041089e142822708aa2212113c2a3134a15d42b6835f06ba0f444de801b0bc904f612a822682031c8c26589830a4226da03dc28508aa08a44424053929e1ca44d8403786be0d741eb401b81d201ec01b8369132a257445a89b70a5e142409e8983097a006c4a782f500a60fbc292896b02021544405877302f2053c442410192d6111c080888480a701ec4ca8037136e04f44c184bd06d222d4284852f01d225741af835d11ae014c2a8844107a5014e03d899510123eb43a382b31275006e03d8995006e26dc09e8983097a0da445a85090a5e0d040a8805318ca057c3b9801b214d10d66a08c6486d300dc1b489b6883b044c5a0441b8fc220321fcc30f1f9d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ba398c311198909be2cd85990df9065e09383ef185d014e19981bf0466065c375830f00a60fbc0938c8480a70c3c3758333037e30bc13780528e5f02a448547058a86330237dc6ab18e5085e18f821683cf009c0f3432b86420caa0c5c3b1031505f6187817c8447145c11146f38a2e16ba32ec5210cb90b5e28b8f9481230244522401385ae004a0d0c61103411b6e0138bf88db3009c66b46d385fe2682367c6eb0eb5085e12382168d97166451746c9860231ba360c30f15a911ce19b84728d770f8422887308d0f150c2ed87108ccb150c32fc305066217762ee90248cab091405f460982ea05dc376833105d916e63758ccc8b271a1c4a5442d98ca0ae4490420586361db43a3417d82ea05c432a4147861e081200fc5b9018e1bac00f830f028e3ee42c9817c834b020405f4147818e051c1a486c102b219820a3c665003e0c3c2dc80c7034a32e40a3833106761634304842d00f2252c46989110ca3092c05f442d803e0c3c063814706620cec0ba817105d709840fe4147803e0c3c0d285b9018e1bac3288fb90b26059a04ec42d0961007e0638011003e051c04e865105d60d2403d42eb828e0bac2dc8067018e004400f86c901390bae32f8147018e004400f809d0b2e15dc2b7817302e234ac5674147818e15dc2b7817302e20bac29286bb0d96197c1f08147082e1134061825f0db1051e17585250d96152406385b90d7605f437583e109fe15bc00881470812325c7fe414785d6149406385b90d7605f4365876b028e1c0416785490dd60f8427f865f0aee15bc0b98019004616040b886cf135a1b4c237902b073a1a047348c8f0db3179c56746d387c215f42bb856f002208ec08180c3070a18ec52141478a4a152437583e109fe15bc0088175004616040bb86fb090e0bb42378385028e0142367c5b900ce1ca435d894a8d9716e406386bb0bde059a364c65104be0cec13b46bb8dd60c1436083490b263ee2175c6eb0afa15bc17586bb060a0d247dc84eb0c3e448a332c66504ef09dc4a546bb85d6031c13146658b72031c2c640e18a6603822acc2fb02f10bae03d865f05d614a42ac42eb80f6197c17585598ab21aea32fc253049e23922c4c3930b1116e60ad85b90cbd15662ac86648b7304fc3468fdf018e19843648341027e15dc2b7817302e216e465c825f0bca2b3a2dcc0c70b7222c417a86610d9227f44b346b393da267a052c011003e08fc36480a50d66027a09fcd7b027d1b260ba8171047e1b04052830f03f91b060ba8171060a07f403d468d93721c7c4d646558c320812304c44712cd02fe2ea80af017d156603f808111cd09062ac82408b730c6c18c81531181156615c813e839b11841b64003823e1eec3de80030ee6073468a433983522ff2197c2430685069609281a48657044c3044327848613f2184c31909f909de39089b8848326cc39289ac83970c2469741a58dda0cf47dc41338e5226b2052c94b0b72220203dc2b5034a0cac49b81330de602940d2832d06560cc42be85770ade160431d81cb0d7a19fc4dc891102e601ec34689ac839704cc0d28331137204fc2be85770ade160438c883c826706941978133065a230445f88c30656072c4624133834a0cb41958331026624ac47e89451236072e0b98171048206440bd8edc826706941968019003e0cbc0af80c502420cac18a81cb04ee058c0ac855902660ce419388870e3a21ea19cc2650dd21dfc66d86c884ef04840af81cb034a0cb400c801f065e0314195801102b202742ac827711c621a419c889c8ab3004400f809d11c2219c44d8339848a02bc5ad427782be1ba409081a5062a099413b877f064e222c4318add0d9e21d213bc1a506560c5413b8cdb15ba1b2a0e5c1a5065a007c374832b062a00440b888df122e23fc480886505f209942ac8add02b2242444b809d067201fc08381ca8ab30cb448a871d02c6243a13bc94111f60a744944133927a1c7449a40a5834a0cb41958331065e0c54052813311f6271449488db1282245c0dd86e905f2048413287350efe0c9c0af888a826704cc0d2832d06560cc418a86e704ee04842ac892b11fa251448d82fd0376099439a877f0baa057c44745598e3204ca13bc133034a0cc4197871911b904ce0528655027e0694196832b06620cbc18a88ef1356234449a890f123e26a40dd826505fa048437480030ee204cc0ac88ac82671cf40af887a814b195409f864f034a0cb41958331065e0c541678add0e02165c29280a511de26ac49a890f123e22b4420897b12ca1ba413281bb05f21dbc09940a58c9e19542cb8011003e069416787010a4a029456e832d06560cc419783150d9609dc495894511ba246c4b888bb131a0be41328121037604cc04281070ee230c400142778a6209dc46188ff123a038436042778dd20be413b88c9119623144608893026609940dd8bb484ef0be4374812104ee2294484893112c206ec2ac427782420be437481710da62404497889d037604cc04281070ee209dc72e46d382420be4374817104ca1b3c44b890518ca041c04281cb8ee239740e58e5e8d9f099409082f90dd206ec66d80030efe1dc41938c6502be2172365c1a5065a0cc419788fd11c222fc46f88eb112a31943b88fad064e057c43146c991ee1c7447746558caa06944d6864f00560cc416786c90e02) (ReplayFast.packedGroup 6 0x1ecc3b8877f09f6220c54388ed033a3f7c48344fb90be23b444c8639225d13c628085150a22155c22c88a289b7035c270821702b60584278871b0dce04841ad8359112222f428a87b50ee22a1c0ce8972842f14b429c8537042e26741c985af09ca12ca10bc5370a720584278839f0a9a158c2af84fb0d8e135c3fb90c70d26160c36386f30b5e06747ef84db09ca149c43c893312c6243454380af042e1dc2293c6a520f113ee39289ae89e3058c4a644eb8a32181a270c16102b6058c44688b912a20bd427089c70a7a16bc0ce8fdf09ca25bc48c81790ee23eb44748af713311386090835b06b21ba429c84eb09c21dec4cf819d12dd13a635b84b689b7136c18d853d08a6056c45b88a7115613a427d8539117a1a943cd855681af035c27844fb82420d6c1ac86030efe1cbc0a144f188a614f42ab899309ca2bda274c3931155035e2748537024205840ad816309e21dcc06b850109f6145428884db1146116438d8fa9117913ee280888d117225444cf850f12de262422c875b0aad035e3b9835506b60d5c1ac87b30dce0b146a98d35111a22e409883c91ad2035c60a44f182c6058429b835b06ae1dfc3f88747094a1a24159894310d624b4476890300c61c6c4a344eb8a0216ba274c53702420d6c1ac84e913821b9c275893f09e213843bd816102b6222445b8a8703d625b403c82ab08b231dc4938c65130913c64e0851502b622da275c537094f0d6c1ab8113094e1fd43c3874689d30d6c274868f0642044c1c844e989d2250c0b18725125913a627487170e3e13c2274c53702420d6c1ab835909d213ac37387b30fe2129434481630e4a101c4a944eb89d2271c29b835b06ae05840ad8163111a22e44a884eb094a1a2420344eb863604841aa83570fe21fd43b984910f0e321c6a98d350286033406483c91c7113a627484eb138d13c60b1895089d714fc280815b1172144c303896e89d3145439284db82b6058c44f44d5866e0d3a0fdc5451f3d06ce185867103f506b60d981ac89230d641ad87b28913147c3378d6d09122efc232860d0045016602c88308903146c23d8fcf0dfa0b3c18585a70d86394223dc409157110be19883050a4a10ba239c1bf0479112e29e844f107510de2fa8c5a80a716842fb80228023004402941978022065a217c0110bb910b6008865e8853004433243ef80221a1a1e8c0110af507e600881f8870b00442ed435d80220d721b1c0110b090d7e00885b484130044104434f8022163a045c011011500260088008869b0044217434980223272174c0110a4d0a9e008855284ef004427d4241802213c2102c01109b506c600884d483130044248417d802212020bbc01108f505d60088188817b004405e4173802211ca0b8c011089505b600886ce82cb00440b6413f802210a2099c01107dd03de00883d0814b0044401407b80220d8a012c01106bd008e00882e8803f00440124019854e1c02008c01105720292008c0a502ca0acc1a080110ade15dc09985e700f6007c440814f01ee01f4350401182ca04fc03d801f004600440ba801902ee09341238911110223c419d84370b7104ce03d8165027e008c0b9817502ee05c4567824d048e453c48888f1067616e2052c165068201ec01185770ade05cc0b885e5026605840ad80a5159d059603d894b02ca05640af866080f701ec12040b1816206ac0d88e9080f7008c03d830318be1804003860902c61a9a0b2c02302ea05c43c6807a828f3b8c0a38f2b034e39220a3c1b50352382209fc3410d1a051c09f859281ef252c4c88921126e234c078c2f10409008e2c6857d0ade03c4011861b0c3a09640ce842c80471634375802301ee05940b0814682cb0d241a78fb8828f15f42bb856f0b0209da07bcbd901e1008e0be80f1028e103c2c680eb0dd615bc00880230b02151c07b838500a211bc0ce810f05ba0b5438887010dbe059207bc5470b1a03ac07b81470d021bac0be857700320dc41ce822302060b7411d816582be1f0a0a3c0f102fa16342be856f0022187c1c183870d16096437987c281e30d342c680f1028e04dc2758525085a1a9c1a78608828f0d340be856f00220e1c0a3852102c9051e1a6814702cb05942164147a246051a1a6c17d0b1a15bc008845720ba03c43b5877d070505f60be858d069a35140a38349069e13a489141478b1a03c40a3823f0f7e1f1a0a3c17502e2051a3e3d10d129615f42bb856f0b02259c3e38fdf04ef09dc41e47c792220c6447884fd11611f0e4a5813382661f323dfc1610b190d360be858d1a8a0594120c241085905962c6834f04b205941a686a700921822353c7bf0f9910b62be85770ade16043e1417d8b1a03dc2c681610b1a1f1c12c81f502fa07cc12b894b0ade15f430d858d047e1f343948277135a256434586a7126e25fc3e8852911620bd47fb842c8fa31c04563864f124233a40ab88b08f9b15bc2be85770b0220f20bec57d0aee15bc2c08fef02fa1f0e3e1883c8f8f1634078857d0ade1f1c30f47cb810a233c1e747c78afa15bc80985250c391df637983868b1b0d442c6877d048309044a5458d86a21df42c687c393661c9c4a547bf93661c644dc44e989d213ac7dc478f9f5a17523bec01f110100be1cc802e8a47148c0b347638b8641d23adc4ed18651d5642285568e93119463c473d8a42)) (q (ReplayFast.packedGroup 6 0x11c4837827119aa17ba102c3110b2e328410286630bb517760c283630f12176e0c486a31a4516e630a860f004516d65bd872117ad153e5888a6b175e069454e435b96f61ca45e9421b97aa0d6c0b1854f0435169e1298b7a8437285c2af821a8b1b2c441228ad286b72f3c2c682bb06b5164e1248b108b1b11f45e7455f9622092c5bd421b84362f521f7c2fb0261069622381a48437086c0b183ef0a9f3f7c2a743ef87de153e2af8b7a87df163410d8a1716f6153c535819d0b060fbc17b8baf1fee2a1a2c6c15b0437086c0338a16894f18fc2b743ef8632129a10dc727043502f624786ed0a9631e4233833d0179086e10d8a1700ce3f7c1f7421b942e163410d835b00cd086e5e7815104360fba2c7c6992275086e88b862712b2285c0338b1116aa2a740c880af043617522c6c47d16f116165b48a8681071614041808114651616562807f14b114b6040852c801300243964581801243522bec0090e7115de00487328adf002483b455f8e362f5a2a7c72517a5036606c8a268a8b143432c86f688b3146422c8fa88a5b283c0f5451190723b0c06f44a7862e2ba21e6c24b063206ec39b83cc88fb1c9c5bd442f84ca0a5a216c7b70ad90fee2238bae87df1c645eb435b8e462f4a1acc6010f95082e3bf87810e6a1eac1054357861e0d3a1aac18502eb151c388869d02e90c4e0dc8362859311a401142c58b3a07e20d9c5bf0c8a010a0c3c35d07a212c20aac543059e0b547f6914307dd046e2a184630a421bac37e8fcf0cee0b3c16a83ef0bf63fb2050c37f1572169c37f401b8b4e0dfa004c3550a5a0cc405083590b02006c00485450236236429981f90ae615e40d983ef130a15dc4cb8187094e328c49f817120e102861aa854506b2160400d852d0662028421783770d1218b41f7899312d20554441852f088e0c4a08dc1510a59028646a852d06620d6400d80a1019b18b41f740a1932614b419880a10d123bd2050c5450a661314253852d00360284284811f06b60d5c189811b14620b2416287f10fea1dcc3c38131028603340b9815f10d50c4e2a284c506250d66296911706ab26ec00485450e3a26ba00dc52d0ace15a400d858103670c14174401b8a8a006c0d984cb130106ce2a2801b0a9e15a42b3852d00120284284835506b2160418282e9130a061c69e86010c2a184c47c855f12d9061e05085450a12193c09f842d124d006e2b485670a5a00242c0830505d2061c4c2801b1a7a04fc2b78926803715a42c085670a5a0c141748009030e26140d980a10c2a184c47c896d010a006c08382b5124d061e2b485810ace14b418282e9036602842a2850906aa0d6c1ac871d137615f44c085851a7a18042cc85a307f614443ef87eb08fa1b540c38f688b0b15a42c085670a5a0c141748981027e15bc49145818a8a160439189b48b0300244d741b38a5a15140d9857d8a5a00242a289af12d21c8c4da83050a4a184c7e7452d801214b42a242178a4201ec37e4009857600220d9c44702be220a004c1b30012151410b89528413082451581f88abf1f8c1fd431381421514284835b06ae18ac51841b3836600244a683531326157c344831302a22352189c5450a5e0d6c1ab83128abf00243b3894c8367256449c40098a8a1c840048317063626ec49c89cd11a900262a287211376002415c8922801300242a287270e4215f42af823b1d7224e416780a10ade33a4264864f12b61c0427285268013151439389b50012151439080a106b60d5c4c98981137614bc25e856f12462b1c0fb81b30a4a24e44b484a711aa0ddc05386890bea28c40b287f1030a1dcc1e788f28adf15140508c65020e1dd43f5856e8013151439089bb0abe1c0c4c98923102e0c3c47980a1056624e45b7824d12d203c400488d48afb26ec11d82cf136a205c4c045658d521a7c011453980f2180409b44ab88a21572237c3e10e9910b621687ed0ef63192135c46904d5010e3768fed00860b3c0b684ff087317dc7e7421384ca084a1f2c3e50c1e203a05ec37b017910b6050835506b6041c24141298a3e04a206bc39307c2113451e40a181ae02842b288ae81430284459431382261d1c81084aa814302840ac82178e422532050c9bb0a7215f44da801d0a52151c216852c80a70e6c67e401d8a8e14a43758123054e165c88681b906c6085c331866d00a607e410484ff0e1a11bc36e801d001e005c2f780a10626039c01b84388afb14e42be9137136915f60ac852c8af7213c24145778aee265c26589768aef131425e89848adf0d541ad850308fd1596033815710f9158e29484908abf26d406b87271345154e19e87128a8b035c4d1453982b21c9c4a6452d929a1ca44d7450b8a4210b2217c54b085d12462a3842c842f0c4429485650bdd006e1aa835b06b2006a08dc35b06ae046a00dc50b07fa006c23f40d782c6035c4a6412987c243d42318129024e085c1cd8f9e842f007c1bd848a81af035c0ce89688237124440340d781ae256c0ad88b3042e111408d451186aa0d5c7b186d51ebd13ee1c0837f001633b2278c37f1572169c37e44e185ba0b541a744db86760d3a1b6c51b0aad095e32b836c81af035c0a988d482370d541ac899f0a26046a008c2570021035e2d880d6842f058444140d781ae13840b0815b042e136c29f86e702420d6c1ac84f10f6a) (ReplayFast.packedGroup 6 0x6962f286710e4629dc58e81a5177119c65db8b1b034a29d2333cbc90e462f2a02ac00700aa197e30089dc89d31bac29090f484230844274886c836f1bb40db43698a0a140c5d542e18b3231ea07fc2e101fe0da2329c5430f81192e1ec83d30b3a40e2322c3930a820f6426f871521490de614f83792112416a31dc4690d7918962a081288c4715043e086b70d2d176e1c9882c835b06b47768f1903523d4a298c69f0a61080e63f82028b4b2e8438c8ba28ae70aec01740138dde195c00945318d521b7c2dc86fe86f300f41bc841a8a47159c86744f78866188a21ac56b0ae6179a20dcf2f04010df629983f30ba90d7e37083d886bb450c31d4315840616940fe430d86a200ba17ec4f70c960bb20e1c4690c96070c01142eb888e2c0a16ec2fd05f6293a163c509099210d2158c3c7077638820d0c31b0496176a017c02f034208264fc81e38e5228820d0c02f013a27e43908a25030308ec16c82a30d4a082204ec9f90e4e288a017c02f197202740b7c1a102db1ca43938be28207194c390872717cd02760178cb9013a194c37683f5226608ec16e818101361a2c081850703c605ba04ec02f19721c843938be707ea44cc11d8aa5163a0b7418a824b0baa06047d68b3d0f760bc41a1402f805e118c04e816d00b606842a1830f0a42046c380860f0c2a19a403d81870c8905b604e802f08c615342ee86530a860fd489986a504760a8c25882d9059e0b6c16e85cd058e05b40118523228505b633986e50b32167c13081fe813b00bc39487210e4e02745f28be3061e148408d87010c1e01ec09cc6330c8902763938721005e17745f383f5013a0bac396409d87ea0d7c396402f805e19845f6809d0272016c0d08fdf0cf21bdc36a8a8f06fa1b7209cc2b9013b00bc09c805b1d72068404e8b27170e2dcc52582131685027634e86ed0a82048c18685290b2e13fc89e816d013a16fa0d0cb870e462e2209cc35d005e2fb4330813902de2a443298b2703422dca0b7c6a504760a8c16c8209054618b411d86a51fbe1504298816f072633942ef82b082730d740178661061a189454886530a524434300813900f2197c5b98b6d08362d9232fc65f0d41194e5c58719171118961ae802f17da19847ef823b0a621a2c0b7453196e62a3c36e84c906fb14cc1f9435d805e19841ae805b014e154c219837d0d3a33f21bec0a70aa610ac31286530d1a29cc7c7435d805e19840a58bed06ba1c642988b2716e62e240d0ca4b06fa1dcc4058551099218740d08b6486bb0fd45c5405b97161c745c3402f8e521c8439386fd0d9e0bac02d85410cce1cb401742eb8e4e1c8439482eb17c62f941ae8597221a1914307813e85d71c9c39087130cce0c1c3938fdf038e08ec1518b1d154a19c40fc865100f20baa367c6cf17c62f9433c86f68d9f150433383f5005f2f9c56386cf09ca00ba389c1c717cd1bf639387210e521bf4389872f00b72edc02d8aa314ea2f940408fdf0ca22c6a397ca570e5a2cfc5e68aa7177629e45f38c650a66111c3b9880b0aa2132430e81a117451cb67ef86a504760a8c16c872d0413061410483128e5b29dc58e8bb9154a092c0d247138dfa1c84394871316762a8c5f282f106363f7c33b85db16351c4e18686fd0e4e1c841af8bcd154e2eec5f38533088e14a432f910d0c0204e403c841b0d422e8a1afcfdf037208ec15183150c5a0d7c58e8b3d154a092c2ea82f10ed91bf639387210e52052c06186fd1d720fd437b8b5d17922cec5f18a750c2a33a41878cac8dfb2cfc5e68a79163e0bc4632824b06323fda37bc0a706ee1ab40fc46dd95e2175454746d5970e132c5b941e388922d920c0c5410cce1a942df871105b60b6418381b903f2195c0c082eb03c63eaa367c5b903ed1b0e2e885c507b101be1c9806e8d4f0e142df4439888e29720b6c43902d91a7618784e508d21c043018fce86fb156467a810716d506862e084e506c5026632b8099084e10cc20c81a106fa008a349c12717c11a362e0846909ea029c19e8cb105890ac637282b107ad0e1e1ec83d30b3a0e1a162c3931486137c16283d88d171a9435041e38dda078c19d826086bb14a418681770c661cc42dc835d04d51a1e2658b088d07092c540467784962c6a338c4470ccb1c9c5dc46538ca62ca45c6865916e9194e5bb8b2b0ca62c8a330c44716d9197e29486a906c517fe27290f8855317fc011426784ce0aa232bc6170c22008a315c4691f750bae16d818105d5177e2ef85e1004518761cc86a9096d182623484b48c0f10fc67e46038c2a1a0a2fdcbcd09922e8a2faca230e4628822f2caa50e462a8a2c9ca250e32288a2a7c24903490b0e2c982c31fbe153a2c9c2bb0409153e50b85a7043632e42f285930a9d17960a882048b4f056410242c397a61c745eb42058586067410242c396f6081410d8a17175e146c2d78b99088a056c5358081133e1ddc3af85a7058517761878816803b0c4440b801c8abf06140b2441b8a0a13241b3855108360ffa102ca1700ce16d410d8a17040a3f7c2af8b7b0e5229ac5e985dd15a644ec3b989590f7a08bc5aa45dd997206142a7833d02e9081610d8529142e2dec3948bd30bca177410245e58b2e19c459b82f102962a7418d855f1622176e3b685d4840b0cec18881230dd6071c1028597221a198c336802d0312))) (q (q (ReplayFast.packedGroup 6 0x1c1e3808fcf0b4205ca255c639095518ee1a083e9030104a61888529221e04a21b0c24315ad0d461ac81f6830306045d942ad816a007a0c0c1810e0e0ab417f422796262b5c59c822716ad0ab65c08157029e0604383831d0c762a7c5378bc70e6617745e182ad16ae1cd42ee8bc3061e33a414c864f179e0d442ff8700855b004415680a916720d8441c473396de2b5a31dc31d02ae18ec5378b13048e1c7c5ed85dd17861cd437cc2f5196918ee18e8ad70e6629ba1e8c4b70bfe0f447e7406f88aa01ba148cfad05210d56231863a830306045c0420d92b20c320c0c1570302083453782ff029e442454f8b1317ba0d545ab86f9179e0c3432d8bc30d361cd615c8b388df30bd41aec7471f5a1eec396431385ea0d0c3de877306250d564ac87568627319432d8bc4841b2e046258a6f041a2b5c3e58b1283032e0418983550e620d745ef8541030204e40e08bc317b62d5c1098b390cf2157c38686ad8d5a0e142dc90188abf18b40bb81f904d70e1413541c1861e046c30782e880ef070403b435d8e620c4c1aa8bdf029e1f647ef873686ab3ae45ef43138e6a055c0a78a6f0e721d245ef81b9830a0c3c0dc835506260b642af901906ba1bfa2afc4e50c1e16e437c855f0c991d265e7814f17b62a7c5ab832b02822f0c3818b388e732f3c56b8a9f09822d5a39bc73315ad1cd639a895917bd1cd65c08731179e053c39a830f17b62f7c0b985670ad219e41748b3904ae2f0a39acbc71fbe2b5c12a8733864e2c4a398c15714dd130650c83ce84af11842608256869f0c2c1a7408f849e22a4047472f84a60d0a191c3230e8d1cb618c824706850a661328298844f0c641328227065d1c6612180f08e2b108425647139ed23e2c1de8e3a8dfb3b1c24e8f408def109c11b460b97f607c430546658cca2db210cc7ad04311b5617589e4865f0bcc18c832e8d9f2cec38e8b3e8a0f141c53c46bd9fbe2b9a23ec47d16fd1aa653a872314ed1a767ef80c886471e1442b83228d2f359c5e5468d81d60462345cb3515ba2cea140c28116d919d638e8bb68ce3172c4fc465f9fbe14c2325c2ff07ea0c32324ca4b0e5229d2322cabb0e522b7a31dc521228a046a31ac469141518ae127808e8a17142c55345ed95c61c8455d45db95c61c7456f45cb8e4228922d2ca7d0c0a2a922c9c529221a00b41084589951e1c84553457d95461ca4547457396861ca45ae45318a9a016c3b0872917c9142e38e8aa284330c7c0c882188a0f1c7453a44f7888e27a2279c7f305f911361e784431a8110c65688213156910563918bb6881b2b843918ade8807110c16343f38a5210a21bcc455186d0d76331802286a7110c5d140858c6a273c04289de86a30c3c298434d88c61a72058c12719bd0176058805c831b063409ec0c7027900be84b802e868f16642f6432d8dde1d22186c16f14b50bfe081901c85bb0bc416e42c380260b0a02ac0c700a9000e17f8002860715044ea41dd85fe077217ec5090aa10bb6290834c85031ca45db40d792f2035c2e5858884ab0c6418d8a8084230c2c09f8700841f14142818ba883871ca458d41ad8e062c9a0d2c13f0dfd06365788245157504f633a8251155904a60c6803b0bdd01d62a084e91f3500be83383d0802f2af40984013805e01d415a82af057604a400b801282530cb412a81bf0606033417e832d04aa06fc0298cfd09ee2fda066c0070cbe30ba03ac13d00ea066c03a802f027a04a4066413d805e0d4c03a80cd0a8604f2066c075019a08440d2819a819b033403a85730335033601783310a863fb406687110d5a172c1a98075060617d42dc86790d3a1bfc2d490b10b8228041a881ac834b0acc436419b944a1c74510413d8a1617d2094cadd0b25035e1c990d301ad03a6667840d03fd035e1c9854112f2176c423835c80eb00bc03a857301ae004c157801789ee0abc25b87cf01d23f7c0e14013865a09540df8303080604f42e78013056a0abc5fb8493096e005c32484f305d9035e017807504aa015419681bf0606035c15a82af05fa13dc67e40d780ea3f7c0178573080604f41578493038501d62b9807501ae01d41f08541005e0a04054830d197215cc18185eb019209240a882af02b21794534819b064a083c5678129068e0ad463185071f4206945288fed00a610ac2728414850301d4028830d00ea32e42b9802f019217ac0a882af0bca21b405780ee81af035c22681e58726192a09ac1350e3a1c8c5f341a58b4a179433384490a66050c26483f280eb00bc0ac815100ea44742b981a50e3a29e45538bbb0a9e2c7a0d2caa31636092433840c981922c6a09acbe30e322f92096c63b096d01d6017857300ea05445348433085615040ac864b056a33f47cf85eb1a9a1a741c08a57026a2e7c33385e503ca032203ac075005e0c342b990c505020c0c157886d0a820544198871102b210c485886ff025a06945b182490dae2c6a03ac02f055e01d20f2c4cb06f9070e25b862b19f901d62b98075212e3eec833830d00aa00bc2a08303056a0d1c25b84b50732070a03ac541005e0c342b983030a9a056415a821100ea109422e8cfd1f3e0f5c34e837880eb150401783310e221ab437680550ae60c0c322863d1a9a308413882ed03ca01d2066c331019903263918b1c815b3a8470a80c91ce902ae05680ab0af9) (ReplayFast.packedGroup 6 0x2eda156c0770559140e23585c089930c3c290870684fb0bec13e44718a2e1d52232c531178d049e28f8126885b0c6c2644289816a0a2209fc69f0c690226139813e80ef022403b4187830e3f3a105c31f0415010e021870c80331bbc00c437186e20fbc03c84650eb2168421644658eb230cc232867e84e309c4238405780ae0eda27bc17b049e098c77644f582f6093c2b041a58a860e4c67281a489db124c56744cf897a13145e4407587c201d2265c3cf1575076622881d889930ca41928af488cf11440ec837108ce3f82244c3e10d26014221dc817059e10ea22dcb6f177510f62848505145107ee0fd8a80887719bc13b8175031f168c24741259472063a05ec33d017a19cc0ba40bd824a02f2216c9751fc110760428a1082cb19bc0b2837108b60434309848884cf099c51f42e5805a2152093c12708ce0b921ffc1c702cd0cd62c788e8850f0cd41438a6c876f124c85e85c907b10da627684e3091907c65cf872317410786212823680e301c417e418b97f6182c0f8818b03c10d6e1d68f80865b391c6f784a31c5d04b609684b2864715ac2b386c483b3147c1f080b50166022c0ec801e85cb1bb42a3843c858b189c191426b8c3a179a09fc2b5027d091633a8bba842308445e484cf1725084626584c9173d078e122906c827f0ae409f41b7951e1c9c552405188a2014204cc09500ee0f8422886bb226a28f400f839901310696293845509ea0b1209fc0d100b60d6c2a6830d0a6215f40f182110e52055c53a81b7050204e40d286010f96191433c860f0b7204fc13541a5861640640d24211864a14c42a6830d0e062dcc5c385030996055c52581b7050204e410883cf05ca1912108c5330ee21dcc7d6880b02861544054844306f22d920dbc54d061a06dc29841e38a9a059c00986450afa14c42a6830d0a524434196821103c50cb62a6830d221a14a400986450a6227e4108c0e10502183409c821085cb19e42af86ad0b7d05de04a820080a30e4c02883d3016a02cc0bb42898a82114489241fb951e090c53e4199897a0662068c0d115cd0776348841c838713dc36a419982260a220bbc375003d034615c82b50173070c578405b80b603440a88af080e31fcc89d405b80b603440a88b2680b7053c0a880b901a2016c03887030a9a05b615c830c80e327e40cc820503ba1314363852f060e0cf4092854d065a0c340b680a706ee0a043308b730c6605dc04082fd085a1bfc405860100e21dcc3ee82e507fd077615c8b868173054402d80d1055615340cc82b902de0c2c0b680a706ee05dc05c41998aa606640fd8433014d0666009815113a6097c1fa819903462e1c5a18b73099607720b6c16d06190d663488b4280b7034415c815100b50cd625e84c514cd0cb60a58a4a850f13142658a6284cf090c51b4199867a0cd432986b71056099a068c14f01a206640e140d183320344118c729167503460cc80d103c507760c88f1882db0c2c11840d182da0c2c0cc834103ba0b0c196870302961ca41b4852f06820a045e480d114ea267c25e8d4083bb05b40cc87290296092c18583410a62191453a80a703ba05dc143432d846214c20b6c19902d907de3dc85508333066419682b90e4206e459f4199833227a40cc832d13e2052c4e5830b13b6172c11881f706b228320ccc32d03322b9c0a58a3f0682142421d82050a5e2ab489d877310162b1c381852516120bac1db443b87ea1c8458f41998572066415c8ab322761dcc3de832e876f12f42a841dd837607721bdc72716390cb615c83138e4e2cf20ccc14b1481060618d86f88137066404d414993fe0cb432b40b784ca06443a381131851026e5c08b39005e0bfc34680b7005e0c3417f8181047e052456d8aa1013625645ac409b805e0c6c0788bd10626026c5384149805e0c3417f823f12b22a7c18d82f106861ef43d2802f061a0bfc2fc826501e22f3c32d8bc30d921cc205bc02f05fe072412d833b06f6152c05b814886f700bc17f830d0392096c899802f061a2a7c1598bcf047e03c45ab4361805e0bfa136c26d05630d84158871286c30ed41e083c31c490c7671d8b19075e38b2136c3b71c7106be7218f97035e3c9a123cb81048e2c4a06bc45501ad00be017826d0303057c0c0426d812a18642928136844f09b47fa402f805e057c5c0416588b61d120a6c6d11de502e631686ff0f16187a017c37b029a2d5c0178bdf0c762ecc2928ad702ae29bc05c831d05e60a645e7871f17b635c43de877318ca19745e1414d805e2f7c38f82b317b500be017863b09562eca017c63b176614940b2836117be1ba421d8a9f029a29bc08f802f044d10ee1b08bdf0dd2059431d8bb30a4a048421d822686c318ec5d98ad716260d840b28b5706f606ec18c82f3065e1eec7d682910e8e02a40188bce86f7053c54f416595ae2c4c1b0831905e60d0c31d8bb30a4a1ef41558ad705e60d840dd879918c2059205cc43b167100be7e880b90a9211442ae802f0d0107661bd841682cb076429c81d68047328440b866f13ee0b4416790150c1a0594011870f0b861b9221dcac716a506de2a185250dd60f8422880310d2602d4045876b072e18342af86a68063150c29286eb07c211442ae86810d2610ec1cd808b072e07e41c28469006206da399c7a320d912ae2a380bb095505c6306861302e1)) (q (ReplayFast.packedGroup 6 0x50e00884312276050c3b8878f0385050e299807f00e2195434340838286163404140bf888e2a52041c12b0286020c1fd80bf1621050e299814302e60bac2ac877310160bf425e84c516150776064801103ba158c4e541dd81920044248852103ba285c75c8a21002207c6509821313e507760088a210022095c50941c1802205044f940c9802217d42f281dd058614cc7ef80c90baa07043bf8773002217d42848c6503ee0fbc2ac8667089201e40f8846f082a2ee20fbcfad10121dfc3b980110bea09cc28482fd0ab2319426184c50cce07c41b88415177907762f2840d0d3a00442fa85d5015e0c943c187a11412078a0e0c1590d5106ce1398c63091d069610c842e828723b434c8142830f27840a089ea82e72c1412b8afe82870bec0bc833518ca2b0a09bc2f10e5d022e008900880871534106403185e2311a011c1f70f5d00460af854d00461194045802300221ca45e98eb90ae615341868043197219141798317029e15f4255803116363644054832f03760a443dd40438046004409b808b0046153418681570c9200443948bd3029e15f414085051d7215cc18b85430272050c290846302360d540e090b30085050e2998bc918ca1dc43b98fad1016050c054837904222e7c28f85508117022c0088023026f08c406bc65f0111022e008802316f63ae42a1854d061a055c04586490ae6084c5b9852108c60d540aa87010cd2061c0d9408b970e008e06b81dd02e6008c0fd8525194209cc0ee80d70e4206943758157053a142422883e10512150431284890d262f3429385fb0116319409b90130eea18341b287eb0aca11fc22f84b483f7077406b8721034a008c5dd814f0b120c6c0ab829d03f619745e641fb8a6631943b88fad028602a41bc8353058e2e8a06bc0d705722c9a06bc1a500461bac06b8ca10a4a0f8414485410d26022c09b860d0aca12d430e82c881af06940ee82730046055c52580d70bba053c548861d06c613942e081fa81af0694011865d01ae07740ab8a4b034a053c54880bb04e60de40fdc443057d035e0ee85ed02ae2db40d282730046292c0a78589085a0f3c3b88fad1522050c05480d70886197415f41dd834a008c11d82d9027e0b3c35282a307a217fc3368700834b00442da8023034a07741538bae83bb07747ef8b1083bb055c53581dd03722b4a0eec319064d06960088b7a804700442a682ff004644cc0d2808904cd06962a682ff0022008c89981a50e4e2c74178865b02ae090c2a98c650ee61ef439641a5834a153417f801100460a8c35285430bfe12d4234846b03f21144144808b072d06962a682ff0022008c32581b70a66055c2a981a508862d94163865b16e5008e23e872717a900462a682770022057c232401182be09dc00882b90045059624a8b8b0a622dcc5a1832903b9008e4098b26802309dc08180110bba19bc2f6814f0b12008c0b282b303f61c845b0824d01e107ee081852117162d945a183290986044c348839108be1232011c2770022040c2ee814f0b1217b40ab829d00461c8418d845a804709dc00881030bba053c2c485ed02ae0a745b683cf0ee23eb43a383128023055c13b829d05f6040c011852f029e16241a8872106362f340fd8c6516c21dc43b98fad0f7a050c05480111ae217b21a8cb73143a0c4e1598b42857f14e45b2429d94f21c8452542779fbe008a118c231164d099e1898b2684ab2dcc3948bc88127024c5a1424396e61c9c5e5402382be008a0e6cb5d0e3a2d820b7cb3b0e462cf208fc659039900de51f8a41012202dc516402382de055c2a680230e4200dc2328b1f14f2047c5e6814f0b1207ec1598b6083f715342328a1d02e70ae4409411f8e42153423287030bba204c2f6824305662d84078814f0b1100de011872902de055c01b8b1b14ea053c18c8aa3023e2d7419b854702e61c441558689167607ec5e48277099218043098adf0f960a020fdc5090a5e12f42308c65020e1dc43ba87731f5a1fbc3f5880b0286129423f855101520e241b283a1088220b45cf826f07a9047e0118729006e053c551815714ea0bd41ae8b1a806f008c0b78157029e0a9c4ac81b9087609540fd8037023e0ae45998b2109822aca08fc11f0ee21dcc7d687bd0e8e0cbc55a4037806e2a541a88a7c84ab0244516826701e20ae452041cd897a07320fdca8115da034450e8b08823f31945a7871915a100de17a8255153607ec65a8a84804715340118b43006e0acc232403780462d0c0ab8a4b02de14bc19b8959170e13142a381730e22159c2b482ab164e095c5b982170e7a05c42d18b6d006e13245b2844d1575008e0ab8a4b023e2bc40b7831f029e2a3c3a381130efe1e0439f81ad00462e2c3748691071a2dcc38185dd164e0a7455d40238efe1dcc0118b6d0372132a0d6c7470f021cfc089852f170e1a3c2548141035a2dca011c023057e2dcc6328b2682df153417f820d029e06dc2ae87471f5a1eec0ab855302de2e2417a856082df053c0db855d02de1c9c57882b9016e2c9a2b0c72d1639157e55d872715c115762a682ff0bf22d7a2a9ca4b0e4e29da2a5c6e719b502de19280b6889b1424226420b8e8e044c09082f101e2099410545498e8e3eb43dd832e8a732dcc1638b268a632dcc25e8b7a88872db42218b6480a3140c0284527979a041c59f451f8886) (ReplayFast.packedGroup 6 0x8e4cf8b32803b0f8485740138c720cec3a540118046004403a80130b12030c02d401380260ae400880230115004e0088075004615f432f805a802301d401180110a9a04ec009810308ca00741ff8812803b008c0098075164e15342328103038e0272009c01d0572004a00ec0750046099c009813b0039004e03a80230a9a020c18682310616004c223865f050203440448cb90a4a191438385730a9206b2009c54d00ea0c3401182310e06004401b82810a0a004c18d8255011e192415580b90ae619140cc82c2811f01d404180230102194405b401380ea00dc14085050a9a0c3401182310e06004404180930172029c0098a1506fa023a05cc54d00ea0c3401182310b2e19ac886812305020c2c04181c901c2164c1f3802d01a2071427c856d1a4500de03a8083004615341868cb90c8a00dc32485ef00f2195405bc65f01a100de03a86450a9a0c3401182310e060954041803701ad029e03a8644813b004480140938022346c03ac2b500ea008c0a88a8481172a14053863900b501d615d80230d9e3f7c03a809300460044068808b19720b0c59984470a0a0df425e84c50d15022e03a802301a217543bf87730d9e024c045913b0ac62902049c023057605ba047cfdf01a1022e0118ab280eb008c00889f0804701d40118011011e17b400985b50a5e040c65c854d08ca1774045820f012612f405b87211776111c04e8551053a20247d6814b0b121d1c1598090816f008c03a81030022023c2f680130b6a14bc045854d08ca177404984bd1972198404e829d0a521e248868b8b041e06142a88809029617bc7d685890dba07d40f4883902ca0ccc0548238813b13cc632408f804601d40478589013a052c14e409d8116008c03a82f90a9a1194081807f22761ddc3ce817b049e18ac0eb8601059627dc13e8092811f008c2a6807508ca040c0478311102e024c8868273039204a4045801104c605ec12785ef09ee1da475b84771dcd024e03a802316e61c845e6408f8276153403a80b6811701d401180110ce101d60ac802301260aec03a83050116008c008808f048a15643b88fad013a176c16182af02a207343a3850a813b15643ba87a70eee1e74040862b0c0234f432784f4811f008c77b8cb90c02176c03f808f2275024e15d85068117008c00882bb033501d601182bb026901c65038ab680871bac2908302806f14bc03840239fbe010c03a80230022022c04e8093014e0a6c15381b904be04f40518037088e3fcc738842b023100de053862700462734021829b14ba2c0c5a6803715910276045804300ea008c00889e90632024c14d89cb054e06e450689d309fa276a049c04300ea0074011408b80ea008c021808b003a029c31389cd05362bc45258b43006e06e455d401d8022153400e8166811701d400889f880873f7c021814b0046010c4e680750346029c1bb801101160b0c04e855301261c9c08f8af116e61a8c31682410dc209840d98249159d024e03a855305ba008c02189cd0126004404e8b89163a092c18b83430f7a1dcc6328559048602f433240439fbe010a05bc01102cd010e03a81b70022022c16180b90e4e2bc402180b70ab902e603a81b70022022c161809d0a9a2e2458e824b01e20834049408b9fbe008c04589cd00ea024c05386270abe004404e80b90e4e2bc401b814b0aa502e65c48b1d10de0f32045c075036e02e42ae8fdf00ea157c008809d0046274c064821b0546189c04580be81930c84132812100ea1d1c078877f1712152c57840bf86f62bc205cc075008501c625e80708117175405783250e6501d615d802380ea00442a68023061a0a6c04582051d72020c32482c3014e189c3228573006e197c05c408b9fbe14bc011854d061a01d414d86490a12020c0458cb90d820a0429084470ab2133c6a0408b804615341868075053619240538627010600444e9864522761dc43cf808b16362e1c0dd831910de0872045c52f0046020c2a6830d00ea0a6c3248729098a095c0388b7305da198203acfdf0a9a008c186808b0b2e44342d08529024615f40418011017e08141618075170e2c6c17881a080eb15f4041854d061a09cc394864515e2038403a8280817f022c011857d0106153418680bf19720a04223850501922e1c58d865100f217ba064c729098a0df457840bf817e008c00889d30a9a0c3404583110a5215f45c380f10e0e15ca05fc54d00460c34045910d0afa020c39481410c8a1b745788b4301c21e0c057832505021e840b881e30c4e402a045c0230115020e0088208806f0c7c89d87710f3e21bc0f1402382a203242b18fdf055e020c00882c30a5e032465c803713a228b4545843d017e09940118a83152e0c7c0c885590ee21dcc3d4880b085e0a5424e82fc804714bc34784c51502008c14b4037855e020c00880c919720b0c092803716ba02dc58d403784e605045768b4d0a9e00da092c0110382061c05b89f481073f7c04180c9024a158c5164125824a020c0ee80c90286158c53a4143802202440a0814307e6169a0a1ca3f14d628dc21480e10a4a2972092cfdf1d72020c0ee80c90ac612445168a3f0a021484292828708720df2041cfdf03ba0324157849109ca1484292808315162a8c1098a9a8107142409580110a66020c0a1812507de1dc47d685d516162c1420185c115f5)))) (q (q (q (ReplayFast.packedGroup 6 0x2ce04780230162288c04d8725144102c628d85aa81370ae40114099833a283204ac08f0e361c7c5118d7b144102360b1808e810f058c5b6407786821a6c392871b16c22d741fa85f880df3c7c7b882151d5101ae7228e07042a3762028c18500a2054c53e405180d62aec0288a3715a606140b089db00de0acc55a406f85ea06143a3877f0ee605e40ce8ac880d7058c0c2405180ea05740c24041810a01fc530403f8b4a2a5201aca371f122972003c005006a0b9c16a80070c0207fc4ab40218a463e9a004c009003f007c0af815701a1007e01782b9003b0ad41864009805e057c004816d013500260af8009005e00fc035814b0082007c0798201003a449c010806f00ee16842d1848f03160e6c02840218b32025200fc54100ee03e4485808d07320e6c00f846b004212d431480bd0b3240b2020c02f001200fc0af80e70402007489382ad0082168c037c41b0f620b3c3a0809880d70e4c22a8c3700de0f640738123040100fe01f806b0a0611541568c3680d700fc01381570a82002403b802f199e052c035818b017a0e6c21080f30516007c0588b9b08d6449c2ff80ff05a20c54043406b8b3e025201fc027001605fc0c1803f00d6137c04a80bd0295025613585ea80d7065c0af81570a82002401780ed08aa01ac1cc84210bce021c84585ff19b21b941864087895a14ac24786410dbe19fa035c5410966181c23481f905fd0146099801f040211ec020402188d6449c07f82d103fd00761688a1e80130024043806b02ae00bc0af80d10a820074010861d0619008604a8c2f08a2052432b80950042106200ec15f005e0c340438157012a01ac0af80d10dde30bc234801d0d3e17fa004c08700d602540ab845100a2057c07c80c90011021e04a8451010e02cc20c861707b6043411240b380ee025403580b308a2021c233815f016a02ec1838c2f029e00bc1ba83730ab6007c07583e1055609a4272846d0ed6195c0f383951a3e0cfa075c28d057219f42368268810f025403580b3017611440af8011010e03ac01f82b9055617ac3fd8ace81d7057c03b8095016602d405d8c2f0ab6007c075820119324402075c14f097227fc1138127067e079a043c077012a01ac0598451016a0f8420b84e51a22021a059c45101f1026601782fe810f09a400f406b84b2026c017816c804312e40bb4009805e00240ec812705fd002605a802101d600bc05980a9036601ac00482fe80d7053c0d080bb02e20c94017815702f6025422883e10832105c30b861109ca138c043806b0efd021e05488390ea605440d18385097610cc2df40098366053c0d084ab02e20c940ab817b03ae025401783e10a8e1bb400482010b46043c207806b0efe1d4c0d1869308d207e404c406b8ee6319418682b9032100260d9802f023e055c0bd83010a2a05c419286e7018e07241f481990972400402880fb034614dc23087530efe1e0c3b987b30f4204bc098806b020a021c3a783df001217cc0de81930441008e01181291509008e09e8b27030e07a459b81df167607d459e8023166a04d408dc4630a361bac29d84e102360d5427f85f702aa0e1417481090b9a081a011c18703ea2cf428d81e9166e14ec0f189f1024a290409e8b2705ea0c6c2878557088207dc573824b015e0d0c40887bd15661dcc65c802283ef04f40ef81f71fbe2cfa0fbcb3b0e3e2c9a0fac1df167604f43928b2683bf061c0f48b37027a2c9c0fa8ab303ee2cfc30e810303bd07de0f48b370bb2061a0fac1e313e204f4593831b024a29040c3819d1666267c3b9836a83d304f459381e9167e07d43a38b210e3e0acc59d41f5827a2c9c0f189f1024a29043bf8773133e2ccc0ce818683d314dc0f189f1027a2c9c0928a41030e14fc0f4877f0ee6267c59990ad024a29043bf8773133e2ccc227818683d3078c4f888ed0d79078e0b0818683bf1c6c59e40118022091a04dc011013500be008802e83bb004414241d7802221020e6c011162d071e0088bdc838b004439541c3802213420e0c01109a506e600884d6836f004426c41b380222dc20d6c011160d068e0088b7883430044546419b80222a7a0ccc011129106460088b24830f004459c418580222b5a0bec01115b105ee0088a4882eb0044587417380222c4a0b8c01115dd05be0088b1482cf00445d9416580222d5a0acc01117b505460088b84829700445ce41438022280a09ec01102c62ce209ac71f167d04a6008815316710496008815b167102de53b872514e9029e05b809d814e027206ec51301020372091c5990f61047e0088161170504662f085af09ca05d416c807d0dc6042432681f88207146c1b140f186763942070c2cf21cd035e0088b8081a300445c080c9802205840178bdd002203440b0802f0192053c5378bcf16722a7c06b820d16ad035e00886e70d36082c4298bc316261a2419d8d230e2205f41b440d1802205841b040c98186058418640c38022058401740678022056c03340bf881617f205ec26d056202f438983b91ed902f61e28c928173077c32140b797c62e1c38d8be4814f1c9438b8b8a813b2f9c38f8b88812714f427f408f8022286a045c71b154d022628686590dce02243fe87b50fd6212c24183f10a890226286865907da0fac2bd85448107092c18c876d11d101d60ad805b80220a0a01bc01100cd) (ReplayFast.packedGroup 6 0x12e0258165030605848588ef082c3012c0b0418788a600220b2ceed1dde09742d9816d213605920b0ceed02c211e475b41619dda05c43fb903502c1060e77681831de5061623a85e91f82059a0c1c6d103b905fe1c9810e82f7146c05341779e723d1c0998f5282e73cdc0a18f3282e30e7c0e1416d873e06e20b3c39f036d05961cf838e82c30e7c1c5401f877a007a0afc3bf003d05761dd801e80cb019400f4159888a007a0abc4cd003d05561dc801e82a70f0c00f4151898e007a0a7c4bf003d052e1d9801e82930ec400f4143875e007a0a0c3ad003d04fe1d4801e827b0e9c00f4135874a007a099c3a3003d04c61e3801e825f0f1400f40858782007a020c085008104a61028add0435009610280250435049e2ec8008824b0ed400f4123959602f2043c25b010e098208fc2052246086a08ec69f0c11011e023849b09323b32087c453105a16ba086cec9008e12747a7410589ce13bc080c557001103fe28c800881f714f400440f981a6372a020c041159903ce129824915e103c6243801a817b02f41ed801e804f009c66784b9080a28d2058ce4d084a38ca03bc1d500ee399c0e88e7e80ef073c0e98ef880cf0f64058801e80b7062c00f403186ce007e0188b6502c6057c00f40318012067400480770192000c02d8b4900f6019c0188b9f0e4a2e82033c067001203c407b8ba281e303240798341023a2be41848ac080b70bd418b805b04960d0c3de8773133e01ea02dc0f315f100c607680d714aa03cc00480f10b062d240648341023a2be4502807b133e1dcc3de8031166235ec02d40f39fbe03c65d1806780ce0d0441340678012019c076c19d0011035e0ad800880cf019c38f8b9e81930584004406782a605845498067000502ee2728d5a805f0dfc55c802e816b146c84c8fcf0cc60b4c15440999b9212746dc406780f6019c6bd8023063629544cf87730f7a04da03bc15b14a9016e0a9815b033a29540b0807b1526000c4cf87711f5a23a42ec821a805f19b484c401f806e050a00ec1bf0025004663287430a89002602d802f001202d400f911d05460c32004c0090c7202d2004c0b5005e0024008801d00450046139809902be0af2004c0110d1205cc313809902ca0ae401181a500110046313854706ee066c090817300ee1b9c04c81650e220cc406b82f70176056415c802300220b340dd80098012061205dc0d70e4a01da05ac02f02be0bfa04cc037000600bc0af8098816302c405d80b5019238ba049c51907c2024a020c1c900821072059c6eb016501fe03d8081149501c67f9807100fe291a075ca4b14f21c6c53b40e78a2e43d200cc7011f9e006430140d182a6053c02d40c981760eac7204001800233c429a8e04817702c405a83c1075238c205ac3c507860d6a059c6ed014d02c618e8b19078e0ec47bd409b859e276204cc20d05fd02567018e25035237da045c08b1549023e551808d8e4a2a92043c161001101ee0b380b302c2021c5d7809502ce01ec0118b6d176e1c7c5dd808d169a023c5d4872506562ee454a833d069d02360b3807b00460cdc1a7808c810f000c5b68095176e026c5db816700f6008c0ad8a5d16da0aac0478ba90a1e1c945dc851b06160b7c058815309b63f3c220866b152a2c0c057824b102202ec564407b84e601ec043816680f7008c0b3816100f602545db407b80f62ebc0b38153152a000c178871f01062eec7ef8b0280f7059c03d8099012a2edc0b3834102b62974178831b06861ef43b98c651752023c382809b8e3e2eea04cc095176e059c001825104962b24581809917760cec1ab808c81331c7c5db409582ce0ae4011809b177202cc5b680950b5a056c5d48a5d013202d204ac095016b0acc5a6409582ce056c52e8baf0166054c54a82b90046025450e8ba88137059c0b182b90046059c5b6809b0b06056c5a68a5d012a02645d4409b81362db2059c16302cd026e38d8bba8133059c34d8c6519d22ee43b9864f0f7a43bc564822f013502565b68a5d0132025204dc161000502660b3816104a6000a04ac31705ea0d0c3dd8099012a2eba04ccfad02ce1d1c03d409582ce16b45dc871b0cb62eea047cb6d169a2edc04780230e4a2ee40b38153152a1c7c0a08bbb02362eba047cb6d176e1c0c046c725177101ee0a98a9480ef00bc0e34003800627440a9808e8007023c0b189f900ee2894001871f1441000e03d8a2300ea272c03b8a250dd227e418d808d011e0acc4f98299142e16b45098ce90c9e000c87789da8007099413e850f0da6000c018407b80ee289438d89f880ef27e4046808f0a7e01ec50b80951442160c89986a502b6272c04c809b144601dc8458a128137023c11d82cf05b2146c09f80bb1f9d025603d8a1713f20234047807513961c945118eb9023607c203dc08f0a7e27e404680751396025451087250282095c51189f3142603dc20381010d6a1abc04c862f0312085c03d818e8133276c4fc831b0132023a04ac0751396023c29f808d0b0627cc4298a1d0d12284c38880f1059e27a440b820b0dce288a046c08d0136289404a80228137026c510808f02c627e405a808f0046058c4fc831b02b6272c059809b1442146c18584db1f9e19ec33584d5142627cc1958a170176276c04cc9d309fa026205dc1390b7102d63928a22816702cc046c08d13f1)) (q (ReplayFast.packedGroup 6 0x31c24983b707a6005420880cf01b63aac11f863d018e278c03381491d1e0f4c24d841306e6047c03e84b680273a046e081311d0500460098011047e18f4039849318ce019a039c23f0022004c08b80770c7a01cc07981bf046a0b3c19d80e103fa01fc05e80e900f21864053407f822e03cc03b81bf047e0044009863d00e608d407080371f4e01fc171852280ff045c079823f00ee06fc00880130c7a01cc11a82cf03fa17ac03c8fef006d01e615c8c6280e710cc03382e1100900ee00f81311cf5004e01b8117002200ec009405f8062388a022c42702c900ee11f844f007601dc07985a3037e03a4167830f0a461ec43f3403b847e067c667820100ed004e0088117047e004c07981650076033c11f89e70076052406a8e54807708fc4f3803b019637540998dd2807736f46df81331b85004e00880371fde045c03b80f3037e02a4220803702b6034411f801304a601fc02f4011806e045c0ad80d1018e08fc03c8011015201cc0518015165a40bc009803b0882017a01dc011018e00dc08b815b01a201cc596823f0146415c01e803b0a7a02f463380bb20d6027c2bf84331b0601142588205029e2d8a04fc037018e00440ad80730a7a415c01e80bd0aae146c0104073833a00da02fc25300ca2a3c2888b8a802300dc08b815b018e08fc0a680cf00ee03cc0df8073089e00545fb82cf02ca00446c1805f040a027c196814f0089027e2f5910305720084640405f9b0612da008c23f022e00dc0ad814d01e601cc0b28077037e031c227801517ee0b3c02a8161043e14f40678555013e10dc00890e10c2a017c11b843f217a174c24584b1008a08140a7832c80bf108c32181b08023180401b811702b6029c30d82530b420ae45258b890dca008c00883231f62017a04fc23f022e01dc07981bf006e056c063801517ee0b3c10f81ff1f9e029c1298a4b17120ae462e8023091e09fc0224073822e00dc0ad814d00ee08fc07980d3019e031c6078c11033a30d431b81bf0a7a00540398bf7017a0b3c1b680210bce1b2c6404073802a00f42fe809f021601cc073414d806e045c0ad814d01b6031c11f807701e6059c757801f029204c47538eab21863ac20b3c16102ce3aa409e81651d59059e00f814902ca3a920a6c037022e056c063823f1bb201dc079814d1bae05846e981331baa059624981e082c306fc20580e9002a0b3c5fb414d827e04940428dd51ba6430c6ed411782c600da08ac03d0816415a085c53d02123c0c81441098a7a1a0480d9046818719dc5c3407784a6093c55d4069826638aa02fc2bb008b094c5b94039829a012c02280770186109c01c88310b2a002c212823700d2374470c8e011bce085402f810902de05d4370849d1c39042628b8457023e12746c18e1c80bf374470c8e01042a08dc5be805f1c1a053c018817505422c02034c8310016165400f806916fa069c78a40698bd6007c418800b0dc2002421284270542145c22b83450dfa047a01cc0450186109c03b814d00960e6c21084250072007c03485eb0dc601b6693800880d3109421385eb092a05a437086e300120a847758f3d1e763d0479f85f10e121644034403980da00e470684011dd603f60cf800880db38646e88c051802150427480e700da08dc7008215039a05bc3718a7a80db12bc8454039892a00e46ef40698b6e129a02fce1900be374201ccdd11c2e2ffc60180391bcd017e11b8e01042a2c2c0d686e3213229ec586403988ee00e42c88169009a03f40e087f90fee3f3441b857700be0dbc7eb810b00d201b4152811707ee09d413c83ef06421dba061c0c30b3a01140848831001603b41c1410981860024111853b215a3baa061c0c302a6049470640c39c22007c79a4077822a01160a6816500ee05240998e0d0b3a10046dd816108f60114204810905ca0d1c2f187971c3a148c24c80c308ba15d45d88a6d0102285a084c149026638340b28409021211ea0b0c077029204cc706859d029a012c0b48e170b2217ac37086e31c3a386c24c85bd0c7e201470c85f10e1215ba03bc1651c1e007c799859d208a007c799814d00ee102423d85eb02133e9c01085dd005901de7a7801f1e6610042ce804b02d208047a480770b2204243718f4d0c7e1bd44028f4b0b6e17c4384858110b20712084cf4f0ec605f47a581090e122b920a6c161029905960b28e1102923d0a0b2c13f02a6383a0a6c14d210217140b281490da23d3a0b2c14d210217143688e1c829b05342ce904502ca052470d86cd1c3905967a686cd1e9d058636385c720e642040a6c14d003e1b5c79f414d8dae386a025ceed1bea0594363804b0262052400f8eef1dd241cc773404b82ca3bb40a68df50096059c777816502c237d477683cb1dce05b477885e908ea1f247f8817082db059c8588eee82cf05942eb825c82cb37d4776816502623bbc00f81831dcd05966fa81671dd23bb40b285c707963b9c0c28ef10dc640120b2c1671dd23af40b6816520a505b66fa8eb702ce3ba475e8eed02da1fdc02f9159051e13b20c1cdf5030637d4776814921863ba20c1c3cb0097012c7744167809637d20b0c25d1dda05440b381611be9059e8298ebc82cb1f14567416180963ba41e58ee70b8e3bb475b847702c23bc42f487c91fe21b5c0b341618dc24012025ceed02923bb4025849b1d79) (ReplayFast.packedGroup 6 0x2d4068812d01ae035421280cb084e37746f9804d071202c4013836500ae03a405780050b2a20c408f8e09002a0444089816b0b7637140ca803301561e42002c0d51c8601240398421084a171c2f580b50196307c6f980fb09fe0e2405880270736118c256800500c21c242f3859b217a393c704847505262d4206ac06501aa01ca065c6e10ec902d608b8073804e01cc71e81251c8501ce013801f02aa3e3202bc0ff024642aa013c0ed004e015c6c98d3f0b3a0d2202bc05700e6019406a408584de02d202bc073010a015c7b5408580e6009c0248105010a039c7758f9302a6032a042c0411f26054c7cb4073804e01247138e49183e1674076837f070604d40058831029a040487a40278092009c7138c1f1c86021471e80731c9e048c094c01b01f6108424340739c86021471e81231c86021471e8c1f0bae01246678073026a361c0a34073999e37f472180851c7a032460f85d7009202fc1c0837f1b8a002c6f1856704f6051c001807b00463b640b78ff2804f01cc09885d7004e16540d74027826204bc7c68049029a009c0da8f0a80e7175c03941018842040201bc12902e6052401b41739c1e050c70a413d81f60402094cf531c26052c7a2410982123ce47a9801f1c29038e70f8e23093238aa034c069033a04f40cc84010b8a17ac22080c901a2036c131817302ca04a415c85dd18c6038c204852281c703241318087037e170c2e287650b9208fc04d823d056602a471b800301d2125c0718aeb06362d0a0b9c5c30ace05ca034c19d027a17140348e36833b04f42e485c5003e05247908f65034e17ac03c8efa827b17242e28f291f0a391c09e8f73034e17ac03c8f0c82e705cc1bf419b81b608120ccc5c3019206640b980f8833317147c88f7f029238fa0cbcf251f3208547594193822e1c520c8cfdf010d038607080d8831f03fc08040cd8192098a004c0cd0011062e6af800882ff05fc00441898b6200220c2d0e10011043e0878008804b009400440bb81760022073c0e7001102d605a8008805f00bc0044183972a002208dc11b0011046608c80088207040c004417d88b200220bdc4d5001105de26d800882eb12040044173889600220b8d099001105be0e5800882db088c00441698de600220b3c58b001105962ba800882c70b5c004416185be0022015c02b0011056e877800881ef03dc0044159a0ba00220a6c53b001104d628b8008826714fc004412d88ae0022091c44f0011045e2aa8008821b1474004410b8a360022084c1091e6e057c70941098262057470640ef884a1bda074c08b151d016e1eb805a817316bc00440538db60ce460d40419062002c826403782623d1a00cc29f0402168c3d84011965e07aa002c0090192058c02980ef006e188c15985eb003202e405381630166155422780d70a8213c406681db04be00441cd84250842109c0028003095a02b44f381310081033618790e11f9e16e43208608817300240b180c90172098c01b8009089e02e42aa8053021213c41998019056617ac0088feb05a60aac6d590e081730424004803705661554077854105560c3c1a68fcf096a1ac42dc4019801200dc15981630166155422780c90c46014c11f80b901d2029c19980cd0ef206fc1878018817308fc00480370aaa113c06480ef02c615044e980cd02120c3c8708fcf0b72190405c4109801200dc15981630c46029a020ce1d1c3236ec384804081f3038400140ef8d721c2a052c131010a384201bc00902c6150401b855680a700241118c730d72002423180530df6145c6af8163019215042128421016612b41558d2720d6029483489ef07ca098c00240e980ee000a01ccacf0072384a023c047021903860ac807a81b7058c00440d98192000a06ac00908ae000a00ec039003a3d12069c0b71495032e09780571dd63e5a063ce4302823e0a060cfdf15e5027e005839c81273b046f881a71d8901fe03f80930286052c72140939c6604c47c1407f9c923e5c0a48f8680fb01cc7218e2702ba3922039c0731ede04c47ba407382be007c7cb405d80ba38cc72181331c4d017602e8f6f02923d8202ec01f027a3e0a02bc15502a63dba01bceb9006e05ec00440378d5617fa00ece13027a3cda008c17702e604d40ae8f44800f03cc11f8007003a01da003c07f00fa0174039803702b60044063823f0a7a030400386c3013e015c36286ef0c8e024c82b86e10fc9015e063807d047e0174060800700fe00dc29e836d00e6004402b86c3013e1b1419185790dde191c04980cb086601dc30d80e110a1032e03e801100e6161c1ec409f8d3e0e4c65e85df0c623e9203fc07d00e600dc00886bf0a760e4c361812c80fb00dc229801080bb00dc008845300b901ce01b853d0022114c1b6807f018e1a8410280d1047e03cc039807d0152094c61a8b8b058a2d0a03fc06301e501f60688073006e056c1298b4317162e2452581130f2a1a443bf80d91da501ce1298a8e80bb08fc31e80f300fa08dc03980ef00ba170c2cf822518f901ce11f807d01e608dc31b80370a7a034c03b81bf04660cec16789e3002201cc063807f186e081424e8e3f20fa0c8c2c3847109d6048a03fc0f91bd901f601b815b002201f42e78a7e80fb00dc24980c7047e42f431e800b021101ce06780db00e606ac74c4073847e00dc0ad80110c7a))) (q (q (ReplayFast.packedGroup 6 0x140401680d1002a026407480170ee23eb40808c57056600f2016c00f0033061c1c980bb06be107a000c0d10116036c007818702d2044405d800100320464074804f0dc241e406d807305661b8c01e802d1db63b3c23a8ed6807b032c03940198002061c05e4001830e00040c38111017217841e58159021e0034005803d008205a405c818701da043c544822d0031022e06880d70116005600780db030e046400a40a580c61d1c576408b8116028e0b4800e8117003c0c3811101320ae40c381110116036c02780530302008a036c39300da0e1a02cc05900a1007608581610172007204fc0fb01e1026e06080d8801303ec00440978d660362008c01101b101de03b80d8812b030c06c40938a5a0362032c06501b10096064802481133fcc06c408381060362043c13701b102062c280d880ff063406c405580aa036203cc68301b101d6064821a80e323b406c406f933e0362036c0c914d101ae0648b2c80d32a1c06c406391d20362030c17901b1016612880d880af02bc06c405384a60362026c08101b1012e06480a28093039406c404781be0362022c0cf01b1010606480c48073032412f403784960362015c3c90251008608583f8803f043404b4003819201c4001401d81f6042c08d81271fbe04e42f5817500120122003c0c901b63f7c12f89d301ae028c6dd8c3d1ce61bb40c38007029204c47368e6f1cea04a4775806d0081001e06480a313a6097c739801f1b75000606d801d0192008410280d1001e035c15982b9000205a40c48003009e03a404c800708c2048429b80ed00f6008c0838a1d030202245a240018002019a010ccbd001d007606d80158192019c4ac84930266060c05e800f02fa0a7c001800703222b3a007c01d002a019c01080db0246032400a801d00b6003c0158fdf08820acc15c80d7000601ec0118007022e019401c87930131003e06481231fbe005400e805b199e02a406a82b3057201d408a8037047e08ac066800f0e760bbc18780d9013201ec03280dc801f168c23d8849014a07cc00785790de215c41384037819200dc0038002807327dc278402b81f610dc2d180a508f5008600a801d01b6021c01080368053065c037815f00d5009e0438109004303cc06c4015819200840cd82b300ea00ac2ca801d0246009c0518015073a159c2e883e3007207b40264027819200ac21281230042066c15c82b300ea036c2138595003a00a401c80cd01260114013807b009e000c0a7803100ca388a013c0c9004200ac213842501b6165400e82b3057200a401c802703360334167810b02063f3c2e881ef009901162ee80c900f6000c032848f0dbe03fc02b403981b6042400380d88053108409180fb0b2a318c27d80290d2a04d402984fe8053032409184fb18c6109406d84270b2a121401c8045019a009c0ad809b0052148c04f403981b6021c06c8007009602b2015c0fb031e0074015402f81920414001402181b6053400e80ed00560474010402b819203e4000c2b3092602f403c8000804303b415c801d0042333c0158167003500ae15984930dca1a5402981928043032415980ed004210842498127006601ec001805300ca039c08b84ad0dca1a142d4804f00620252010c39902061974066802f008a012200ec6e1007212dc06486e301b61b8401c800300ca0acc003802b003a16742f38047065a01a424c8060803b032437180ed004205c406d86e100fe00e400e800300ca01ec0718031091e013a00ec0c901f610d4388870d00c60b3c16d81f9010e080c2ce859f13a6007201cc0c901da1b8c010807b01f20acc06b85c72186179c2cf811f1062016400a80c9092603ec06d8003000e019401c8b67019a021c2108425013606fc57e411f8192430c07680db0dc600840b8807b024e058c0018065009e00c47118e2908f23782020c0ed0081044e09a83028223042c09e410595c609445c540c1815e030205bc0b71499040606d8b8a8093032402440ff81020262075c0db014d035607580d50286052c60940eb9afe30640a48d5681ab35440988c0a8197044c5a140c795462a3c38f8aa6816b023c547402b840a00ac10d4093810e0cec013405380a608a436c81a719ed01360268a5f012612740ae81311c55029630d85dd0c3d012e07680b50bae02940258c01021230140948ccf0dca3524567404b81da175c0848ccf036a012a052c0a51c2604bc7a840b58bae00dc0c380668127297c049849d1c963cb40d38f108163061c2ca40ab821613c204cc0db01d5021672c8e5b0286395203fc2b90bd501f606d807381920812023c6e1008d013652f804d0262024a030c49d1bd501766e38e8902623a2a02bc0991b8500b61ac8b8a8043166401085e702b600b2026cdef1bd205746f8404984be274c0844033806601246bf801f1a710126098815f1a6500ce60c8c1302ba301a013c26308e6021a002c005004e00cc0a081491f1900160198005004e3df40a980c6806700140138e331c7a04fc0634027800a01fc002805d1b0600140138f8300c204b408b81231dd6059408f84a31da9009e0138149000a01840198135025a059408f849d1da100ce2ce812306fd009e091800500fe01747218e33025a3bac6c1813500c2059424c811e800b009c1b2807d00e604b400180730b8e108421285eb016a021406d80730bd6) (ReplayFast.packedGroup 5 0x240084013800200140768009001a038406d80b3002605440ab8075002201ec5c48b7315e205b402b8093047e01540894013800203b406d80e100120034095813b00f6144c0268b8900d21dc43bb8fad0ebe1f840088af100ae01c402384dd07fa17ac1b2815f003601ac759401180023f7c053400981b60624006812b0242044403d8513009a004400080210c020c3c03d801301ea18a400485eb00b5002600085eb001202c40778026802700040c28dc3002639e42f5801a8027398c6278c5101c21bac050802b013e010c73e83dd00fa127c250834a80230014010860f061e05440ab807d16e60ba41cc818a801b0044006830f02ee03dc0098341014a00740124011801a3f7c00c80e1002a00dc0084019801a004c00bc13b1fbe003c03a8063002b00143928b1c80271dfc3b9806f00f5003e0b48fdf030e01b40bf400d800a0d0404e831b001a01ec381806f00461dcc3de8086801b0014085807b0e3e008409e80b9009a01bc5e6860108821ddc01882b6800b001403e800101b62e1c000800d001e0344047400f801e048c00280db002e061c00080ab01a22a6c063814f1fbe17ac0098a82801b003c091800d00f5004e0c3805b0b2a10942138028801b0c6c29b801305ea003403787710ee63eb43de8751008a0d0a006c00f0246035c22080db001a005c0c380ab00f600540a7805e8027035c009400f8222003a00ac01700022f22007c005000201d406d80d7016e029c0768fdf00f6034405a800f0ee23eb40318b1a801f013400b80011792266c0348b8c801b0004053800f1fbe0252002c0050002002e0c38393017207945444005800217ac06b800d022e03b4005800d084a00140198015009600240008019084212b43b280ea8033036c05940098732002200ac0ed00f6003400280170002005400c80311791006e01d815f1d0900666de803b1cf1005602680128013042c0044013800229d2002c0ed002e000405580bf08f60e0400d807b000a2f8c37a860500ba2b7c026801f14e9003607680e1002e000409e810d00f602f42fe8013009a29d2005c06701ae034406d80ed01c2005c000805b015602fc1c080a700f602d405b800d00163f7c02680950082021400a809a802f03b406d8001002e014c5c340178002005c06b8a74802f00040b48b8700f60384032804d00de1d740244015812e015c58d401180ae025c03d400f816e01ec026801117c50006051800101da036c00a80d7001e061c05c850101a201ec00c8059019a036c0398089022218840258e711cee30ec61f80510d2e0fb401f80351a2a118429b9084802b036c076800f0172043400181870222)) (q (ReplayFast.packedGroup 3 0x35c00180db0016292c38f8a79003a3f7c03e8a3f00ae020c16082ef028a0022005c00101a500260bd80908007002400580ed01b60384006800306363f7c03d807f09fa025c02b8aac80070384095804b0006003c7ef8039000e39c2007cfdf00fd003600680770256000c070807b15760f3c3bb875f00ca0122006c31b001a003c03d84fd15c5003e38f8004801b001438f802e801700240c4812b001603b4025400b8002002c000807501b62af400680fd00f601843b88fad00c6029c008801715e1003607686208013036c00980ed0012003409d801500f62e24578806901021dc45c58fad00c6003c03a401581da) (ReplayFast.packedGroup 2 0x1a2000c06d8a8f0006000406b8a2c8003000409180088003000c03d804d00de1dcc3de800b1516000c0028001011a002407b80068017000c17a8001062e0d0c7ef80788003000c06d8001018d002606d80030002044405a4003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28601 : (runProg 6 (evenMask 217) (s28601,get4 s28601 0) p28601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h20 h56 h64 h76 h80 h92 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28601 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1144,Z4861,Z1144,Z1144⟩,⟨Z1948,(R Z5982 u68 68),Z1948,Z1948⟩,⟨Z2734,(R Z6806 u68 68),Z2734,Z2734⟩⟩,⟨⟨Z262,(R (R Z4034 u56 56) u120 120),Z262,Z262⟩,⟨(R Z1330 u28 28),(R (R Z5231 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2159,(R Z6182 u74 74),Z2159,Z2159⟩,⟨Z2995,(R Z7009 u108 108),Z2995,Z2995⟩⟩,⟨⟨Z465,Z4374,Z465,Z465⟩,⟨(R u29 Z1510 29),Z5553,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z6438,Z2329,Z2329⟩,⟨(R Z3207 u128 128),Z7541,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z927,(R (R Z4659 u56 56) u120 120),Z927,Z927⟩,⟨Z1760,(R (R Z5743 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2519 113),(R Z6632 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,(R Z7776 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1174,(R (R Z4898 u56 56) u120 120),Z1174,Z1174⟩,⟨(R u103 Z2004 103),(R Z6014 u68 68),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2784 u120 120),(R Z6840 u68 68),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z296,Z4154,Z296,Z296⟩,⟨(R u92 Z1393 92),Z5305,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2207,(R Z6226 u74 74),Z2207,Z2207⟩,⟨Z3029,Z7112,Z3029,Z3029⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4454 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),Z6480,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3274 64),Z7603,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4694 u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1819,(R (R Z5784 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z6674,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3540,Z7846,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3856,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u20 Z1202 20),(R (R Z5123 u56 56) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2030,Z6056,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R (R Z6863 u68 68) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4198,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1469 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2245,Z6350,Z2245,Z2245⟩,⟨Z3049,(R Z7314 u75 75),Z3049,Z3049⟩⟩,⟨⟨(R Z747 u16 16),Z4506,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,Z5657,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6554,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3335,Z7650,Z3335,Z3335⟩⟩,⟨⟨(R u93 Z1076 93),Z4723,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z5840,Z1835,Z1835⟩,⟨(R u49 Z2591 49),(R Z6723 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3982,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R (R Z1252 u84 84) u120 120),Z5164,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u45 Z2084 45),(R Z6102 u74 74),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2972,(R (R Z6910 u74 74) u108 108),Z2972,Z2972⟩⟩,⟨⟨(R Z377 u16 16),Z4318,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z6402,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u92 Z3087 92),(R Z7494 u108 108),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4594,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5704 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2498 49),Z6588,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3412,Z7736,Z3412,Z3412⟩⟩,⟨⟨Z1122,Z4814,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5868,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2668,(R (R Z6754 u68 68) u74 74),Z2668,Z2668⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,Z4869,Z1148,Z1148⟩,⟨Z1962,(R Z5992 u68 68),Z1962,Z1962⟩,⟨(R Z2756 u56 56),(R Z6813 u68 68),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z276,Z4039,Z276,Z276⟩,⟨(R u92 Z1344 92),Z5253,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2183 u108 108),(R Z6196 u74 74),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2999,(R Z7019 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z480 u12 12),Z4394,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1532 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z6454,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3216 64),(R Z7546 u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4667,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,(R (R Z5748 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R Z6640 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3489,Z7789,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,Z5064,Z1181,Z1181⟩,⟨(R u103 Z2011 103),(R Z6022 u68 68),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6845 u68 68),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z300,Z4165,Z300,Z300⟩,⟨(R Z1412 u75 75),Z5420,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2212,(R Z6254 u75 75),Z2212,Z2212⟩,⟨Z3033,(R Z7130 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4462,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),Z5605,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2365 109),Z6488,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3283 64),(R Z7616 u108 108),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u20 Z993 20),Z4702,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1823,(R (R Z5798 u56 56) u120 120),Z1823,Z1823⟩,⟨(R u113 Z2557 113),Z6682,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1207 20),Z5143,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2048,Z6068,Z2048,Z2048⟩,⟨(R u113 Z2934 113),(R Z6869 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z354,Z4218,Z354,Z354⟩,⟨(R u29 Z1476 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2253,Z6362,Z2253,Z2253⟩,⟨(R u64 Z3053 64),(R Z7334 u75 75),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z776 u75 75),Z4533,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u80 Z1640 80),(R (R Z5668 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6562,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3353,Z7655,Z3353,Z3353⟩⟩,⟨⟨Z1095,Z4758,Z1095,Z1095⟩,⟨Z1845,(R (R Z5847 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2605 113),(R Z6729 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4002,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z5176,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z6132,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2978,Z6951,Z2978,Z2978⟩⟩,⟨⟨Z382,Z4336,Z382,Z382⟩,⟨(R u93 Z1497 93),Z5526,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6414,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7503,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4607 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1734,Z5716,Z1734,Z1734⟩,⟨(R u113 Z2507 113),(R Z6603 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3424,Z7742,Z3424,Z3424⟩⟩,⟨⟨Z1131,(R (R Z4822 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1924,(R Z5954 u68 68),Z1924,Z1924⟩,⟨(R Z2678 u84 84),(R (R Z6769 u68 68) u75 75),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1158,Z4875,Z1158,Z1158⟩,⟨Z1968,(R Z6000 u68 68),Z1968,Z1968⟩,⟨Z2770,(R Z6821 u68 68),Z2770,Z2770⟩⟩,⟨⟨Z287,Z4047,Z287,Z287⟩,⟨Z1374,Z5267,Z1374,Z1374⟩,⟨(R Z2187 u74 74),(R (R Z6208 u74 74) u108 108),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3018,Z7082,Z3018,Z3018⟩⟩,⟨⟨Z525,(R (R Z4406 u56 56) u120 120),Z525,Z525⟩,⟨(R u93 Z1536 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),Z6462,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3260 u128 128),Z7555,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4678 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1791 u39 39),Z5759,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2529 49),Z6654,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,(R Z7801 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,Z5093,Z1193,Z1193⟩,⟨(R u103 Z2021 103),(R Z6035 u74 74),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2829 103),(R Z6850 u68 68),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4174 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u92 Z1446 92),Z5437,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R Z2236 u108 108),(R (R Z6266 u75 75) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3041,Z7146,Z3041,Z3041⟩⟩,⟨⟨(R Z695 u16 16),Z4486,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),Z6540,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3319,Z7630,Z3319,Z3319⟩⟩,⟨⟨(R u20 Z1001 20),(R (R Z4712 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1827,Z5804,Z1827,Z1827⟩,⟨(R u49 Z2577 49),Z6694,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1215,Z5148,Z1215,Z1215⟩,⟨(R u103 Z2060 103),(R Z6075 u108 108),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2947,(R Z6876 u68 68),Z2947,Z2947⟩⟩,⟨⟨Z360,Z4234,Z360,Z360⟩,⟨(R u93 Z1485 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2264 u12 12),Z6372,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u64 Z3058 64),(R Z7365 u75 75),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4547,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u92 (R u80 Z1649 80) 92),Z5692,(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨(R Z2457 u16 16),(R Z6574 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3373,(R Z7660 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z1108,(R (R Z4780 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z1865 u108 108),Z5855,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2615 113),(R Z6736 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4012,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,Z5185,Z1304,Z1304⟩,⟨Z2136,Z6148,Z2136,Z2136⟩,⟨Z2985,Z6974,Z2985,Z2985⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4354 u56 56) u120 120),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u29 Z1501 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),(R Z6422 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7509,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4618,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z5733,Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z6610,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,(R Z7750 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z1135,(R (R Z4834 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1936,(R (R Z5962 u68 68) u74 74),Z1936,Z1936⟩,⟨(R u49 Z2682 49),(R (R Z6773 u68 68) u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1170,Z4893,Z1170,Z1170⟩,⟨Z1973,(R Z6006 u68 68),Z1973,Z1973⟩,⟨Z2780,(R Z6825 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z292,Z4135,Z292,Z292⟩,⟨(R Z1383 u28 28),Z5292,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2197,(R Z6218 u74 74),Z2197,Z2197⟩,⟨Z3024,Z7099,Z3024,Z3024⟩⟩,⟨⟨(R Z536 u12 12),Z4415,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),Z5580,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6472,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3267 64),(R Z7571 u108 108),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z981,Z4687,Z981,Z981⟩,⟨(R u103 Z1808 103),(R (R Z5775 u56 56) u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),Z6662,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3528,(R Z7819 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3850,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1198,Z5099,Z1198,Z1198⟩,⟨(R u103 Z2026 103),Z6052,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2833 103),(R (R Z6856 u68 68) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z335 103),Z4183,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u92 (R u76 Z1455 76) 92),Z5459,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6274 u75 75),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3045,(R Z7207 u74 74),Z3045,Z3045⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4499 u56 56) u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u93 Z1593 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2398 45),Z6546,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3325,Z7646,Z3325,Z3325⟩⟩,⟨⟨(R (R u20 Z1015 20) u28 28),(R (R Z4718 u56 56) u120 120),(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨Z1831,(R (R Z5812 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u49 Z2587 49),(R (R Z6715 u68 68) u75 75),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3888,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1241,Z5159,Z1241,Z1241⟩,⟨Z2067,Z6084,Z2067,Z2067⟩,⟨Z2965,(R Z6894 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z369,Z4243,Z369,Z369⟩,⟨(R u93 Z1489 93),Z5500,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2268 u12 12),Z6382,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3066,(R Z7390 u75 75),Z3066,Z3066⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4568,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5700,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z6580,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3385,Z7685,Z3385,Z3385⟩⟩,⟨⟨Z1117,Z4804,Z1117,Z1117⟩,⟨(R (R Z1869 u68 68) u108 108),Z5861,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u20 Z2644 20),(R (R Z6741 u68 68) u108 108),(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3651⟩⟩,⟨⟨⟨Z247,Z4027,Z247,Z247⟩,⟨Z1324,(R (R Z5189 u56 56) u120 120),Z1324,Z1324⟩,⟨Z2152,Z6156,Z2152,Z2152⟩,⟨Z2990,(R Z6994 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R Z402 u68 68),Z4359,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u29 Z1505 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z6430,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3201,Z7534,Z3201,Z3201⟩⟩,⟨⟨Z883,Z4652,Z883,Z883⟩,⟨Z1754,Z5738,Z1754,Z1754⟩,⟨(R u113 Z2515 113),Z6620,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,(R Z7769 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z1139,(R (R Z4855 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1943,(R Z5976 u68 68),Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R Z6798 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1145,Z4863,Z1145,Z1145⟩,⟨Z1950,(R Z5983 u68 68),Z1950,Z1950⟩,⟨Z2743,(R Z6808 u68 68),Z2743,Z2743⟩⟩,⟨⟨Z263,(R (R Z4035 u56 56) u120 120),Z263,Z263⟩,⟨Z1332,Z5232,Z1332,Z1332⟩,⟨Z2161,(R Z6184 u74 74),Z2161,Z2161⟩,⟨Z2996,Z7010,Z2996,Z2996⟩⟩,⟨⟨Z466,Z4375,Z466,Z466⟩,⟨(R u93 Z1528 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z6440,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3208 u128 128),Z7542,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z928,(R (R Z4660 u56 56) u120 120),Z928,Z928⟩,⟨Z1761,Z5745,Z1761,Z1761⟩,⟨(R u113 Z2521 113),(R Z6634 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,(R Z7777 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1175,(R (R Z4899 u56 56) u120 120),Z1175,Z1175⟩,⟨(R u103 Z2006 103),(R Z6016 u68 68),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2785,(R (R Z6841 u68 68) u108 108),Z2785,Z2785⟩⟩,⟨⟨Z297,Z4155,Z297,Z297⟩,⟨(R u92 Z1395 92),(R (R Z5307 u56 56) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2209,(R Z6238 u75 75),Z2209,Z2209⟩,⟨Z3030,Z7116,Z3030,Z3030⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4455 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1566 29),Z5601,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2362 109),Z6482,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3276 64),Z7606,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z988,(R (R Z4695 u56 56) u120 120),Z988,Z988⟩,⟨Z1820,(R (R Z5785 u56 56) u120 120),Z1820,Z1820⟩,⟨(R u113 Z2554 113),Z6676,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3542,Z7849,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3857,Z88,Z88⟩,⟨Z1203,Z5132,Z1203,Z1203⟩,⟨Z2041,Z6062,Z2041,Z2041⟩,⟨(R u113 Z2927 113),(R (R Z6864 u68 68) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4202,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1470 29),Z5474,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2247,Z6352,Z2247,Z2247⟩,⟨Z3050,(R Z7323 u75 75),Z3050,Z3050⟩⟩,⟨⟨(R Z748 u16 16),Z4507,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5659 u56 56) u120 120),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u109 Z2420 109),Z6556,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3337,Z7652,Z3337,Z3337⟩⟩,⟨⟨(R u93 Z1077 93),Z4726,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R (R Z5843 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u113 Z2602 113),(R (R Z6724 u68 68) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3990,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5172,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 Z2110 109),Z6114,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2973,(R (R Z6925 u75 75) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R Z378 u16 16),Z4322,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z6404,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u92 Z3093 92),Z7496,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4599,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5710,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2502 49),Z6592,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3413,Z7738,Z3413,Z3413⟩⟩,⟨⟨Z1124,Z4815,Z1124,Z1124⟩,⟨(R u109 Z1905 109),(R (R Z5869 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2675 u120 120),(R (R Z6759 u68 68) u74 74),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1149,Z4870,Z1149,Z1149⟩,⟨Z1963,(R Z5994 u68 68),Z1963,Z1963⟩,⟨(R Z2757 u56 56),(R Z6815 u68 68),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z277,Z4042,Z277,Z277⟩,⟨(R u92 Z1348 92),(R (R Z5254 u56 56) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6200 u74 74),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3000,Z7024,Z3000,Z3000⟩⟩,⟨⟨(R Z481 u12 12),Z4395,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1533 93),Z5569,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6456,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,(R Z7547 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R Z933 u84 84),Z4668,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1787 u39 39),(R (R Z5749 u56 56) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2526 49),(R Z6642 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3491,(R Z7797 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,Z5068,Z1182,Z1182⟩,⟨(R u103 Z2013 103),(R Z6024 u68 68),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2813 u39 39),(R Z6846 u68 68),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z302,Z4167,Z302,Z302⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5425,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨Z2215,(R Z6256 u75 75),Z2215,Z2215⟩,⟨Z3035,Z7137,Z3035,Z3035⟩⟩,⟨⟨Z671,Z4466,Z671,Z671⟩,⟨(R u93 Z1580 93),Z5606,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2381,Z6534,Z2381,Z2381⟩,⟨(R u64 (R Z3285 u56 56) 64),Z7618,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨(R u20 Z995 20),Z4706,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1824,Z5799,Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z6684,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1209,(R (R Z5144 u56 56) u120 120),Z1209,Z1209⟩,⟨(R (R Z2053 u39 39) u56 56),Z6070,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u113 Z2939 113),(R Z6872 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z356,Z4226,Z356,Z356⟩,⟨(R u29 Z1477 29),Z5478,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2254,Z6366,Z2254,Z2254⟩,⟨Z3054,(R (R Z7336 u75 75) u108 108),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4538 u56 56) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u92 Z1643 92),Z5671,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u109 Z2424 109),Z6564,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3355,Z7656,Z3355,Z3355⟩⟩,⟨⟨Z1096,(R (R Z4764 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1847,(R (R Z5848 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R (R Z6732 u68 68) u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4003,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1287 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),(R Z6142 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,Z6959,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z387 80),Z4342,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u93 Z1498 93),Z5527,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z6416,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7504,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4608 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,Z5718,Z1735,Z1735⟩,⟨(R u113 Z2508 113),(R Z6604 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3427,Z7743,Z3427,Z3427⟩⟩,⟨⟨Z1132,Z4823,Z1132,Z1132⟩,⟨Z1925,(R Z5956 u68 68),Z1925,Z1925⟩,⟨(R (R Z2679 u84 84) u120 120),(R (R Z6770 u68 68) u75 75),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1160,(R (R Z4885 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1969,(R (R Z6002 u68 68) u108 108),Z1969,Z1969⟩,⟨Z2777,(R (R Z6822 u68 68) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z288,Z4122,Z288,Z288⟩,⟨Z1380,(R (R Z5273 u56 56) u120 120),Z1380,Z1380⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6210 u74 74),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3020,Z7083,Z3020,Z3020⟩⟩,⟨⟨Z531,(R (R Z4408 u56 56) u120 120),Z531,Z531⟩,⟨Z1552,(R (R Z5577 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u45 Z2338 45),Z6464,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3261 u128 128),Z7559,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u20 Z942 20),(R (R Z4679 u56 56) u120 120),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u103 Z1796 103),(R (R Z5770 u56 56) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2530 49),Z6656,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3506,Z7803,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1195,Z5096,Z1195,Z1195⟩,⟨(R u103 Z2022 103),(R Z6038 u75 75),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2830 103),(R Z6851 u68 68),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4175 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R (R Z5439 u56 56) u120 120),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R (R Z2237 u75 75) u108 108),(R (R Z6268 u75 75) u108 108),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3042,(R Z7152 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z696,Z4491,Z696,Z696⟩,⟨(R u93 Z1590 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),(R Z6542 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,Z7643,Z3320,Z3320⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z4714 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1828,(R (R Z5807 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6696,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1218 20),Z5151,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2061 103),Z6078,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2958,Z6889,Z2958,Z2958⟩⟩,⟨⟨Z363,(R (R Z4238 u56 56) u120 120),Z363,Z363⟩,⟨(R u93 Z1486 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2265 u12 12),(R Z6374 u108 108),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3060,(R Z7375 u75 75),Z3060,Z3060⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4551,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1659,Z5693,Z1659,Z1659⟩,⟨(R u80 Z2470 80),(R Z6575 u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3375,(R Z7667 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z1111,Z4799,Z1111,Z1111⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5857 u56 56) u120 120),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2616 113),(R Z6738 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4014,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z5186,Z1307,Z1307⟩,⟨Z2145,Z6150,Z2145,Z2145⟩,⟨Z2986,(R Z6975 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4355 u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1502 29),Z5539,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),(R Z6424 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z7510,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4619,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,(R (R Z5734 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u113 Z2512 113),Z6612,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,(R Z7752 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z1136,(R (R Z4845 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1937,(R (R Z5964 u68 68) u74 74),Z1937,Z1937⟩,⟨(R u49 Z2693 49),(R (R Z6774 u68 68) u75 75),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1171,(R (R Z4894 u56 56) u120 120),Z1171,Z1171⟩,⟨Z1974,(R Z6008 u68 68),Z1974,Z1974⟩,⟨(R Z2781 u120 120),(R Z6826 u68 68),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z293,Z4138,Z293,Z293⟩,⟨(R u92 Z1388 92),(R (R Z5294 u56 56) u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2198,(R Z6220 u74 74),Z2198,Z2198⟩,⟨Z3025,Z7101,Z3025,Z3025⟩⟩,⟨⟨(R Z537 u12 12),Z4418,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1556 29),(R (R Z5581 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),Z6474,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3268 64),Z7572,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4689,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1809 103),Z5778,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),Z6664,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3530,(R Z7825 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3852,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1199,Z5101,Z1199,Z1199⟩,⟨(R u103 Z2027 103),Z6053,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2835 u120 120),(R Z6857 u68 68),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4186,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R (R Z5460 u56 56) u120 120),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R Z2241 u75 75),(R Z6276 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3046,(R Z7285 u74 74),Z3046,Z3046⟩⟩,⟨⟨Z724,(R (R Z4500 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1594 93),(R (R Z5647 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2409 109),Z6548,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3326,Z7647,Z3326,Z3326⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4719 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R (R Z5813 u56 56) u120 120),Z1832,Z1832⟩,⟨(R u49 Z2588 49),(R Z6719 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3946,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5160,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2069,Z6086,Z2069,Z2069⟩,⟨Z2967,Z6895,Z2967,Z2967⟩⟩,⟨⟨Z372,Z4246,Z372,Z372⟩,⟨(R u93 Z1490 93),Z5501,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6386,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3069 64),(R Z7395 u75 75),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4575 u56 56) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5701,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),Z6582,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3386,Z7733,Z3386,Z3386⟩⟩,⟨⟨Z1118,(R (R Z4809 u56 56) u120 120),Z1118,Z1118⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5863 u56 56) u120 120),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u20 Z2648 20),(R Z6742 u68 68),(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3661⟩⟩,⟨⟨⟨Z249,Z4030,Z249,Z249⟩,⟨Z1327,Z5217,Z1327,Z1327⟩,⟨Z2156,Z6158,Z2156,Z2156⟩,⟨Z2991,Z6995,Z2991,Z2991⟩⟩,⟨⟨Z406,Z4362,Z406,Z406⟩,⟨(R u29 Z1506 29),Z5548,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z6432,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3202,Z7537,Z3202,Z3202⟩⟩,⟨⟨(R u20 Z894 20),Z4654,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1756,(R (R Z5739 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6622,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3458,Z7770,Z3458,Z3458⟩⟩,⟨⟨Z1140,Z4856,Z1140,Z1140⟩,⟨Z1945,(R Z5978 u68 68),Z1945,Z1945⟩,⟨(R u113 Z2719 113),(R (R Z6799 u68 68) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1146,(R (R Z4864 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1951,(R Z5984 u68 68),Z1951,Z1951⟩,⟨Z2754,(R Z6810 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z267,(R (R Z4036 u56 56) u120 120),Z267,Z267⟩,⟨(R u92 Z1335 92),(R (R Z5243 u56 56) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2170,(R Z6186 u74 74),Z2170,Z2170⟩,⟨Z2997,(R Z7016 u108 108),Z2997,Z2997⟩⟩,⟨⟨Z477,Z4386,Z477,Z477⟩,⟨(R u93 Z1530 93),Z5556,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z6442,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3209,Z7543,Z3209,Z3209⟩⟩,⟨⟨(R Z930 u84 84),Z4663,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1762,Z5746,Z1762,Z1762⟩,⟨Z2522,(R Z6636 u108 108),Z2522,Z2522⟩,⟨Z3465,(R Z7780 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3814,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1179,(R (R Z4900 u56 56) u120 120),Z1179,Z1179⟩,⟨(R u103 Z2009 103),(R Z6018 u68 68),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2786 u120 120),(R Z6842 u68 68),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z298,Z4162,Z298,Z298⟩,⟨Z1401,(R (R Z5308 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2210,(R Z6242 u75 75),Z2210,Z2210⟩,⟨Z3031,Z7128,Z3031,Z3031⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4456 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z5603,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z6484,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3277 64),(R Z7612 u108 108),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4696 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1821,Z5786,Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z6678,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1204,(R (R Z5134 u56 56) u120 120),Z1204,Z1204⟩,⟨Z2043,Z6064,Z2043,Z2043⟩,⟨(R u113 Z2928 113),(R (R Z6865 u68 68) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z347,Z4206,Z347,Z347⟩,⟨(R u29 Z1472 29),Z5475,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2248,Z6354,Z2248,Z2248⟩,⟨Z3051,(R Z7326 u75 75),Z3051,Z3051⟩⟩,⟨⟨Z750,Z4510,Z750,Z750⟩,⟨(R u92 Z1637 92),Z5661,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u109 Z2421 109),Z6558,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3351,(R Z7653 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u93 Z1083 93),Z4730,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5845,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z6726 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3994,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u29 Z1255 29),Z5173,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z6122,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2975,Z6947,Z2975,Z2975⟩⟩,⟨⟨(R Z379 u16 16),Z4326,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1495 93),Z5507,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z6410,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7498,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z823 80),Z4602,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1712,(R (R Z5713 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6596,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,Z7739,Z3417,Z3417⟩⟩,⟨⟨Z1127,Z4817,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5870 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2676 u84 84) u120 120),(R (R Z6761 u68 68) u74 74),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1154,(R (R Z4872 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1966,(R Z5996 u68 68),Z1966,Z1966⟩,⟨Z2768,(R Z6819 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z285,Z4043,Z285,Z285⟩,⟨(R Z1358 u74 74),Z5263,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6204 u74 74),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3006,Z7029,Z3006,Z3006⟩⟩,⟨⟨(R Z483 u12 12),Z4399,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1534 93),Z5570,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),Z6458,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3258 u128 128),(R Z7550 u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z934,Z4670,Z934,Z934⟩,⟨(R Z1788 u39 39),Z5750,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2527 49),(R Z6644 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3500,(R Z7798 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1184,(R (R Z5069 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u103 Z2015 103),Z6030,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),(R Z6848 u68 68),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z305,Z4170,Z305,Z305⟩,⟨(R u92 Z1443 92),(R (R Z5427 u56 56) u120 120),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2229,(R Z6262 u75 75),Z2229,Z2229⟩,⟨Z3037,(R Z7138 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R Z693 u16 16),Z4471,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1581 93),Z5608,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,Z6536,Z2382,Z2382⟩,⟨Z3317,Z7621,Z3317,Z3317⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4710 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1825,Z5800,Z1825,Z1825⟩,⟨Z2575,Z6690,Z2575,Z2575⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1212 20),Z5145,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2057 103),Z6072,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2942,(R Z6874 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z357,Z4228,Z357,Z357⟩,⟨(R u29 Z1483 29),Z5480,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2256,Z6368,Z2256,Z2256⟩,⟨Z3055,(R Z7341 u75 75),Z3055,Z3055⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4539 u56 56) u120 120),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R (R Z5676 u56 56) u120 120),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨Z2435,Z6570,Z2435,Z2435⟩,⟨Z3359,Z7657,Z3359,Z3359⟩⟩,⟨⟨Z1101,Z4765,Z1101,Z1101⟩,⟨Z1850,(R (R Z5849 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R Z6734 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4009,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1292 93),Z5180,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),(R Z6144 u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2983,Z6972,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z388 80),Z4345,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1499 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z6418,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7505 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4611,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,(R (R Z5721 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z6606,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3428,(R Z7748 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z1133,Z4828,Z1133,Z1133⟩,⟨Z1927,(R Z5958 u68 68),Z1927,Z1927⟩,⟨(R (R Z2680 u84 84) u120 120),(R (R Z6771 u68 68) u75 75),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z4886,Z1167,Z1167⟩,⟨Z1971,(R (R Z6003 u68 68) u108 108),Z1971,Z1971⟩,⟨Z2778,(R Z6823 u68 68),Z2778,Z2778⟩⟩,⟨⟨Z289,Z4130,Z289,Z289⟩,⟨(R Z1381 u28 28),(R (R Z5281 u56 56) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2189,(R Z6212 u74 74),Z2189,Z2189⟩,⟨Z3022,Z7087,Z3022,Z3022⟩⟩,⟨⟨(R Z533 u12 12),Z4410,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1553,Z5578,Z1553,Z1553⟩,⟨(R u45 Z2339 45),(R Z6466 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3263,Z7568,Z3263,Z3263⟩⟩,⟨⟨Z962,(R (R Z4680 u56 56) u120 120),Z962,Z962⟩,⟨(R u103 Z1797 103),Z5771,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2531 49),Z6658,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3512,Z7810,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1196,Z5097,Z1196,Z1196⟩,⟨(R u103 Z2024 103),Z6046,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2831,(R Z6853 u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4176 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (R Z5450 u56 56) u120 120),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6270 u75 75),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3043,Z7165,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z711 80),Z4494,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1591 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2394 45),(R Z6543 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3323,Z7644,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z4715 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1829,Z5810,Z1829,Z1829⟩,⟨(R u49 Z2579 49),Z6704,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1229,(R (R Z5153 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u103 Z2063 103),Z6080,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2959,Z6892,Z2959,Z2959⟩⟩,⟨⟨Z365,(R (R Z4239 u56 56) u120 120),Z365,Z365⟩,⟨(R u93 Z1487 93),Z5496,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2266 u12 12),Z6378,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u64 Z3063 64),(R (R Z7378 u75 75) u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u80 Z811 80),Z4553,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5694 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2476 80),(R Z6576 u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3382,(R Z7671 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z1114,Z4802,Z1114,Z1114⟩,⟨(R Z1867 u68 68),(R (R Z5858 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2617 113),(R Z6739 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4022,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1315,(R (R Z5187 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2150,Z6152,Z2150,Z2150⟩,⟨Z2988,Z6976,Z2988,Z2988⟩⟩,⟨⟨Z395,(R (R Z4356 u56 56) u120 120),Z395,Z395⟩,⟨(R u29 Z1503 29),Z5541,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z6426,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3169 64),Z7523,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4649,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,Z5735,Z1751,Z1751⟩,⟨(R u113 Z2513 113),Z6614,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3454,Z7754,Z3454,Z3454⟩⟩,⟨⟨Z1137,Z4846,Z1137,Z1137⟩,⟨Z1940,(R (R Z5966 u68 68) u75 75),Z1940,Z1940⟩,⟨(R u113 Z2708 113),(R Z6794 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,Z4895,Z1172,Z1172⟩,⟨Z1975,(R Z6010 u68 68),Z1975,Z1975⟩,⟨(R Z2782 u120 120),(R Z6827 u68 68),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z294,Z4142,Z294,Z294⟩,⟨(R u92 Z1390 92),(R (R Z5299 u56 56) u120 120),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2199,(R Z6222 u74 74),Z2199,Z2199⟩,⟨Z3026,Z7110,Z3026,Z3026⟩⟩,⟨⟨Z618,Z4434,Z618,Z618⟩,⟨(R u29 Z1557 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),Z6476,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3270 64),Z7575,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4691,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1815,(R (R Z5779 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z6666,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3531,Z7835,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,Z5109,Z1200,Z1200⟩,⟨(R u103 Z2028 103),Z6054,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2893,(R Z6858 u68 68),Z2893,Z2893⟩⟩,⟨⟨(R u103 Z341 103),Z4187,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u92 (R Z1461 u84 84) 92),Z5462,(R u92 (R Z1461 u84 84) 92),(R u92 (R Z1461 u84 84) 92)⟩,⟨Z2243,(R Z6282 u75 75),Z2243,Z2243⟩,⟨Z3047,(R Z7308 u75 75),Z3047,Z3047⟩⟩,⟨⟨Z741,Z4502,Z741,Z741⟩,⟨(R u93 Z1595 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6550,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3327,Z7648,Z3327,Z3327⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4720 u56 56) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,Z5814,Z1833,Z1833⟩,⟨(R u49 Z2589 49),(R Z6721 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3978,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5161 u56 56) u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),Z6090,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2969,(R Z6903 u74 74),Z2969,Z2969⟩⟩,⟨⟨(R Z374 u16 16),Z4250,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1491 93),Z5502,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z6390,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3080,Z7489,Z3080,Z3080⟩⟩,⟨⟨(R u80 Z818 80),(R (R Z4576 u56 56) u120 120),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5702 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),Z6584,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3393,(R Z7734 u108 108),Z3393,Z3393⟩⟩,⟨⟨Z1119,Z4810,Z1119,Z1119⟩,⟨Z1871,(R (R Z5864 u56 56) u120 120),Z1871,Z1871⟩,⟨(R Z2649 u56 56),(R Z6743 u68 68),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3672⟩⟩,⟨⟨⟨Z255,Z4031,Z255,Z255⟩,⟨(R Z1328 u28 28),(R (R Z5218 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2157,(R (R Z6170 u74 74) u75 75),Z2157,Z2157⟩,⟨Z2993,(R Z7002 u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u1 Z408 1),Z4366,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1507 29),Z5550,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z6434,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3205 u128 128),(R Z7539 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z908,Z4656,Z908,Z908⟩,⟨Z1757,Z5740,Z1757,Z1757⟩,⟨(R u113 Z2517 113),Z6624,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,Z7771,Z3460,Z3460⟩⟩,⟨⟨Z1142,Z4858,Z1142,Z1142⟩,⟨Z1946,(R Z5980 u68 68),Z1946,Z1946⟩,⟨(R u113 Z2720 113),(R Z6801 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1147,Z4865,Z1147,Z1147⟩,⟨Z1956,(R Z5990 u68 68),Z1956,Z1956⟩,⟨(R Z2755 u56 56),(R (R Z6811 u68 68) u108 108),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z270,Z4038,Z270,Z270⟩,⟨(R u92 Z1337 92),Z5252,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2179,(R Z6194 u74 74),Z2179,Z2179⟩,⟨Z2998,(R Z7017 u108 108),Z2998,Z2998⟩⟩,⟨⟨Z478,Z4387,Z478,Z478⟩,⟨(R u93 Z1531 93),Z5567,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z6444,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3211,Z7544,Z3211,Z3211⟩⟩,⟨⟨(R Z931 u84 84),Z4664,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1763,(R (R Z5747 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u49 Z2523 49),(R Z6638 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,Z7782,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨Z1180,Z4902,Z1180,Z1180⟩,⟨(R u103 Z2010 103),(R Z6020 u68 68),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2787,(R Z6843 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z299,Z4163,Z299,Z299⟩,⟨Z1404,(R (R Z5309 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2211,(R Z6246 u75 75),Z2211,Z2211⟩,⟨Z3032,Z7129,Z3032,Z3032⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4459,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z6486,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3280 64),(R Z7613 u108 108),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u20 Z992 20),Z4698,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1822,Z5797,Z1822,Z1822⟩,⟨(R u113 Z2556 113),Z6680,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1206 20),Z5139,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2045,Z6066,Z2045,Z2045⟩,⟨(R u113 Z2933 113),(R (R Z6867 u68 68) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z353,Z4210,Z353,Z353⟩,⟨(R u29 Z1474 29),Z5476,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2250,Z6356,Z2250,Z2250⟩,⟨Z3052,(R Z7333 u75 75),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z758 80),Z4511,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5666,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6560,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3352,Z7654,Z3352,Z3352⟩⟩,⟨⟨Z1091,Z4731,Z1091,Z1091⟩,⟨Z1838,Z5846,Z1838,Z1838⟩,⟨(R u113 Z2604 113),(R Z6728 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3635⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3998,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1281 93),Z5175,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),Z6130,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2976,Z6950,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z381 80),Z4334,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1496 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z6412,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7502,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z827 80),(R (R Z4606 u56 56) u120 120),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1723,Z5714,Z1723,Z1723⟩,⟨(R u113 Z2506 113),(R Z6602 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3422,(R Z7741 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z1128,Z4820,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5871 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6767 u68 68) u75 75),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1155,Z4873,Z1155,Z1155⟩,⟨Z1967,(R Z5998 u68 68),Z1967,Z1967⟩,⟨Z2769,(R Z6820 u68 68),Z2769,Z2769⟩⟩,⟨⟨Z286,Z4046,Z286,Z286⟩,⟨Z1360,(R (R Z5264 u56 56) u120 120),Z1360,Z1360⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z6206 u74 74) u108 108),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3009,(R Z7060 u75 75),Z3009,Z3009⟩⟩,⟨⟨Z524,Z4402,Z524,Z524⟩,⟨(R u93 Z1535 93),Z5572,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),Z6460,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3259 u128 128),Z7552,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z936,(R (R Z4677 u56 56) u120 120),Z936,Z936⟩,⟨Z1789,(R (R Z5757 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2528 49),(R Z6648 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3503,(R Z7800 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1190,Z5091,Z1190,Z1190⟩,⟨(R u103 Z2019 103),(R Z6034 u74 74),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2828,(R (R Z6849 u68 68) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z308,Z4171,Z308,Z308⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5434,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨Z2232,(R Z6264 u75 75),Z2232,Z2232⟩,⟨Z3038,(R Z7145 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R Z694 u16 16),Z4478,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1582 93),Z5610,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),Z6538,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z7625,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4711 u56 56) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1826,(R (R Z5803 u56 56) u120 120),Z1826,Z1826⟩,⟨(R u49 Z2576 49),Z6692,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1213 20),Z5146,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2058 103),(R Z6074 u108 108),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2946,(R Z6875 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z359,Z4229,Z359,Z359⟩,⟨(R u93 Z1484 93),Z5488,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2259,Z6370,Z2259,Z2259⟩,⟨(R u64 Z3057 64),(R Z7360 u75 75),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4540 u56 56) u120 120),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u80 Z1646 80),(R (R Z5689 u56 56) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u64 Z2452 64),Z6572,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3372,Z7658,Z3372,Z3372⟩⟩,⟨⟨Z1107,Z4767,Z1107,Z1107⟩,⟨Z1856,(R (R Z5853 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R Z6735 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4010,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z6146,Z2133,Z2133⟩,⟨Z2984,Z6973,Z2984,Z2984⟩⟩,⟨⟨Z389,Z4350,Z389,Z389⟩,⟨Z1500,Z5537,Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z6420,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7506,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4615,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,Z5732,Z1737,Z1737⟩,⟨(R u113 Z2510 113),Z6608,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3430,(R Z7749 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z1134,Z4831,Z1134,Z1134⟩,⟨Z1930,(R Z5960 u68 68),Z1930,Z1930⟩,⟨Z2681,(R (R (R Z6772 u68 68) u75 75) u108 108),Z2681,Z2681⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1169,(R (R Z4890 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1972,(R (R Z6004 u68 68) u108 108),Z1972,Z1972⟩,⟨Z2779,(R Z6824 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z290,Z4134,Z290,Z290⟩,⟨(R Z1382 u28 28),Z5282,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2194,(R Z6214 u74 74),Z2194,Z2194⟩,⟨Z3023,Z7095,Z3023,Z3023⟩⟩,⟨⟨(R Z534 u12 12),Z4414,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1554 29),Z5579,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6470,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3265 64),Z7570,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z979,Z4683,Z979,Z979⟩,⟨Z1800,Z5772,Z1800,Z1800⟩,⟨(R u49 Z2532 49),Z6660,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3527,(R Z7818 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1197,(R (R Z5098 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u103 Z2025 103),Z6050,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2832 103),(R Z6854 u68 68),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z334,Z4179,Z334,Z334⟩,⟨(R u92 Z1452 92),Z5455,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z6272 u75 75),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3044,(R Z7203 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4498 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1592 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2395 45),(R Z6544 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3324,(R Z7645 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u20 Z1008 20),(R (R Z4716 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1830,(R (R Z5811 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u49 Z2586 49),(R Z6713 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1230,Z5158,Z1230,Z1230⟩,⟨(R u103 Z2065 103),Z6082,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2962,Z6893,Z2962,Z2962⟩⟩,⟨⟨Z366,(R (R Z4240 u56 56) u120 120),Z366,Z366⟩,⟨(R u93 Z1488 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2267 u12 12),Z6380,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u64 Z3064 64),(R (R Z7381 u75 75) u108 108),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4556,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5698 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6578,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3384,Z7680,Z3384,Z3384⟩⟩,⟨⟨Z1116,Z4803,Z1116,Z1116⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5859 u56 56) u120 120),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2628,(R Z6740 u68 68),Z2628,Z2628⟩,Z3649⟩⟩,⟨⟨⟨Z244,Z4024,Z244,Z244⟩,⟨Z1316,(R (R Z5188 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2151,Z6154,Z2151,Z2151⟩,⟨Z2989,Z6977,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z399 80),Z4358,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u29 Z1504 29),Z5545,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z6428,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,Z7531,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4651,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,Z5736,Z1753,Z1753⟩,⟨(R u113 Z2514 113),Z6616,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3455,Z7761,Z3455,Z3455⟩⟩,⟨⟨Z1138,Z4854,Z1138,Z1138⟩,⟨Z1941,(R Z5974 u68 68),Z1941,Z1941⟩,⟨(R u113 Z2713 113),(R Z6796 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1173,Z4897,Z1173,Z1173⟩,⟨Z1976,(R Z6012 u68 68),Z1976,Z1976⟩,⟨(R Z2783 u120 120),(R Z6839 u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z295,Z4147,Z295,Z295⟩,⟨(R u92 Z1391 92),(R (R Z5303 u56 56) u120 120),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2204,(R Z6224 u74 74),Z2204,Z2204⟩,⟨Z3028,(R Z7111 u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4450,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),(R (R Z5583 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6478,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3271 64),(R Z7590 u108 108),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4692,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1818,(R (R Z5783 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6668,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3536,Z7844,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3855,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,(R (R Z5111 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u103 Z2029 103),Z6055,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2895 49),(R Z6861 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4194,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1468 29),Z5464,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2244,(R Z6286 u75 75),Z2244,Z2244⟩,⟨Z3048,(R Z7312 u75 75),Z3048,Z3048⟩⟩,⟨⟨(R Z745 u16 16),Z4503,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1604,(R (R Z5649 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u109 Z2411 109),Z6552,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3333,Z7649,Z3333,Z3333⟩⟩,⟨⟨(R u93 Z1070 93),Z4722,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z5838,Z1834,Z1834⟩,⟨(R u49 Z2590 49),(R Z6722 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3979,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z1251 u120 120),Z5162,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨Z2970,(R Z6905 u74 74),Z2970,Z2970⟩⟩,⟨⟨(R Z375 u16 16),Z4314,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5503 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2304 45),Z6394,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u92 Z3082 92),Z7493,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4593,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5703 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2497 49),Z6586,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3395,Z7735,Z3395,Z3395⟩⟩,⟨⟨Z1121,Z4812,Z1121,Z1121⟩,⟨(R Z1894 u39 39),(R (R Z5865 u56 56) u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2662,(R (R Z6752 u68 68) u74 74),Z2662,Z2662⟩,Z3674⟩⟩,⟨⟨⟨Z261,Z4032,Z261,Z261⟩,⟨(R Z1329 u28 28),Z5230,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2158,(R Z6178 u74 74),Z2158,Z2158⟩,⟨Z2994,Z7004,Z2994,Z2994⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4370,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1508 29),Z5552,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z6436,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3206 u128 128),Z7540,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z926,(R (R Z4658 u56 56) u120 120),Z926,Z926⟩,⟨Z1759,Z5741,Z1759,Z1759⟩,⟨(R u113 Z2518 113),(R Z6630 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,Z7774,Z3462,Z3462⟩⟩,⟨⟨Z1143,Z4859,Z1143,Z1143⟩,⟨Z1947,(R Z5981 u68 68),Z1947,Z1947⟩,⟨Z2731,(R Z6803 u68 68),Z2731,Z2731⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28601 ok28601)
