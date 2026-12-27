import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s34646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 134153707094086) (lf 57349)) (node (lf 101715094462601) (lf 864785697394393132) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 7379517371482252951582) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 17181139072) (lf 1827031) (lf 1827031))) (node (node (lf 11208351879) (lf 3350935) (lf 8781623064364780814404) (lf 11208351879)) (node (lf 10847144912193109418018) (lf 963886874261880899) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729796874311) (lf 7822230229749414133804) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 76974940848136) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 3211639) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071952929991475342) (lf 7379508356586416799760) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 116560447045686) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995246) (lf 118756651761676) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86321931657349) (lf 13087473688) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076626847213796245654) (lf 109961363914776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 1107970729880502284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443416757) (lf 8560172037099036901396) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1138823) (lf 3211535) (lf 140753327095916) (lf 1138823)) (node (lf 1302683) (lf 900827139535339566) (lf 1302683) (lf 1302683)) (node (lf 8657575993) (lf 783720904437121068) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564909264) (lf 882796796832153638) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 92918464454791) (lf 3293511) (lf 8781623070961850581072) (lf 92918464454791)) (node (lf 8486322024707295297670) (lf 16107044931) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 7896161321232462676012) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 101164197019656) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 107213659176976) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691421747) (lf 8855391997673941401616) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 123158187999296) (lf 15101206729) (lf 15101206729)) (node (lf 7584211049) (lf 9445705820233207054348) (lf 7584211049) (lf 7584211049))) (node (node (lf 17044108140563) (lf 1080953531236483100) (lf 17044108140563) (lf 17044108140563)) (node (lf 106115288719513) (lf 11275567132) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106603593) (lf 1107970730014720014) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896681) (lf 6789140491931134230550) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 8560181053094384680996) (lf 2483134469)) (node (lf 105014031999119) (lf 12080930868) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 900818892795478068) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 936856485035114564) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3391835) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936279962452104) (lf 85771570872336) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119311039013001) (lf 8855301942174068244526) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257865) (lf 9445561702846107680776) (lf 15638257865) (lf 15638257865))) (node (node (lf 79724190736521) (lf 1008895936393117712) (lf 79724190736521) (lf 79724190736521)) (node (lf 99517816152213) (lf 954855490180513816) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 698140414741495816) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 6789140487533087719438) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782161559) (lf 1080950779504255006) (lf 118209782161559) (lf 118209782161559)) (node (lf 1007677) (lf 7896017197248293535772) (lf 1007677) (lf 1007677)) (node (lf 15101272279) (lf 738675561106538518) (lf 15101272279) (lf 15101272279)) (node (lf 17248755897) (lf 114360215797796) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1105927) (lf 3309863) (lf 9076770953051996094502) (lf 1105927)) (node (lf 10773348927599370608674) (lf 954870336271843392) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821732469624815622) (lf 1008922876038611028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1071971070926241872) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720907) (lf 3309929) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739076749) (lf 11275468816) (lf 130303739076749) (lf 130303739076749)) (node (lf 15839395980) (lf 7379562419573154644020) (lf 15839395980) (lf 15839395980)) (node (lf 16175177963) (lf 9445669789237164769288) (lf 16175177963) (lf 16175177963))) (node (node (lf 7748434236364146507923) (lf 783715955561054232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 7379508360984463310872) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307415701) (lf 1152996279988477960) (lf 119311307415701) (lf 119311307415701)) (node (lf 1108019665060905138) (lf 9076770939857856561166) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 31337759301653) (lf 109964250382408) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 774711505488019486) (lf 4362575925) (lf 4362575925)) (node (lf 1007711) (lf 12349038648) (lf 1007711) (lf 1007711)) (node (lf 2105473) (lf 114361557975096) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 90119) (lf 3547567) (lf 127557308317776) (lf 90119)) (node (lf 119309428007061) (lf 1008900885470511148) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309039) (lf 7822284265248361283614) (lf 4228309039) (lf 4228309039)) (node (lf 70925010313305) (lf 882795697320525860) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 13356032135) (lf 3522881) (lf 9445795923012080205892) (lf 13356032135)) (node (lf 100617059377319) (lf 1080980471888609364) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 7084369473998944649260) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 9445372551661757775880) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448981879765196806) (lf 3342711) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3154485265) (lf 7379517363785671557136) (lf 3154485265) (lf 3154485265)) (node (lf 62128917192721) (lf 7896107289032050409536) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090799) (lf 7674584201973245181964) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108257235077) (lf 107213659275292) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558581) (lf 6346391615862070296604) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 10403037198) (lf 119311441649815) (lf 119311441649815)) (node (lf 1684411689229533238) (lf 9002983966861419020308) (lf 1684411689229533238) (lf 1684411689229533238)))) (node (node (node (lf 1204363) (lf 3195157) (lf 140753863966836) (lf 1204363)) (node (lf 10478164998020038606868) (lf 1080959575597277230) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1153027620231151800) (lf 954857690277511212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589619408) (lf 1044926383417786406) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 110512261111943) (lf 3244369) (lf 9445804936808404729936) (lf 110512261111943)) (node (lf 101716168335497) (lf 6346364587667236257808) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035271) (lf 117659287601196) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 118756383326216) (lf 16577781959) (lf 16577781959))) (node (node (lf 6420178585566483398790) (lf 878297594512916496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 131951059927056) (lf 16308936883) (lf 16308936883)) (node (lf 123709085524113) (lf 8855401035659521736776) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584194665) (lf 82472901722126) (lf 7584194665) (lf 7584194665))) (node (node (lf 30238650327059) (lf 13087506460) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639129) (lf 7084324429206577840156) (lf 12416639129) (lf 12416639129)) (node (lf 48934106505241) (lf 738675560972320788) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249001689) (lf 9002749780780306956310) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 8781623046772594769956) (lf 4630814725)) (node (lf 999903581552459926) (lf 864791188510081078) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115941660810297348) (lf 900819992307105846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1098986071620747332) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399556) (lf 3375457) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745468587) (lf 7084261372214724771856) (lf 11745468587) (lf 11745468587)) (node (lf 7969930299079227113608) (lf 109962840309806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145161) (lf 8560172030501967134728) (lf 16175145161) (lf 16175145161))) (node (node (lf 79724123619464) (lf 1080953530431176720) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025301) (lf 11275534360) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 747682759421771784) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 8560027918612425900046) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615985488007) (lf 94569274638371) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 100066027552796) (lf 1564861) (lf 1564861)) (node (lf 15101272277) (lf 891797948437413910) (lf 15101272277) (lf 15101272277)) (node (lf 1153056760913395896) (lf 130852890460196) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 7969930289725995352120) (lf 4764803079)) (node (lf 99517413531813) (lf 1080971125838446656) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512007) (lf 1080981569588297814) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 1044953871208480856) (lf 7315693605) (lf 7315693605))) (node (node (lf 10537246859) (lf 3260781) (lf 10537246859) (lf 10537246859)) (node (lf 1062952877763674252) (lf 7084324422609508073488) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027382927) (lf 7896107282434980642868) (lf 14027382927) (lf 14027382927)) (node (lf 15906726061) (lf 9445705818034183798792) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004497941) (lf 878307490654584856) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 98966247473176) (lf 65424633159703) (lf 65424633159703)) (node (lf 972894631594852500) (lf 10403020812) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1675403390463148084) (lf 90169885884436) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 48932092846103) (lf 131954482937968) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094074909) (lf 6420241643651337650206) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 13288824902) (lf 1728667) (lf 1728667)) (node (lf 2105537) (lf 135252279214136) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 286739) (lf 3260681) (lf 127557845188696) (lf 286739)) (node (lf 972878684850667668) (lf 11543273516) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575599) (lf 7896107270340352737310) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976450695256) (lf 1044925283906158628) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 40133852274697) (lf 3227973) (lf 8560226107782356140102) (lf 40133852274697)) (node (lf 127005875314855) (lf 1080981565829988419) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745221) (lf 100067101294636) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 7231790284410349322248) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387271) (lf 3416479) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583686673) (lf 7822284257551779889168) (lf 7583686673) (lf 7583686673)) (node (lf 1974481) (lf 7896161332227578953792) (lf 1974481) (lf 1974481)) (node (lf 16040943791) (lf 7305793435686459179020) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136348821) (lf 819740898585133084) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405154423445291032) (lf 7895918118056491204636) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804116066455) (lf 882790748645785614) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 91269531746326) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597587) (lf 3326231) (lf 8560036937906308562980) (lf 1597587)) (node (lf 103364630364308) (lf 13087653934) (lf 103364630364308) (lf 103364630364308)) (node (lf 1597507) (lf 864786797241565230) (lf 1597507) (lf 1597507)) (node (lf 827459) (lf 1153012774474874918) (lf 827459) (lf 827459))) (node (node (lf 92919001325701) (lf 3359063) (lf 8781713147352444665944) (lf 92919001325701)) (node (lf 128105521160357) (lf 7822104113566684741648) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 7822230230848925761582) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 7231862342004387381256) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 864780748316999696) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 8855148807692109463576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 131955623329876) (lf 5839167571) (lf 5839167571)) (node (lf 8657969257) (lf 91268994875406) (lf 8657969257) (lf 8657969257))) (node (node (lf 87421443301523) (lf 783715955963707422) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973658265) (lf 8855211860285916020764) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332287234073) (lf 891797948303196180) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248985321) (lf 9445669796933746163734) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 7969822193439333613606) (lf 13221568645)) (node (lf 319523) (lf 954870335600754742) (lf 319523) (lf 319523)) (node (lf 13490495621) (lf 900825489865244736) (lf 13490495621) (lf 13490495621)) (node (lf 1990891) (lf 972886381565771846) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 783718703803252752) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443753096) (lf 117659421818926) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 7969885227341442498568) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358941237384) (lf 9664225296) (lf 114358941237384) (lf 114358941237384)) (node (lf 6936804533563976614036) (lf 7379472332187444281368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 936833943771676680) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153054011597586640) (lf 7969741115451901263886) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 6715326495144419672198) (lf 107214062026798) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564851) (lf 105563585773596) (lf 1564851) (lf 1564851)) (node (lf 15101272265) (lf 1071941933532561430) (lf 15101272265) (lf 15101272265)) (node (lf 1007731) (lf 107763280150566) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2617434119) (lf 3408183) (lf 7674737355146901635140) (lf 2617434119)) (node (lf 125906229502117) (lf 954873083104755784) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777927) (lf 6715398563727063498796) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 1071984265065775208) (lf 15906709733) (lf 15906709733))) (node (node (lf 10537279629) (lf 3244399) (lf 10537279629) (lf 10537279629)) (node (lf 3154436111) (lf 94567664025616) (lf 3154436111) (lf 3154436111)) (node (lf 16040845511) (lf 8855401024664405458996) (lf 16040845511) (lf 16040845511)) (node (lf 16175177901) (lf 78074720927756) (lf 16175177901) (lf 16175177901))) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 7379562404179991855128) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 882790748511567884) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 108861583835156) (lf 16443662517) (lf 16443662517))) (node (node (lf 48932092846089) (lf 783720896249823267) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559197) (lf 8855211861385427648542) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 14496522328) (lf 6241820701) (lf 6241820701)) (node (lf 17248952513) (lf 118760409858116) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 130857453863016) (lf 1138821)) (node (lf 237595) (lf 878307492130979886) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 116558836432926) (lf 12819226783) (lf 12819226783)) (node (lf 123710025179345) (lf 1098968479434702884) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9740205143286557491204) (lf 3162439) (lf 9445804931310846591046) (lf 9740205143286557491204)) (node (lf 6715398561535624495238) (lf 15033720928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852041) (lf 105564659515436) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 9445399573259522048008) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745239183) (lf 878285499884830736) (lf 11745239183) (lf 11745239183)) (node (lf 7583834129) (lf 7896107262643771342864) (lf 7583834129) (lf 7583834129)) (node (lf 14027399313) (lf 8265105220901695832128) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946281) (lf 7969930265536739541004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230218758660702340) (lf 954852741669879836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107974313) (lf 864783497901375516) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076770979996205891734) (lf 1044920335231418382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 118757322850326) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 7305793448880598712356) (lf 1409359877)) (node (lf 10551816850382935736334) (lf 900827139937992756) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 680003) (lf 1080959579355742254) (lf 680003) (lf 680003)) (node (lf 843843) (lf 972878684984377400) (lf 843843) (lf 843843))) (node (node (lf 110511187435657) (lf 3211609) (lf 9445804941206451241048) (lf 110511187435657)) (node (lf 1044936279962468516) (lf 6641530507245635469328) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906181) (lf 8855256906177794457646) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621353597059760200) (lf 7305658325498614562824) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1140957193) (lf 900827137522073616) (lf 1140957193) (lf 1140957193)) (node (lf 64325255864357) (lf 810740302104395800) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 1269883) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 130851414065166) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985504407) (lf 900809546275553310) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526441) (lf 8855220867485170778140) (lf 12953526441) (lf 12953526441)) (node (lf 123709622509781) (lf 1071941933398343700) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443580601) (lf 91270471270436) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 9445669805729839185958) (lf 11074183301)) (node (lf 1400995) (lf 900825489529700416) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 963880282695057480) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1107994370387132486) (lf 1990819) (lf 1990819))) (node (node (lf 24740957921293) (lf 3178857) (lf 24740957921293) (lf 24740957921293)) (node (lf 3020201997) (lf 954855489643642896) (lf 3020201997) (lf 3020201997)) (node (lf 15906414733) (lf 7822239241346715402292) (lf 15906414733) (lf 15906414733)) (node (lf 1639371844329750628) (lf 9076689871766028861448) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 82814444134824463330082835) (lf 878287699444989976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857884217955877012) (lf 6641611576436974796824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530389) (lf 1098963530357309448) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662547) (lf 9445624756539425865742) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900678) (lf 100066832965686) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466523) (lf 8855392004271011168284) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 11007123492) (lf 778333) (lf 778333)) (node (lf 140753864851644) (lf 135251071254566) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 8560226106682844512324) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 1080973874818842696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166964805) (lf 8855220876281263800364) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 1108016360619688046) (lf 16443613413) (lf 16443613413))) (node (node (lf 11611119757) (lf 3178869) (lf 11611119757) (lf 11611119757)) (node (lf 96218744414351) (lf 7895990169053459496976) (lf 96218744414351) (lf 96218744414351)) (node (lf 122059750949006) (lf 8855301946572114755638) (lf 122059750949006) (lf 122059750949006)) (node (lf 15906676909) (lf 7969669056758351577100) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235091) (lf 1080947480969371672) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 8855301930079440338968) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 1044920335097200652) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007221) (lf 129752305074196) (lf 2007221) (lf 2007221))) (node (node (lf 10330573028832560971784) (lf 810742501865848876) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548469) (lf 7379508364282998194206) (lf 1548469) (lf 1548469)) (node (lf 6376054815) (lf 16375570548) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 140750642741316) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3326211) (lf 135253218738246) (lf 90117)) (node (lf 119307280507017) (lf 900814494413422636) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592311) (lf 8855256897381701435422) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 17180917883) (lf 14967038111) (lf 14967038111))) (node (node (lf 13355835527) (lf 3375425) (lf 9002983993249698086980) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 963886881576763476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 7896017206044386557996) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 9076428662987640897544) (lf 15369543845) (lf 15369543845))) (node (node (lf 81604190059559036492267526) (lf 3252619) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071961176664260750) (lf 7822230214356251344912) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192777) (lf 117659958689846) (lf 62128917192777) (lf 62128917192777)) (node (lf 1648379043718709294) (lf 135249326424076) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 99516339658901) (lf 711654507528044572) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651826838) (lf 116558433779736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 1153006726154289164) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 9445615752638705991700) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204359) (lf 3244303) (lf 135255903092846) (lf 1204359)) (node (lf 1269907) (lf 1008901984982138926) (lf 1269907) (lf 1269907)) (node (lf 11806492703664705601592) (lf 810742502201393196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709958062288) (lf 891803996086911014) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 110510650499207) (lf 3342663) (lf 9002983999846767853648) (lf 110510650499207)) (node (lf 101716168335525) (lf 16107724912) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 8855392013067104190508) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 107761266884616) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480967) (lf 774708755769425936) (lf 10671480967) (lf 10671480967)) (node (lf 3691405331) (lf 116557896908816) (lf 3691405331) (lf 3691405331)) (node (lf 16174948553) (lf 131954281152576) (lf 16174948553) (lf 16174948553)) (node (lf 8657969263) (lf 9445795892225754628108) (lf 8657969263) (lf 8657969263))) (node (node (lf 30238650343447) (lf 1080949679992627228) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526455) (lf 6420241642551826022428) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603545) (lf 1153006726288506894) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896665) (lf 7231862349700968775702) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 9445624768634053771300) (lf 4630618117)) (node (lf 122606218043535) (lf 12080144436) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940565910847266882) (lf 954862088324022324) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892581) (lf 972885282054144068) (lf 1892581) (lf 1892581))) (node (node (lf 7379454313395251101828) (lf 3440987) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 756691608480759824) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 105564793733166) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257833) (lf 7305793433487435923464) (lf 15638257833) (lf 15638257833))) (node (node (lf 114908697059469) (lf 1008885487811190800) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916265447589) (lf 963862689435271192) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610181) (lf 10402988040) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057856721) (lf 7231862345302922264590) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100615985488019) (lf 10940039198) (lf 100615985488019) (lf 100615985488019)) (node (lf 516123) (lf 8855247889082935050268) (lf 516123) (lf 516123)) (node (lf 14564384969) (lf 747682760361295894) (lf 14564384969) (lf 14564384969)) (node (lf 15638143161) (lf 118758262374436) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 9445705834526858215462) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 1008913531800387648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736550504384708614) (lf 1080980470076670036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 1098992668690514000) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3342697) (lf 95117487743115) (lf 95117487743115)) (node (lf 846771849111306380) (lf 6420241635954756255760) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15839297676) (lf 8855301945472603127860) (lf 15839297676) (lf 15839297676)) (node (lf 132507057873069) (lf 8560262102494514708488) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 810737553325326360) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 7822230218754297856024) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 698136016963354636) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 9445705821332718682126) (lf 2007157) (lf 2007157))) (node (node (lf 48929945346069) (lf 116561320149076) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575917) (lf 900812295054622750) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608356753915930) (lf 13153894427) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926084087873) (lf 118759604551736) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 134154378182736) (lf 155655)) (node (lf 119309428007049) (lf 1080958479508570156) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 7896071241543333707806) (lf 4228309023) (lf 4228309023)) (node (lf 70925010313297) (lf 891802896575283236) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 7305658333200028598407) (lf 3547567) (lf 9445804930211334963268) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 14227767363) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852101) (lf 7822239236948668891180) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 81372987424776) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365067) (lf 3449251) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583686701) (lf 8855256889685120040976) (lf 7583686701) (lf 7583686701)) (node (lf 1513271052884049936) (lf 8265042170506912530496) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16175194343) (lf 8560027917512914272268) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136316053) (lf 774708756574732316) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 7084261378811794538524) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 738675560569667598) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798700558169410289718) (lf 9445705824631253565460) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1335435) (lf 3277077) (lf 140753998184566) (lf 1335435)) (node (lf 10478164998020038606860) (lf 1080971124630487086) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140750441922748) (lf 1080958479844114476) (lf 140750441922748) (lf 140750441922748)) (node (lf 843877) (lf 1071947981182058534) (lf 843877) (lf 843877))) (node (node (lf 84122371432581) (lf 3391829) (lf 9445831958406169002064) (lf 84122371432581)) (node (lf 128105521160359) (lf 6420151563962208682000) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614601) (lf 8855446056262632734764) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 134149546344456) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 810737552788455440) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 7379400274593406222360) (lf 12282388627) (lf 12282388627)) (node (lf 132505178546321) (lf 117661166649416) (lf 132505178546321) (lf 132505178546321)) (node (lf 8657969261) (lf 6051207674188580175886) (lf 8657969261) (lf 8657969261))) (node (node (lf 47830836371475) (lf 92369916772382) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703145) (lf 7379472334386467536924) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287332425) (lf 747682760227078164) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249001657) (lf 9076536757075279380502) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 9002983975657512042532) (lf 9463472261)) (node (lf 999903581552459918) (lf 878307492667850806) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940565910645915652) (lf 963870387090407478) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990887) (lf 1107993270875504708) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 7379409277394614468624) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 7896161322331974303790) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145129) (lf 8707745983091911983112) (lf 16175145129) (lf 16175145129))) (node (node (lf 936828446616682632) (lf 1080971122617221136) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915996881045) (lf 6641602569237720039448) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632900) (lf 828747552714588168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587536) (lf 8781388847497343172622) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118208171532423) (lf 94569275613228) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 7822284264148849655836) (lf 1548467) (lf 1548467)) (node (lf 14564368585) (lf 936833944711200790) (lf 14564368585) (lf 14564368585)) (node (lf 1108019664322756792) (lf 134151425392676) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1543626759) (lf 3244337) (lf 9445669815625443835960) (lf 1543626759)) (node (lf 95119098552453) (lf 12886237248) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 14362673238) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 1071975468972752984) (lf 7852564549) (lf 7852564549))) (node (node (lf 11610988683) (lf 3309933) (lf 11610988683) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 7379472327789397770256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845521) (lf 8855337974269622157364) (lf 16040845521) (lf 16040845521)) (node (lf 16175177957) (lf 9445795890026731372552) (lf 16175177957) (lf 16175177957))) (node (node (lf 46731190542357) (lf 900809545872900120) (lf 46731190542357) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 7084369463003828371480) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098997070630109332) (lf 738675560435449868) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13724904574675183108148) (lf 91269397528596) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759285257) (lf 1376419) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 6715389548831227346974) (lf 4094009373) (lf 4094009373)) (node (lf 14899888282) (lf 13288562758) (lf 14899888282) (lf 14899888282)) (node (lf 17248952513) (lf 140749837434936) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 548883) (lf 3293449) (lf 134154915053656) (lf 548883)) (node (lf 7969822186296669536392) (lf 13087637548) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575583) (lf 8855337962174994251806) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976450695248) (lf 1062939682415673380) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 9739988966106397196292) (lf 3260741) (lf 9445669823322025230406) (lf 9739988966106397196292)) (node (lf 127004935774343) (lf 1080981571400237142) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933166948361) (lf 7379562415175108132908) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 7305577260705321746440) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956871) (lf 3383707) (lf 9731956871) (lf 9731956871)) (node (lf 4362444817) (lf 8855301925681393827856) (lf 4362444817) (lf 4362444817)) (node (lf 1712273) (lf 8265096213702441074752) (lf 1712273) (lf 1712273)) (node (lf 16040911023) (lf 7969876222341210996748) (lf 16040911023) (lf 16040911023))) (node (node (lf 6641530511650192507012) (lf 864780749122306076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405158271937331224) (lf 8855148809891132719132) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9076798002144061571270) (lf 891797947900542990) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 101165136543766) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 7305739405685070168100) (lf 7158066364012550996100)) (node (lf 103364630364300) (lf 819754099167117364) (lf 103364630364300) (lf 103364630364300)) (node (lf 565315) (lf 900815594260594734) (lf 565315) (lf 565315)) (node (lf 827427) (lf 882806692436803640) (lf 827427) (lf 827427))) (node (node (lf 110511187370117) (lf 3424599) (lf 9003074076237361938520) (lf 110511187370117)) (node (lf 128104447385737) (lf 8855121781696298680336) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013061) (lf 8855247898978539700270) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960349040712) (lf 7305649318299359805448) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1140973577) (lf 864770297789153296) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 86871619387416) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 123159664394326) (lf 14430150867) (lf 14430150867)) (node (lf 7584161873) (lf 108861181181966) (lf 7584161873) (lf 7584161873))) (node (node (lf 100615582834835) (lf 819744752982736926) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622761) (lf 94568469331996) (lf 12416622761) (lf 12416622761)) (node (lf 12691760790363645214744) (lf 936833944576983060) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248985305) (lf 9002983967960930648086) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 7969876236634862157862) (lf 10000375941)) (node (lf 352291) (lf 1080963977066709046) (lf 352291) (lf 352291)) (node (lf 15369674949) (lf 954868685393788992) (lf 15369674949) (lf 15369674949)) (node (lf 1925315) (lf 1044943975603830854) (lf 1925315) (lf 1925315))) (node (node (lf 765696608578928779) (lf 3539297) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 8633859947400709554314) (lf 810740301567524880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906513093) (lf 123156980039726) (lf 15906513093) (lf 15906513093)) (node (lf 16040960235) (lf 8560181037701221892104) (lf 16040960235) (lf 16040960235))) (node (node (lf 114358941221000) (lf 13087408144) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857885867424759972) (lf 7895981166252251250712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 972862740790706184) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1990771) (lf 7969822180245194080270) (lf 1990771) (lf 1990771))) (node (node (lf 7895918115861830975622) (lf 98967322124340) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564843) (lf 7822320292945868685340) (lf 1564843) (lf 1564843)) (node (lf 15101272217) (lf 1098963531296833558) (lf 15101272217) (lf 15101272217)) (node (lf 17248985325) (lf 114360350015526) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 7969885260326791331908) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 954873085252239432) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 7084333445201925619756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 1099005862830047336) (lf 16443580645) (lf 16443580645))) (node (node (lf 11611021453) (lf 3285391) (lf 11611021453) (lf 11611021453)) (node (lf 7449468967) (lf 6715398548333900709904) (lf 7449468967) (lf 7449468967)) (node (lf 14966907023) (lf 117659824472116) (lf 14966907023) (lf 14966907023)) (node (lf 16175177901) (lf 9445372553860781031436) (lf 16175177901) (lf 16175177901))) (node (node (lf 83418980840614172431630340) (lf 963877532842246168) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 7822284261949826400280) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 891797947766325260) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662517) (lf 114359142055956) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330428896601853558792) (lf 783720904101576748) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581245) (lf 94568603549726) (lf 1581245) (lf 1581245)) (node (lf 1826911) (lf 15570526312) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 127556503011396) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 135255500439656) (lf 1204357)) (node (lf 253979) (lf 900815587817930787) (lf 253979) (lf 253979)) (node (lf 864796144030826654) (lf 8855401012569777553438) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490649) (lf 1107975678689460260) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9740205143287027277830) (lf 3211591) (lf 9445831952908610863174) (lf 9740205143287027277830)) (node (lf 8486322024707362447522) (lf 15033172035) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874249) (lf 7822320301741961707564) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 82472499068936) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911371) (lf 734172510832263184) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369155862459154448) (lf 8265042144118633463824) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 16175079633) (lf 8855401031261475225664) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 9445669791436188024844) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230220957683957892) (lf 954870333855924252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107974297) (lf 900812294920405020) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061472918) (lf 1062934733740933134) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805189939383) (lf 135249997512726) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 7969876235535350530084) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 954862087988478004) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 11678318638) (lf 1614019) (lf 1614019)) (node (lf 843811) (lf 1071957876786708536) (lf 843811) (lf 843811))) (node (node (lf 110512261177481) (lf 3277145) (lf 9445831962804215513176) (lf 110512261177481)) (node (lf 1044928033423917192) (lf 7379400270195359711248) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502109321) (lf 100067235512366) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621357445551800392) (lf 9445480638052814864392) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 44531361882121) (lf 954852740864573456) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864341) (lf 819747501359153176) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 698134917183275016) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 135249460641806) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118208171548823) (lf 954852741804097566) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526425) (lf 95667980976156) (lf 12953526425) (lf 12953526425)) (node (lf 119311441764553) (lf 1153006726691160084) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443449529) (lf 101166076067876) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 8707836071577133973542) (lf 13221666949)) (node (lf 1466531) (lf 900827140743299136) (lf 1466531) (lf 1466531)) (node (lf 12027736550504451858498) (lf 1008916278968844360) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8929278100447367282850) (lf 1153030366660919366) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 80999653353768227677749252) (lf 3211625) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7315234853) (lf 963862688898400272) (lf 7315234853) (lf 7315234853)) (node (lf 15839396036) (lf 8264961099116549947444) (lf 15839396036) (lf 15839396036)) (node (lf 13429734148749317144620) (lf 9445624753240890982408) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10134659219) (lf 711652308504789016) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 6715398552731947221016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 1107970729612066824) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 9445669792535699652622) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551422750854) (lf 105564391891008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 116558702215196) (lf 1400987) (lf 1400987)) (node (lf 761939) (lf 11006861348) (lf 761939) (lf 761939)) (node (lf 17181868220) (lf 140748629475366) (lf 17181868220) (lf 17181868220)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 9445669822222513602628) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 13422362691) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 95669054717996) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1153052356893474926) (lf 15906676933) (lf 15906676933))) (node (node (lf 6346382602072256233604) (lf 3195253) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 8855220860888101011472) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855843971214) (lf 105565330604086) (lf 130855843971214) (lf 130855843971214)) (node (lf 1941677) (lf 9445408582657800060940) (lf 1941677) (lf 1941677))) (node (node (lf 99516339626131) (lf 10200834072) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 105563317338136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1062934733606715404) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443416757) (lf 134150351650836) (lf 16443416757) (lf 16443416757))) (node (node (lf 84122774184073) (lf 819749693805658147) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 7822230222052832739358) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 16509747227) (lf 15101321431) (lf 15101321431)) (node (lf 3219847) (lf 114362497499206) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 140750776959046) (lf 155653)) (node (lf 101715094446217) (lf 900827139401121836) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592303) (lf 100066161770526) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 747687708499165220) (lf 1826975) (lf 1826975))) (node (node (lf 11208417415) (lf 3408193) (lf 9445705851019532632132) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 1008922877850550356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745223) (lf 8855247897879028072492) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 9445363544462503018504) (lf 1892455) (lf 1892455))) (node (node (lf 9961448974183116652550) (lf 3277175) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071961176664227982) (lf 8855247882485865283600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750363153) (lf 131953610063926) (lf 53331750363153) (lf 53331750363153)) (node (lf 1648379043718676526) (lf 140746884644876) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 117108525703317) (lf 878288799225069596) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 117657945423896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 698139315632504846) (lf 122610110881991) (lf 122610110881991)) (node (lf 1684411689229664342) (lf 9445624759837960749076) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 1335431) (lf 3293455) (lf 140753461313646) (lf 1335431)) (node (lf 1269899) (lf 1080959575597105187) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 864785697729937452) (lf 106115624304824) (lf 106115624304824)) (node (lf 140752589668568) (lf 936839992360697894) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 92919001325703) (lf 3178833) (lf 9076770976141740277840) (lf 92919001325703)) (node (lf 92919941079177) (lf 5756068777307456864272) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 116559775957036) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 108860778528776) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 774698305241579536) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 117657408552976) (lf 12282405043) (lf 12282405043)) (node (lf 14027399313) (lf 116561655005256) (lf 14027399313) (lf 14027399313)) (node (lf 7584211025) (lf 9445831921022773657612) (lf 7584211025) (lf 7584211025))) (node (node (lf 47830836387863) (lf 10940022812) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107875993) (lf 6641602571436743295004) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287348809) (lf 698140415546802196) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896633) (lf 8560027923010472411158) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 8560262117887677497380) (lf 2483200005)) (node (lf 855771350710796430) (lf 13087703092) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953868501719538221060) (lf 1080962877890625588) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925349) (lf 1044942876092203076) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793297612932) (lf 3539291) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3154485291) (lf 6346391609265000529936) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 7896107279136445759534) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241481) (lf 7674728314962298044424) (lf 15638241481) (lf 15638241481))) (node (node (lf 114908697059465) (lf 1008913528579162128) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973625493) (lf 1008898685709058072) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 9127813128) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419314385) (lf 7305649321597894688782) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 118208171532435) (lf 10603749406) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007679) (lf 98966515908636) (lf 1007679) (lf 1007679)) (node (lf 119311441666201) (lf 828747553654112278) (lf 119311441666201) (lf 119311441666201)) (node (lf 1153056760913527000) (lf 127554355527716) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1543577607) (lf 3162411) (lf 7969876246530466807864) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 1080969474624847936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14430052551) (lf 14228455508) (lf 14430052551) (lf 14430052551)) (node (lf 7852630117) (lf 1107999867945271376) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731940491) (lf 3195245) (lf 9731940491) (lf 9731940491)) (node (lf 1062952877763674276) (lf 6641602564839673528336) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14966988999) (lf 105565196386356) (lf 14966988999) (lf 14966988999)) (node (lf 1941739) (lf 8707836055084459556872) (lf 1941739) (lf 1941739))) (node (node (lf 15944596496403) (lf 819744752580083736) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424767508519) (lf 8264952076524132401176) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 698139315498287116) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675403390463279188) (lf 9445831922122285285390) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 31337759301641) (lf 123158389915744) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575901) (lf 1080956280149770270) (lf 4362575901) (lf 4362575901)) (node (lf 1827027) (lf 13154607172) (lf 1827027) (lf 1827027)) (node (lf 2105585) (lf 127555697705016) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 135253889826896) (lf 548871)) (node (lf 828746454143238280) (lf 1080971124496269356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 8855301933377975222302) (lf 4228243487) (lf 4228243487)) (node (lf 70925010280529) (lf 972867689868099620) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 1122313) (lf 3178821) (lf 9445831951809099235396) (lf 1122313)) (node (lf 127005338443943) (lf 14228676692) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874309) (lf 7896026213243641315372) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 6051198663690790535176) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387275) (lf 3187075) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362461201) (lf 100065222246416) (lf 4362461201) (lf 4362461201)) (node (lf 1712329) (lf 8855337980866691924032) (lf 1712329) (lf 1712329)) (node (lf 132507192058031) (lf 9445471633052583362572) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626117) (lf 783715955829489692) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558553) (lf 7379409283991684235292) (lf 35737953558553) (lf 35737953558553)) (node (lf 118211661586583) (lf 747682759824424974) (lf 118211661586583) (lf 118211661586583)) (node (lf 1684411688424226870) (lf 9445831925420820168724) (lf 1684411688424226870) (lf 1684411688424226870)))) (node (node (node (lf 1597579) (lf 3162391) (lf 7231871364596804927524) (lf 1597579)) (node (lf 103914386137229) (lf 11678277678) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922744) (lf 11544100908) (lf 140750441922744) (lf 140750441922744)) (node (lf 876645) (lf 1098969578946330662) (lf 876645) (lf 876645))) (node (node (lf 92918464454789) (lf 3424597) (lf 8707908156658962727000) (lf 92918464454789)) (node (lf 128104447402121) (lf 6641512492847125954576) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 123156845821996) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 135249057988616) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 819744752043212816) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 85772107743256) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353681) (lf 131954818023496) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194641) (lf 9445408583757311688718) (lf 7584194641) (lf 7584194641))) (node (node (lf 47832447049751) (lf 92369580482590) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703129) (lf 7822194192156302082076) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287332377) (lf 828747553519894548) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577798361) (lf 9445615753738217619478) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 9076770951952484466724) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 900819991971561526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14295834821) (lf 1080963977402253366) (lf 14295834821) (lf 14295834821)) (node (lf 1892547) (lf 1153029267149291588) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 86871082516496) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 116559910174766) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638012073) (lf 9445615746041636225032) (lf 15638012073) (lf 15638012073))) (node (node (lf 936828446616682632) (lf 9663963152) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702859460757) (lf 6715389545532692463640) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762089264516544363790356) (lf 882790748243132424) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011731837136) (lf 9002749776382260445198) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 118209782210711) (lf 107213927809068) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 7896071240443822080028) (lf 1548459) (lf 1548459)) (node (lf 119311307448473) (lf 972862741730230294) (lf 119311307448473) (lf 119311307448473)) (node (lf 1153056760108089528) (lf 135250937036836) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 8707836081472738623544) (lf 2617368583)) (node (lf 125905692598437) (lf 12885450816) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503909063) (lf 15033761888) (lf 15503909063) (lf 15503909063)) (node (lf 7852564517) (lf 1108004265991782488) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743109) (lf 3342701) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763625100) (lf 7822194185559232315408) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966988943) (lf 109963242962996) (lf 14966988943) (lf 14966988943)) (node (lf 132507057823917) (lf 9445804897225986129928) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801155093) (lf 900827138058944536) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 7896026202248525037592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 747682759690207244) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1675403389523623988) (lf 101165002326036) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 48929945329673) (lf 1376323) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559221) (lf 7084324430306089467934) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 13959913552) (lf 6510321749) (lf 6510321749)) (node (lf 17248821441) (lf 108864805060676) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 135254426697816) (lf 77978150488493595035746308)) (node (lf 972878684850667656) (lf 819750800632234030) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292335) (lf 109961766567966) (lf 12819292335) (lf 12819292335)) (node (lf 12987084341976450662480) (lf 1062939680268189732) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 79791760533807327459983364) (lf 3293509) (lf 9445705852119044259910) (lf 79791760533807327459983364)) (node (lf 100617059360903) (lf 14362001475) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 8265006130714777223212) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 8559955857719852957704) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938927759) (lf 13087604771) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583834157) (lf 105562780467216) (lf 7583834157) (lf 7583834157)) (node (lf 15101206729) (lf 8855392024062220468288) (lf 15101206729) (lf 15101206729)) (node (lf 1080995317913796782) (lf 7969885229540465754124) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822122132367603810436) (lf 900809546141335580) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405158271937314840) (lf 86871887822876) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 8191327264458147414166) (lf 936833944174329870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 108861718052886) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1089541) (lf 3424537) (lf 7969822192339821985828) (lf 1089541)) (node (lf 846763051944411276) (lf 864790095440904244) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 581699) (lf 954858789789138990) (lf 581699) (lf 581699)) (node (lf 876647) (lf 891813891691561016) (lf 876647) (lf 876647))) (node (node (lf 110512261111941) (lf 3539287) (lf 9445795934007196483672) (lf 110512261111941)) (node (lf 128105521160329) (lf 83572547584016) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 98967723868206) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551800420) (lf 7969732104954111623176) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 44531361898505) (lf 878307490117713936) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579221) (lf 774711505085366296) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 131955757547606) (lf 16309199059) (lf 16309199059)) (node (lf 8657969233) (lf 114358739402766) (lf 8657969233) (lf 8657969233))) (node (node (lf 118207768879251) (lf 819741998096760862) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 7084333436405832597532) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210438467608) (lf 972862741596012564) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248985273) (lf 9445705825730765193238) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 9445615762534310641702) (lf 11074117765)) (node (lf 1351843) (lf 12215148598) (lf 1351843) (lf 1351843)) (node (lf 14295801989) (lf 1080969474960392256) (lf 14295801989) (lf 14295801989)) (node (lf 1925283) (lf 1071965573368102982) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 864783497096069136) (lf 1417261) (lf 1417261)) (node (lf 14027366541) (lf 131953073193006) (lf 14027366541) (lf 14027366541)) (node (lf 130857723322538) (lf 8707754990291166740488) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 1204243) (lf 734172511369134104) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 8855211858086892765208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 1044920334828765192) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986913395) (lf 7969876223440722624526) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900690) (lf 100066832859171) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564827) (lf 8855337961075482624028) (lf 1564827) (lf 1564827)) (node (lf 14564270233) (lf 1107970730551590934) (lf 14564270233) (lf 14564270233)) (node (lf 17248919741) (lf 118758396592166) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 4765048839) (lf 3178809) (lf 9445624786226239815748) (lf 4765048839)) (node (lf 8412526040113757855906) (lf 963880284506996808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 7379481350381815316524) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1108013062084804712) (lf 15638241477) (lf 15638241477))) (node (node (lf 10537246853) (lf 3309935) (lf 10537246853) (lf 10537246853)) (node (lf 7449468943) (lf 7084333429808762830864) (lf 7449468943) (lf 7449468943)) (node (lf 16040648847) (lf 131953475846196) (lf 16040648847) (lf 16040648847)) (node (lf 1941733) (lf 81373255860236) (lf 1941733) (lf 1941733))) (node (node (lf 86321931657363) (lf 1008913529116033048) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 7896071238244798824472) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 936833944040112140) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007269) (lf 118757188632596) (lf 2007269) (lf 2007269))) (node (node (lf 10330573011789929414664) (lf 878297596391964716) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685058221) (lf 8855220868584682405918) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 15838961772) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 134153572876356) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 140753058660456) (lf 1335429)) (node (lf 221203) (lf 900815593925050414) (lf 221203) (lf 221203)) (node (lf 1581121) (lf 117658348077086) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 1153011674963247140) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9740205143287027277828) (lf 3227975) (lf 8560262142076933308496) (lf 9740205143287027277828)) (node (lf 8486285992611741450374) (lf 15033983072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745161) (lf 8855337969871575646252) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 9445408580458776805384) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480971) (lf 711647910458277904) (lf 10671480971) (lf 10671480971)) (node (lf 1369155863667130384) (lf 8855337954478412857360) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 15101206673) (lf 117660629778496) (lf 15101206673) (lf 15101206673)) (node (lf 7584211053) (lf 8707836057283482812428) (lf 7584211053) (lf 7584211053))) (node (node (lf 7822230220957885309060) (lf 963856087936163868) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639157) (lf 954855490448949276) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 1071941932995690510) (lf 1777753) (lf 1777753)) (node (lf 1112522164304265398) (lf 140747555733526) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 9445615761434799013924) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 1080962877555081268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 819754099502661684) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 1107986673805738040) (lf 942187) (lf 942187))) (node (node (lf 110512261243017) (lf 3293529) (lf 9445831973799331790956) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 7822122127965194256400) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 7379562416274619760686) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551784008) (lf 7231952413996934955016) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 5435957261) (lf 954870333050617872) (lf 5435957261) (lf 5435957261)) (node (lf 64324987297813) (lf 864783497632940056) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 698136016694919176) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363561) (lf 140747018862606) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615582834823) (lf 954849988058832926) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416524441) (lf 7379508363183486566428) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 10403102742) (lf 14564384981) (lf 14564384981)) (node (lf 17248887001) (lf 107763145932836) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 13221798021) (lf 3227943) (lf 8781623047872106397734) (lf 13221798021)) (node (lf 1351717) (lf 954868685058244672) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 13423149128) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 972891879123910736) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887580933094851559428) (lf 3228009) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7315234829) (lf 1008898685172187152) (lf 7315234829) (lf 7315234829)) (node (lf 13960249484) (lf 8855256909476329340980) (lf 13960249484) (lf 13960249484)) (node (lf 1639371844329750572) (lf 7969930263337716285448) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 14161191059) (lf 107213659242520) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 7379481339386699038744) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 1152996279987691528) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 8707836058382994440206) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 107215269986368) (lf 1253401) (lf 1253401)) (node (lf 855787295240175770) (lf 117658213859356) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007709) (lf 11141341222) (lf 1007709) (lf 1007709)) (node (lf 17181802684) (lf 107764488110136) (lf 17181802684) (lf 17181802684)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 8560262135479863541828) (lf 13355786375)) (node (lf 1368103) (lf 13423370312) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 7084360466799689891884) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1153055655428358260) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3228021) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 95667175669776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130856783577230) (lf 7896107283534492270646) (lf 130856783577230) (lf 130856783577230)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 10939990040) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 7822320290746845429784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1071941932861472780) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547861) (lf 135249863294996) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094462613) (lf 819749701120606252) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548461) (lf 7896017198347805163550) (lf 1548461) (lf 1548461)) (node (lf 1843423) (lf 16510050422) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 118760544075846) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 118761215164496) (lf 548869)) (node (lf 119307280490633) (lf 954857689941966892) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 7379562407478526738462) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 828752501791981604) (lf 1843297) (lf 1843297))) (node (node (lf 13355901063) (lf 3506497) (lf 9003056050843736145988) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 1080980466318344259) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 98967589650476) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 78074452492296) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448981879765196810) (lf 3309943) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4362461229) (lf 98965710602256) (lf 4362461229) (lf 4362461229)) (node (lf 62127843385361) (lf 7822320312737077985344) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194347) (lf 7231862344203410636812) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516071190661) (lf 92369916755996) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 131951596797976) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 698140415144149006) (lf 135804250415303) (lf 135804250415303)) (node (lf 1684411689229664310) (lf 9445669795834234535956) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 1597575) (lf 3490067) (lf 135256305746036) (lf 1597575)) (node (lf 1286173) (lf 1080959579020197934) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 900814494748966956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668560) (lf 972868789379727398) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110511187370119) (lf 3211601) (lf 9445705857616602398800) (lf 110511187370119)) (node (lf 128104447402149) (lf 756688309945827344) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311039013063) (lf 8855401020266358947884) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911015) (lf 114358336749576) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745353871) (lf 783715955024183312) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 123154966773776) (lf 12148170899) (lf 12148170899)) (node (lf 16174948497) (lf 8265105225299742343240) (lf 16174948497) (lf 16174948497)) (node (lf 62129722695761) (lf 6051198666989325418510) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47832447000599) (lf 10469531676) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639145) (lf 6715389547731715719196) (lf 12416639145) (lf 12416639145)) (node (lf 53332287348761) (lf 10403086356) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249001705) (lf 8781388851895389683734) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 8707836070477622345764) (lf 4630683653)) (node (lf 999886538786652302) (lf 864791194952532022) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940559313576148996) (lf 12080971828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876163) (lf 1071964473856475204) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399558) (lf 3318163) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884478223274941366282) (lf 6420178585559972954128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769540) (lf 8855337970971087274030) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241449) (lf 7969876220142187741192) (lf 15638241449) (lf 15638241449))) (node (node (lf 114908697043081) (lf 1080943082922598416) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025317) (lf 1080956279747117080) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 738675560167014408) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445818464107210014928) (lf 7969732108252646506510) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118209782145171) (lf 13087522846) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558540946620442) (lf 7084369465202851627036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564384921) (lf 882790749182656534) (lf 14564384921) (lf 14564384921)) (node (lf 1153056760913526968) (lf 129753378816036) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 9445615772429915291704) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 1080969471201927232) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 1008923975550238806) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 1153035864219058256) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 3244397) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062944631225090188) (lf 6715389541134645952528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730823) (lf 7822320306140008218676) (lf 16040730823) (lf 16040730823)) (node (lf 15906726061) (lf 8781623031379431981064) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004465171) (lf 864780748853870616) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508503) (lf 8855247886883911794712) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098997070630109380) (lf 698140415009931276) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1675403390463279156) (lf 82473304375316) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 48929945346057) (lf 131952670957680) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074925) (lf 11275583518) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 13154345028) (lf 1826971) (lf 1826971)) (node (lf 2105569) (lf 134152767569976) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 140751448047696) (lf 155659)) (node (lf 972861642219094152) (lf 11544059948) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575607) (lf 105563719991326) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 972867687720615972) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 40133315338247) (lf 3195205) (lf 7969930297422576746566) (lf 40133315338247)) (node (lf 100616656707719) (lf 1008923977362178134) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 8855256905078282829868) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 6789068426640514777096) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 7583834159) (lf 7379562399781945344016) (lf 7583834159) (lf 7583834159)) (node (lf 1843409) (lf 109964048269376) (lf 1843409) (lf 1843409)) (node (lf 16175194287) (lf 9445480640251838119948) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670533) (lf 810737553593761820) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542169) (lf 7822131141761518780444) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804653068487) (lf 828747553117241358) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798700558169410289718) (lf 90170020102166) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1335443) (lf 3277079) (lf 7969741127546529169444) (lf 1335443)) (node (lf 86321998758028) (lf 11677491246) (lf 86321998758028) (lf 86321998758028)) (node (lf 140750441906360) (lf 819750800967778350) (lf 140750441906360) (lf 140750441906360)) (node (lf 942181) (lf 1107976778201088038) (lf 942181) (lf 942181))) (node (node (lf 110510650499205) (lf 3539285) (lf 8781695132953935151192) (lf 110510650499205)) (node (lf 101716168319113) (lf 7379382255796850196496) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125705) (lf 131952938975276) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266164902) (lf 140746616209416) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973581) (lf 819734301515366416) (lf 1140973581) (lf 1140973581)) (node (lf 16308920467) (lf 7379409281792660979736) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 117661971955796) (lf 1728595) (lf 1728595)) (node (lf 70926084153425) (lf 90169483231246) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 84023517546404981246148614) (lf 774708756708950046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526453) (lf 7895981168451274506268) (lf 12953526453) (lf 12953526453)) (node (lf 48933972287513) (lf 882790749048438804) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577798329) (lf 9445624760937472376854) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 9445705833427346587684) (lf 11074084997)) (node (lf 303139) (lf 954863182198366262) (lf 303139) (lf 303139)) (node (lf 15369576645) (lf 12215189558) (lf 15369576645) (lf 15369576645)) (node (lf 1892515) (lf 936857584546742342) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 774711504548495376) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769480) (lf 8855401021365870575662) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 7674737322161552801800) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114358941237388) (lf 10939924496) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702322458773) (lf 7084324427007554584600) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 891797947497889800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731804368) (lf 9076536752677232869390) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 118209782145159) (lf 95668787241006) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 8855301932278463594524) (lf 1548443) (lf 1548443)) (node (lf 14564368537) (lf 1044920335768289302) (lf 14564368537) (lf 14564368537)) (node (lf 1153055660596461752) (lf 140748495257636) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 8781623057767711047736) (lf 4764852231)) (node (lf 99517145063557) (lf 13087801408) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430036103) (lf 16107503728) (lf 14430036103) (lf 14430036103)) (node (lf 6778560549) (lf 1153040262265569368) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940485) (lf 3162479) (lf 9731940485) (lf 9731940485)) (node (lf 1433647) (lf 8855211853688846254096) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 116560312827956) (lf 16040730767) (lf 16040730767)) (node (lf 1974509) (lf 9445831918823750402056) (lf 1974509) (lf 1974509))) (node (node (lf 29139004465157) (lf 954852741401444376) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730988573316399126) (lf 100065759117336) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098997070629994644) (lf 828747552983023628) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007283) (lf 107762072190996) (lf 2007283) (lf 2007283))) (node (node (lf 48932092846101) (lf 1597608) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559213) (lf 7895981169550786134046) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 14496784472) (lf 6510321693) (lf 6510321693)) (node (lf 17248952545) (lf 114362363281476) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 140751984918616) (lf 1106053)) (node (lf 972878684850651272) (lf 864786796906020910) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819292319) (lf 8855392005370522796062) (lf 12819292319) (lf 12819292319)) (node (lf 12987084341976316444752) (lf 1071946881670430756) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 9740205138888510980100) (lf 3342661) (lf 9445795924111591833670) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 14362894422) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333810761) (lf 8855301941074556616748) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 9002677715489687502856) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671497359) (lf 734170311808974864) (lf 10671497359) (lf 10671497359)) (node (lf 7583670289) (lf 7822320286348798918672) (lf 7583670289) (lf 7583670289)) (node (lf 16174948553) (lf 116561118134336) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 9445624755439914237964) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957885309074) (lf 900827138327379996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719541) (lf 774711505353801756) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 972862741193359374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 114359276273686) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3522841) (lf 8560118002699601379364) (lf 872488965)) (node (lf 1302559) (lf 900818892459933748) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 963865989043896366) (lf 614467) (lf 614467)) (node (lf 942183) (lf 936849887965347896) (lf 942183) (lf 942183))) (node (node (lf 92919001391241) (lf 3178841) (lf 9076870059731589120088) (lf 92919001391241)) (node (lf 828755251310133384) (lf 756690508969115664) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455598217) (lf 7379517380278345973806) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960349040712) (lf 9445471630853560107016) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5435957263) (lf 900809545336029200) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 783718704340123672) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 131956428636256) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 118756785979406) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87421443301511) (lf 864777994370547742) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288604825) (lf 7379481341585722294300) (lf 106115288604825) (lf 106115288604825)) (node (lf 12691792317210304249880) (lf 1044920335634071572) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443580633) (lf 9445831926520331796502) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 9445624769733565399078) (lf 13221601413)) (node (lf 1368227) (lf 13087719478) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 12886278208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1098987171132375110) (lf 1990851) (lf 1990851))) (node (node (lf 24740957888523) (lf 3342691) (lf 24740957888523) (lf 24740957888523)) (node (lf 3020251149) (lf 900812294115098640) (lf 3020251149) (lf 3020251149)) (node (lf 15906513037) (lf 7379517383576880857140) (lf 15906513037) (lf 15906513037)) (node (lf 1941613) (lf 9002902895471056437256) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 702645109250031640) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 94568200896536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 1071941932593037320) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896691) (lf 9445615749340171108366) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 100066833752118) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 109961632350236) (lf 1466539) (lf 1466539)) (node (lf 8265118743802991411352) (lf 1153006726825377814) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 17181868268) (lf 130853024677926) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 7969930296323065118788) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 1080973869248479299) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453701) (lf 7895990184446622285868) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 1099009161364930670) (lf 15638241445) (lf 15638241445))) (node (node (lf 11610988677) (lf 3342703) (lf 11610988677) (lf 11610988677)) (node (lf 61026049777679) (lf 7379481334988652527632) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783577286) (lf 7822284278442500816950) (lf 130856783577286) (lf 130856783577286)) (node (lf 15906676909) (lf 9445399575458545303564) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190675) (lf 1080953530968047640) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642742935) (lf 8265006119719660945432) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 972862741059141644) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007253) (lf 127553281785876) (lf 2007253) (lf 2007253))) (node (node (lf 10330573028832560988180) (lf 810742494416699427) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685058205) (lf 95668115193886) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 15973179502) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 135253084520516) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 135255768875116) (lf 1597573)) (node (lf 1286299) (lf 900815587818102830) (lf 1286299) (lf 1286299)) (node (lf 4362575929) (lf 131951999451166) (lf 4362575929) (lf 4362575929)) (node (lf 141302345441489) (lf 828753601303609382) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 84122371432583) (lf 3260743) (lf 8707836094666878156880) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 16107462768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614661) (lf 109962706092076) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 90169080578056) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222795) (lf 92369916657680) (lf 11745222795) (lf 11745222795)) (node (lf 1369155863667114000) (lf 109960827043856) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 16174948497) (lf 8855446067257749012544) (lf 16174948497) (lf 16174948497)) (node (lf 62129856913489) (lf 8781623033578455236620) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 963877533110681628) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 1080956280015552540) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287348821) (lf 1098963530759962638) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249001717) (lf 6125057705276382412822) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 7969885242734605287460) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 1080962874132160564) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 864790095776448564) (lf 1728707) (lf 1728707)) (node (lf 942147) (lf 891820488761327684) (lf 942147) (lf 942147))) (node (node (lf 6198790635083801870468) (lf 3359067) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044936279962468488) (lf 8855139796094808195088) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668971721) (lf 7896071250339426730030) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145191) (lf 7305739390291907379208) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435957257) (lf 963877532305375248) (lf 5435957257) (lf 5435957257)) (node (lf 93091568025198314593337364) (lf 900812294651969560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 698139315229851656) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074449) (lf 6125057700878335901710) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118207768879239) (lf 1080953531370700830) (lf 118207768879239) (lf 118207768879239)) (node (lf 499739) (lf 7822230220953321111580) (lf 499739) (lf 499739)) (node (lf 119311441764505) (lf 10067337238) (lf 119311441764505) (lf 119311441764505)) (node (lf 17248886969) (lf 108862657576996) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 7231862348606289805445) (lf 3260711) (lf 9002983976757023670310) (lf 7231862348606289805445)) (node (lf 10773132750418740527108) (lf 954868679756505152) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736542807803314182) (lf 963886879764824148) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 1044949473161969744) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887652990688889487364) (lf 3260777) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 1080956279210246160) (lf 59926403915789) (lf 59926403915789)) (node (lf 129756332327052) (lf 100067638165556) (lf 129756332327052) (lf 129756332327052)) (node (lf 1639371844329701420) (lf 8560226073697495678984) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 14161207443) (lf 774708756306296856) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 95667712540696) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 1153006725885853704) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880243) (lf 8781623034677966864398) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 109962438402120) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 131951865233436) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 12349300792) (lf 778323) (lf 778323)) (node (lf 16376496316) (lf 108863999754296) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 8707836088069808390212) (lf 10134610055)) (node (lf 10846928735012479320070) (lf 963886879429279828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852103) (lf 7379508371979579588652) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 1153056754939986038) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 3277173) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664260774) (lf 7084360451406527102992) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783495310) (lf 109963377180726) (lf 130856783495310) (lf 130856783495310)) (node (lf 1648379043718709350) (lf 114358605185036) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 117110136283283) (lf 10201096216) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 7896107267041817853976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 1098963530625744908) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547829) (lf 140747421515796) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307280507029) (lf 864785690750451747) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548445) (lf 98966650126366) (lf 1548445) (lf 1548445)) (node (lf 15101321375) (lf 16509788278) (lf 15101321375) (lf 15101321375)) (node (lf 3260675) (lf 127556637229126) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p34646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10d41b491ef242e481690288a0a28710f434e84ad228548c6348845ea45f01a422f522d80d24832915c62b230d48a625186cea44f2204484429f84ae0a7a912c6d50cb5488e44d91aaa35f00140d7409d8d2e46ba04dc09b00020272910c373053d44ce0fe9132a42b10ec90a521f8d32461a90ec83b1089464e8c9888e8f1b08b40cd47898f1a18dc3c4521b807a45f290ac05b2429486634a9186a42f094434c8284a2931a848a4431d8e56108418e52158972115a8cfc25103ca0d8c8cf809aa4270bc41415211902a483e44088a32355483621a86950aea1182905c3330721482647086b891c7238c431515d86c60cec8ae91dca40f005c013867f0abe115a902c8c710c1480645092010d6519463288714a40747fc35c5201918e23828ffd17511b147f61798282a2fb10cc33585430891166e21e84a522f916662cc85e50b3547ee2df91f98a66165a8fbc7570cfe196a8fac545089147ce33f855f22fd435621d90d4a3e30da48ee48e39102238c35a4f09807600dc78451ef8d2a15ec23051eda3aa01a447091eb8132204e4638812a3d3080c03c80c487071aa403e847287030e041e88382a2c7093c8b151dd84a247728f3c25106ca0a148c586baa3cb2174411c9031045478e2c48472a3c3006c00b81d0a3bf0944141919d013147763468071050920be0d7885f11e620ba881c2b5098a031a1adc51d22cd0d5e1ad83cb06ad3aae04491028a3706142b541d98a3617f431341d583b2008c0ea4e9f9d163aac19e8e9ea3b7476c7ba8fe303c23e628edd1db1eda07a47b351db83de078c7c951d982b6064a8ebc02901d243628eac68b0d71474e341827aa3a315742f551cf8da61c528e6c0cf01f5047608e80328543105c20c82a0a2bf0ce48af51cb882a0dea32cc659006547260ad81d2a38f190c3228714a38b428484e8719213d470e44088e28fef1a3403a86b90fee2362131c24f00820b7c13151c182b606628dfc0cf025146f630085eaa1cf088487385ea82fb05f486151bb8d560a828dcc3b901910926302824890e7242c439424b8832092a8dbc54716c508ce10f8232a36b0ee421251b38bfe188a8d8c5350ec123ee48788fa859709641658032a30f01a48c351af86ca0a128d6c80b0fef1fdc44c845ea3571a6422fc43508bd46a621a807508c1469e42988ff91e623fa8d2c32507b9468e1e783db05c5468612b86a70cb5467e142919da1a2202a8cdc3cf0bd5466615486a700f60a72741c13d027e3a0a8cbc55722fd465604b884f909e464e487880ca3232374435c90310d5463e35b918d8506462e86888d8a31324344335187886a117c8c2c09723072264486880aa30301dc27c48ad921622b28bfc43b097645f602884568ebb196c3ae85eaa2f70f9421144478866111a8bcc43508b545de4269175921a22628b9c00901bd45c61278262a2df01e4060516d80ee01f427c516b886619842468446a2d3206c42851678bfa188a8b2c7590bd5458e19b8663008a09928b0c66109221ae28afc25100e20d8c141915d872221644868874a2b70b240688128a2b31e043ed515782b606528aac44d09b9454e10d840b034608f28a8c8cf11a2221a8a7c221049145363bb87de8b031604217c807108d06763ed87dd0eae19e432d4197832e006c0ce442d84aa013c3408347055e09e2064c42f079210b2063c0c9002e031a3fdc80d0ff300543fd87f8906b242c41a514b8cee0a9c367514984ae0dc4155829ea28f1c8434386baa28b198c1315125887a44928a1c58708e545062ad85eaa27f0cb41ee513d8ef61f2a89dc43d09521a7c2395139864a0df289bc05b033144d689388769177243446c4801900222ec2d9513382b6075a43cc8f310f144be21d912ea26310ec12a805d006544be2868456a25b44a435c4829921e20a2477c90d11dd44ae6ce85eaa253449c46d4895918e2252893c90f109d44962c484a708e5448e2a28b7c90af01641a78198900b201442b40d3844a034a890c8f31175445e27484e70605202642586131012234a421d1171085447e355829ea23b095c150511b82b6074288cc3fb0461445e48988c8a22b063c0be8032a22705e40c480328497181411081270495444612b86ad0541443e37d84e2a21b224440dc9031035442e1f9842aa213175430a5101843e4402883c173112620ae479882a91cf240c4735105921e223a881c6ad053d22c648988b0916720ec4654807900e22ca879c21f21e544061f88232a1ff22544638854a1fb16cc87dc88f121e22e287cc86f121620f287bc3b90d9a1f3287ac88f121e236a879c3ff046543c61f78424875b0eb41f650ef81ea08ca876c25904b60f72875c2c905d1436e86d8b1d06263272874c3fd0df61f7a432c8851077244441d42c78fee219416350e782be0922436c91110d9439621f85eaa1c724e449b8032a1c30c8419f50df864a0b241fa83dca1bb058c0fb50db862a0c64575418387ee060c86150d9846608bc1fb8198a1af062c10b50d58cfe115a869c84d21a3243442c488990122222867c15b00654336110824aa19714cc2b550c99106431e48988429093234442443ab87560fb61f68424a18b087c07c83fb046508c610f81850461430e10f8230a18308642f783e50451185e10d85f7080e08f230ac0bd042d176630b85d90c2942fe36a83db0bd5) (ReplayFast.packedGroup 6 0x1a2c24b92af1f72117c91d917518b63f3446c860d12063f3c3cf8fcaa5733f1424b92b8863b01e418e92bf055a479c962434d869a159a963c54508894b167978fbf1f7249ae037926aa4d349a48d552bf863a3f0495f92c39e5e3f147df923f80de1a2c399923ea5831a2c39986bb11b245d422f917900de3d1c2ba8f4ea57f01e495cc47311aa47b43528f2f23ef3f147dc8fcd23ee3f2294fc15b23dd0c7603c92b9055a4a7c101831d01811b1e36387ad0f6e1d8432d52bd8bca13e295dc41506f90c768f3812b1f823cbc7dc814f1f7e01bc34c82f108ee0a0c7de885d0f7a13644358fcf063a3f1a95ccfc100f20e1c15c92b7a3da4ad67e284811f7d4a7e1c380791f824a7c959d1e725633f0c23f8fbea53f0ae48f6903e8db3239436c529381c200ca93bc7f3019149ce2ff90cca08304148f28282a07f410481f8481208949ae8d5869905e249a645188630505494e353829ca07340e481f8477207540e6245847f207148fe22f917511b21aea919c72d06762d9a902c82b002947de036918f8e3e463a8f7c1d303ae105c30290cca083125c23f9040a3db1ab423951e78d3e11ca8efc1e3247d463e34691e6a31b019c8ef5145891247b286cc21f21b1244e346918e92231974939490f8d1a4632486c68d2525242e25c926a905f01d4417490580ea4812481c48524ed23ce031927c91af1c7493448d180ce484a319c0710c65233e21d91f6918f01d491948c5886a47ba461c07524a523061279144845308641144239843608e211fc21b047d0986127826084cf093c133425f849e097a132c24f04c908ae10c822a888710cc221444588661112225c433089508f610d823c8477086c11d428784a20a1a13fc25104fd118621a846085070944141428184a20a02231c43508c5222e248929e9097222c42548419116210241bc88b106d056646881589103234446748039102200a40ac8811029228646388a0904b231c412481d918e2072437c90b10dd209e48888268fff24443ff487d922621f245fc8f3120922a648188a89033243c40c47f5921a1fd2320c8d70c81178e46285e290ff230c2f1487d917e178a413c8c10bc50f1e43f83c68fff21f41e34159904e056200ac7ff00291ff63fe80148feb1fd400a480390060052918c06f2461440e1059102a42f01d490b4383887a0e0a916c48724590a8612b82a0a3a709548e9519984ae4662131c66904c546ae03a91aaa1e310448785125810e44928a5c6a122950586111816085a70964169429d84ae0a7214dc257053508be10f822e846b087c11a427b84aa09ea13cc25504f109d612a827484ef095413b429984ae0a62239c43d08e50cc612d83308a7f10fc29f427384aa09ca123c221048d0936110824c848b0884122511f810a447a46ac6a911a945260429148a223022488852af80de01d479f52ad87ae0f4c1be445b8d1610d4901845aa557042c01952278922489a176c62d0e010a16346825125220a12173c2e7079a0bb2954c67f2282166a953c16304214a968be90fb0b6d47d624891f4a5471c0431686b4a5430334082529f808e47d294ec02901f522ee257843d0b0e0e0a42cc68b10b222ec8ea50df882a437a41fc83f078e234443f529b8666066244cc07b05524882431c88110c52166128843510b22264142846106ba15c40eb518d84a2451c179918ca31f09441798721231d4a668c586b6a52f014425d91e8a52b0cec59c5227808e458487a91f49063489c4185293813a4a468c586b8a23f095c1bc911ea51f181427b522184ae4882946c8cb11572444455528b866605ca8fac4330cc247d293fc43524fd11262198448a5130944142523d84a21a3491e5287825a025a8ddc08504ae0de48dd52858d16117a755c2571d554a0e01c81ed01314a0608f8032a4ff15dc23051fd84a247f2755c3711d5549f63469212a4f7198434387210d6d49e609c8096a4ef197c8ea52218d5648828e1c81523861ada93ad1c3102949ce39486b6a4cb464c04c4205840a4992938d19d012549be43186411102235a8f1c08723c515662ac85eaa4db13cc2f548d5887a021c2c884728d1f003c08240118d1e1b443c589011212243c44088d51062190400881ae91cb243c472526b80a219d48bf85cf0189207e486881e91e3240c478526985ba199c91c5189a3120c6a417c3690af620bc90b52638d3201d412882f324c5499e1039265809a0312931c6d105061c04930c863110223da90ac6752429497e0658104a4bb046406352158ac2485243dc91310f60f1a92dc15703c615140238172a42709449095259a48248c2902c5772409495e315845ea4ab205444088a308bb10d422e5205886a1a64902925386c6485a447c43303de223a928c6cd0181483e03a920f242d493e12b8eaaa49b171c108524b8f320e02483c1fb018922f619d8aac911f151402385b3117222f448788c7111e241c224862f0f1549263c9865aa47701d491d520fa41e218a923c7a7019149163cc859888af10ec22b5205a40a1182921c45f24830414411889ca447223c4878075244546268c48858a47f011c2a28157089206bc446882d921a20b2319c6330c5648f61b18284a4774834902809ca423484404c409d84a2027291cc6d10db548de1a48196849309248df51e38d3e10f425691e2a46b19343278032a467)) (q (ReplayFast.packedGroup 6 0x1bc12b84751f763d0c1c18fcd223e3d147c780b903d225d21c1cfbb0b3a342c0ee81e907064a7c7c74f4380f61a8414f835d08ea18347e787890f4e3f323c4c06f241a15d444f88bf0f1125d627d91670e2225d47a14f4589f6459c38889451e871b149244f4191ba02ac7de84bd1f893cfe1568fc49e57116427d4f2791ba3c9c7df48dd9f8202ac23a8733026e237435d489191220a1a793c0ab09623f1246ed2af11b93c2e209842a8d7b1af47974f078ef6159a35ecfb9015611d493586bc9a4f199c066804305ba037c88684468d7b3ee40558d2701563f0423a86bd1f892246448850a888b16dc87d84449a4f12c47df4d0ba41a15d46934cfd90764302662c65f0d65316e038923c982349f43998f0a8d7b49f439990d10d791c7e22f871f2401300646c890fa2ea46aa467c68b08be198490146738da6233a1c1cf691f7607bc7e140ab815601ec6628c5b070602ac03d91ed0ce505fe0bf816090c7197c35c4673a5863f02143c04322d502ae7978fb90ce6331405583831f1e46ac45188630d3201bc4878fab18020d741434b7f8cd61122487cb7f121e06b4143c2f1050d19ce339918b1f7d30066008c11034633f2600c1a7034a30025f1d0d1251119ce3398f2e965f158422b46738ce60e0c962490f9f562cba45ecb3f18b206945f1482f8cc2244a339c0ab070601f4966890e870733147e0867307063cfc03d91ed1e864b2402882ad01890e0e05586731e56342c7e083830f8620bc3398fc1198a342c0558f2b0706462c7a192151e4e47cc7a68f4106ae078494a482f815619cc7958fc11a160e0c8c58f43242a3c9c0ab8f45056a3d040f0882f1f910e0e9648f49206201f41c192cd0d1a47cc7a78f4b1e9a0da438f865f11c64772339ccc50ce622f403d8c5b855a0314025814f018d22f6339807b256e3f023fec7fd020919ce7838d0b0f863eec45e8f0718b6342c66280ab1f7e3ee47e08f8f018e04ac34c806b1186218496b88a123e6485433984631f960d5c7b481a5252922f678382b51f763f040558c5b1e0e0ad46628d0b026e22f40a78f8f25ae47cc90a84d90d963f2c1ab8f691f8e078491948bd9f1e0ad496b91f3242a0d5c7dd8f691f96078445e4f079f824ad462dcfc1015633146858c5b00fa479c6858fc125a6331402891f30182053c26c87c10fad316e03e84730d0a4b348f3838318b601ac15c80c5018e0144025812b205a3c1c0668f9f85e2410262dcfa11f463e947cf8fa718b647cc036871f05ee0a1c7d490d10cbe4b02685cfc11a164ac281bd0d104fd342e03e91e71a1533166628f2e9f931eb47a74cc5998a082c1038fc9206e02ac9598fbf0f6e0d5c7c78f691f964ae419d8fbaa57333a42bd87ad1f994ace7df806f1f823f1434581370e66117c44e92af9152142a907c3f1218547962098244998b3cbc05590371f92331405b8f8f1f7e4ae47e14d27913e44842da4cc59f8213ec8b38fab2566479407f92af198a349c38785091a5147de20b8244a3cb4abc608518f86c6483a7e4d03701563f0403e838323ce47b49668fc9041647947958f411e9e3d2479f8f4b00e2463a8f2d1f71f753f260559037257e01f496691ed23ce243e8f2806b1f8a3ee44878fc8a3cb3e947cf91e51f4d4afe95f8f46a06f3f0481b92d525ae3f0296dc2ad00f6030a96cc5cf08ad4b5e7df84771f794b5603e91e725a73ef42468fc48ffb208c3fe4fa39f4a12347d152cb8a8a2c5a448c8a911214afe795807d070647b47a78f3f06d215e467e83a907011af646c86bb8d7a18ac35d52b98aee3162959cb19255f3efc7e185771f1d495e33d84e0a47f159486a51ef8eee15aa8c5c07d23cd40de02890370cea115c2e7918b00fa4ac47e0518ba06e014433a84570b9e40dc9598fc0a06f3f0481b807d256940de7e09037256940fe70585eaa06f01440558fc108e60e0c3218457206e082c68550378b9e08442b287ca9f5718141234c5b86c60d947d54b1ba4ae111a055c0ab16350c7633887370d9d02ae81b807918b6479c18e804d009601440558fc0a06f01e462d91e7063a0134028801b1f8240e410181d303ae105c86685e50bfe175c3db856c9e873d1423b8f42963701e418e801b23dd02ae10180ab16363cbc0988efc96372c6495e91670ad22c6c58b859f1f85316e18e801b00f247bc03c90370402080c62d8fbaa06f01e418e801b016247ba819d0f5259d3c2e8c592ce9e0f3c2c2468f06863b0c7403c92b920660c7415a8fbaa0670c7403c8fc1207e080c8f492cb255e4afc1548f41206e48fc819527d80da49f2968c68d05054b3e33086b6a59b1a9423952cb80f240fc10191e9063a3f0495792bf055240dc2409032a57f4afc15c52c99e9212047a252c191b21ad295fc3a703aa181427c52af88e647b435292af057140c67a4848d1e8540b6818848d20594abe1d381d50c0a13f281fc31d00f24abc95c8fc1207e3eec15492c4a57303141008fbaa55f01e47e0847323da1a946858f2f1f8a3ee47e491e580da243a685cfc5092e3f0a339c06d05e20a0c8f28108863b0e1c03c8fc1063a03148f481fb1f86316c8f384fb25624af48b3869b0ce61b3c39e8fcf019218342108d0a8ce73da47e183870cea19cc7de856906ae3f2c2a2833b19cd316e7e18fc11f8a125c95c91671f7e316c88f92c098b7) (ReplayFast.packedGroup 6 0xc02a04c28f0701501e1ff87da8bf717ec2e08622a80b14c42d1854ea78f02dc9e3540387fe50063f287daa7ff144c26e53fd87fe1f943ee43058d0209ea180c30507a60c029fdc601036a171c2cb53f9830a08ba9fbc6ef09b54fd61448380a7e706142b453f181e243ca9f7c3ff21854fb6078822ea7d70eec9f4c7e908514f9e23784f8a7cb0fcc3ee53e3a49e13ea9f0c41108494f7e33e82768ca310441d6464b8c9619429eec371010a446a9edc77906a54f6608c93d78a26053a9eac7eb01914f4e340867d0fbd4f460789100a79f1ddc3ed53cd87fe1f729e5c3ff04614f2628f870f023213f29e3c3bd0d960b029e2c1630a994f0e3f393c18ef21f6a9dfc5df0a9d1bb614a91ca8dc71bb4371865a83b31fbc0ec53bd8ba64eca9ddc27d27753cbe2078f2ea777046417e53b9873e1092076c7e9274d038e07680e286b7174c1ad40e381c600ca9dbc10f01a54ed633d8456a7671f9c31253b1831615aa9d7c873108d058629b8160915f210445753ad84d20d4a9d5c3ef27014ea62998594a74f0eec06453a58b3a0d6a9d1c18b06a94e8604080328c4b17f4312539f8bfa4e7628e8626a7371bc43ee537d855e4df29ccc6f3272f03cc17453958fe610aa9c9c7bb0fb54e46207938f874610a29c6c3f327014e2e0b48228a7130f5c1725387884a4e161e982e4a70706448615381882210aa9bfc3b701914df602780c487db103c1cb83eca6f70a2417e53798cee09d21d0c40f074210a29bbc067090e1a6404c918308c14dd633792e4a6e707ec8e450fd83de151402390fd08914dc633b804f04ed4dbe8c584b1038203128c5c4b1231548a633a9228a6db1c1419c9134a6d7018c0998092a6d307ac971884f01354d9e024870521fe45f29b2c0530336087c2f550cf80fe433a9b1c13f01354d8634c8282a6bf4b9409c9194a6bb18ac141535b9026026a9acc27b01f2065a9abc0811f1d4d5601d8139232a4c8a9a9c1f126a304e404d534f8d1a198c39986b698a310840648c50a69b1a6c33b934b8e7e1b3a9a4c03d03e24996932917ca5b319dc02e92d896ff15245bf52d989724b627a5c0811e954d1e34686b8a68b1a348b0529380a61e340cd90ed25254d0e066827f2683040c0d487f8a67f00e4249929aa67b126c35d533b866e097a988c68326214ce6336833d01264cde4278264a5ff016497f4fa98cde3ea299ac60321994cce15382788eb71d6c198533188420e52997c81110f20e423c6c0530f194cb6341805d16314cae0428371053d09ce02c834b04e60fec8ec53299026024a993c0590d020d3c13c4b2f89422cba992c133230d4c8e33192e4a643025c98fc81325614c7634584890076198c987531b806e461a98cc6630d0e1c8495992e4a50f00dc0319286a62f056c1a28198a62b0a8c75553138b1212848f6531180ba115a987d1c3012d16162c2930d8b0617aa7e5cfcb04c948264099208a61707c404d471f8d0e1c7a984c66f25354c1e02e90dea47f016c91f5305807a461a981c66d25c9437e15390dea3fb1a4c8fe530185b2037a97fc2b10cee4bf61a28278a5f71a4c468470586724bea381c7030c6a1c1297dc66d04c94be63378446a5ef1a4401b813b230d4bd6192837ea26b44d41c84fcb9f9605ca979c693050531261c0836318914bc604b919d05054bbe04290dea5db1ab414e52eb8e66120435b52e9902e037a8b7c20322dd4b9e416884ca403480422f52d780da4b5a972c04105b245c2971c04725c30cdc13252df898a013c15991e8a5bb01c41b19288a5af03340978f9ea5ab22b443f52d38d0209e2819d03311b54b26192841506fd464618d91910d754b1e1fa90eaa58b03cc26f52c38316432a960c1b502c14afe1788c32a57301e410080c4a56f0acc027807b21bd4ad633b8276a567449c46d86b6a563238435d51bd8a6646f2955c0490cde4a6c19b929f912e2014132529b8a8a112294ac90f109949262489248a4ff21e41ca52538aee11fc23052498cde45c487f8448a1bf1a8433b8b19853e0a7413c90df04ed06860d087f495972c6455781a5159548f61f7842507a60ba2919c68304ed480e0f188019e8615dc400889ea3bb01e410080bea25b013c139510da2c6198c89650fb8c02164a819d12704c92db61c081e906c62db2818c07d0962030a816c605229d3f2e41588529f93014425e80c298970e1c1c0836318953f1e1fb90c29f8b01243318fbd8d6e236c7dcd105088d3ea6024844904ca150494d4c118d1a30427a4c37122223d249274fa78aee1a541b3888e9f4b1a6403a82f324d13e8e02392c69f431ab408c829c9f1f0bec7a7c6a722393d360ad92ab23913d2e17d92529e930a2409381d49e8b40cc1434f4380e649fa7a0c76f0cb53cfe3aa917d0f1622fc4494f2f87421092055c0ab1e5d3c9e066869524852c6e0218b1a9a17184441388ca9637142c45388a5220a45d458d497580de48c417a92408d571aac14e48dd865a46c244cc2d10cb51e262f284fc821343d435d41078212002408346bd8bce13e21c1c2f50e0102ae1c18f2700de02ac23a8fc3098a12ec7e288cf1f790e0e79384590d7a01ec05584750b3a237479f8f410882131c350829f06ba25d41c188990f123f324bac1371f810e0e05586bd1e4e11647e088dd1e7e01ec2ce8f410882131c350829f053a))) (q (q (ReplayFast.packedGroup 6 0x87c02c8194a44339fc69d8d4b26a61a1434386890d1a355c6ad8d4906e6488488e935705460bbc69e8d47025e0b64991919110aa225472b535380861984111821f0d72489c46d8d3f220a449c224917d26ea15046ac8d47069201640cd4e7f8cc2088c10f8e7f0d72489c46d88e1220a449c40993531a7634fc0219375089245f46a385411ab201641a7819a9cff1a1c3459499101a236c73f93530d7639ee6a787331cf55266346868b0446089488291271116395c35d88e110264d4c69d8d4f1a9234fc9ba82571a8e0164a4ac43d00654d4e01e81f101364d4409f943b1ae939fe6ab93531af9395e346868b0d121a1c3998731292a395c6ab8d4f1cf7139c6a84e57a436395c73d8e7709ce398a73dce7b0fa639fa73dc6790eae1e7c73d8e31292f1b4c8d04e579cb2395c72d5495887a353c72c8e5b2436395e3cf8e56a927088c110858903a5196634486b88caf088c11286570cb15246034948f83e2026291ac223044a48d2a46c50d0d9d522e2f3869b0d3e13da320c8050c81522600e801f0ce20f642f487370da61b1c3675487879e1edc3de87da8e331c6435a5485909e024aa23d44704c505960b28df4a90701940ef8092a8bb214440d8d9b09de34f26cdc0cd025e037a0b2cd9b02ca51746a1547f9bd211ec6f9416582ca35a26bdc7b71afd2d4e09f84ef1ae905966bd8d9b006a04e45a984e128fe05948e184ef1b31470e03487290cba1224345930e82cb01a421a813905ba00d406691c32906391402e805b1c2236dc1278263109a214442a87f51036204c06d81650125520e09c847d1a4d470e394865d09121a2c8e19286a8ff00d4273813905ba394c394947f101a216c434831b05de138c02d8db109de364c93e936b1c46077c0f586a7223a3724a40c3711c6951fe32e82230bce17a41129105224e098c81f91311c7e1254223547d893613d4729544790aa204c9a84b5396a635ec6cd83cf0fbe19a497288551026214440d813905ba00d41e783db05d20f5406f8009019a4d7c04984e10e7e1ec43dc87b7084e511c24381f11c6a13d46c754479c72511c7375449a892393c24c8e50a893120c2438e5ca88f1cac2108c9696a7088c1128b532892511c04683cf056e1ee43ef5467888e464c04b544985ba35ec1e783db05d25124a3387b11c3a1cac615873f09c1519e1e787dea8c710846124b539af6366c111822516a6518ca238f4b28fd518e5a98d7b02720b746cd8035054e519c6c580cd28fa518aa33c13928ce203c27784f511523f04705872d0906142aa3fcd8b019a51faa31c063006a025ca31936aa8ff04e416e803528ce51f64068e1b9032037a5a9cb53054e0aac7034b539af61a6c09c82dd1b360f3c1ed82e9044608947a5829d053e2d4c898937928fa1c248a5839d08ea363c6938e3296a71a6c14f83cf07b60ba42f385e91c0e45249108dc11c361f0c70685970af2079c1d48b52a8fb007c1e783d900b219dc9bc91a128f21dc41aa547987b217a49109478a8f723ac44a8446a8f30d1c3b05477809e3762a3ad12710d151cea39805d00a2351aa39cd4d009e3822a38c37123c151be2748e60a2e745cc049546d844608840ee81eb03be381c6e0946b86e207426bdd4491af63762a34c5f72829519e09c80350bce17a4a33809726a201a403281f1207e37048f18e0ca8cf04e401a85e70bd2518c9b580931b1601a481f84e909c1518e0f581f103ca36a47068dc100b6478c704847d1c15517e93a80969af7518ca248df70da235ec38e866928be098aa31cd9b289237dc6bd9462a8cb019c8fe54638da21c746b58669006a51868b8945f90a2239c36d544b844a0884a25545d80a2138aa2dc2f5025e0c6aa2bc6a105391d2e28f874aa87b0f541ec84750912126c24e8e3f1c82390c88891ed0d5a4494709c58706fd366ea248d9a9af7384ca1e8d7a9b37366c1e783db05d2088c1ea822509c2138c21d803304ae0bfca29945513ea384ca2b8d7a9c270b6416e8e12a8ab515417a82f11c5551562f385e91b1a0bcc8955453844a08842898128a893088c11294469b37088c1128d9b288f44c42714d9b87aa0f3c1ed82e92892514c17e8d9b04460894a2b9455288d516671082f11b21515e6b68d631ad60bc416d89f4a8ab0f541e783db05d25124a2982fd1b360b744fa84e10a26144449183111415513e1118225289d514e27784e0a8a3467404b544f84ee09543238032a89b101c2114d9b879e0f6c1748223044a51140198d7b04aa384c16c84e10a2613bc491812f1b35512e0a28128a893088c1128257288f00cca22c43b09c5510e3459186a8831ec43ef543fa24e236c35a49f5844608944fa89f3006550f616d8d6aa87702649b580691ac613a46b9423b834a08ea8acc3f922b14cb6356808926590d1e1a38274a873096412b82fca86f17bc9c55435a1e6014c9f741c5838a072c01954338a461bbca18c44d09b550be1a78304a85b0b3c181477f8dd61b8432d47738ee61dfc32d542b882e180c0e6914ea853180c0dd8246a84f180c0dd914ea84b1bbc271542387fe1bbc28887df2282136aa10c5ef281e22cc308541f8bde503ca0ec8b30c25506e42185d8a83319fc91f8457282f03d411a5415847e504e4218610a823144427e540f87d60364115540d8bee303a848d0791dbe11f4848540b8512) (ReplayFast.packedGroup 6 0x50ec7208e5d1aea3c247308fc11c9e10ec39082d92646214442a886b10260c6c1798e2504ae4c4c0198dcb00b6520c6d9434980be05941a48891092a122491084a71bee13a426987211c12364416c932328ea516a253c5e70bd240fc2538e5491230d2469d8d571a8e129e39086870cc650fc991434980be0f6c11183d5044a44c41a48d3b1aae3534390847b1a9e13a469e8303025e0bd4288851315f50d261128223226209541ed83d5092a12246b88e471c7e04e43908687087a00cc27483031b220d24066806305ea147c7cf8ad11c420a8ca1e434980b236bc09c80371c8e0f6c10f83d506063644066806305ea28a461c8bb9144a09bc659816702d21fe4406809280bf017c6a192371f1e0d2401b813916a6129ca219200894f2d4c6a1805f246e3e3c1a48225044644c412a8891087a00cc02c813907b60f54274911726a6202c40990d1105a2384a4084a72936367403188f31c561ab48f691250ae25252a4dc72124f6331c17a8d90a92b36746dc8dd111e6055c0ef8e2b035e0d7488e54819cd649ec721546b80c601946cb91251b0d4d4e01b9351250e025c0ee8d9700ca524c6c35201827200dc11282232262088472a8e3f24f6198446d88e1220a204c2249351012e15040ee806700ca4d4c7118dc91b6207440f5948096a7350c02f92371f1e0d2401b8225044644c45a98dd30cc213bc2738d93250e3ee67dc880c96a7350c02f92371f1e0d2409c94948693089411191311aee35c41a48b531af90d261128223226235c401e86610e421a1c93d834911b235cc8ba922e96a700f45a94f8fa46e350c7c78721240235ac6be803b16a7139c6b98b53288548862698d7096a72d4c8ec52019f1e1c8491b8d43006e04e4a5584e71bed3e3e91b8d4300be05949008037027251ac7c7922129463832910c4e70a264882a35c68b00d24c7404b881311c24b3c2698e08a40335dc6b5866300760d246b9868b00d248021a4c4e71afa4884343812b0d6e49d41a452379a86017c0b2943b246e35dc6ba873328d6526c6b5803b06924abc4075237844a088ca529236a93b524c6e352379a8650ec02f94951f1e3764a5094a29123350c02f8165246e50eca4e80371122529ca55d4431f1d4c6617d8e049f1f1ac42f385e9207e4d5498c806700c6019472a8e231b2637247a58f8f29530dc416054a784460894a5248919a86059402f9237293a088c112889129463834a52d13109b9528e9aa931900c639ac27a8d969123059402f8d43246e5274a5088911bb1527e06b87f4912348dc0b28d4300be5274a4f87172876528421e8223044a0954898803300b222447238daf228e00dc46d88e1220a204c9a8948303ba524ca514891887a00dc44888db11c2441440994a5050e4d44a4181dd2926372a448d27b11223982a4fc71728764c7ca4f54a58446089412a9131006601646d982871b5d528e11182251b82372c89882871b8d527e01b9351250e025c0ee80652926527aa50d32326aa4c6442a806300ca204c9a881dd29263744a4fc4f51b0d5276a1d87171aee51aca4d8d6b00760d2440988e10e2e1aea1a4c349012e0774032949ca93751ac21e8223044a095433e9131006635c401a80591aca526c1a4948303ba5276a498d66a9372034409910511c22dfc93d92cf1afe35f4344868d0da636046b68757234151ae11182251ae651ac3458069226235c401e945fa8be4b3aa1dc13f027235d291bcd43246e50eca4cc1391ad150ee0b2873b0e2e179c2f4943b28d6525481f93191ca9525601b9442a8d735ac6b9931d80d24c72a1dc1650e76088c1129131287635c46be8d73007a49ec034945ea877089411191310e2e51ac7238e550d1650eaa35c037044a088c89887170d0e50ec8c38e3ea87700dc96788e11026490e04b80691bd148de6a1805f1bde059439d851f244313a425383db079e0f541ec830323b22b5c57b94550d5a44748f691250b0e0dfc151839f05c62c3c1838aeaa3b304cc09c8d62a253179c27b4e7f80ea244a4bac0cd025e25d273dc4f502990dce037924280bf088c112805f06e634ec6a691311a8e4c8c98c91271aae236c11282232262351c33186bb23aa39ea1b9c3731bc9374e2738e3e86e70594111821f044a44c41b98d6b0cc600ec6e988db11c2449c409826506920ccc0ee81e703da359c6b28e5780b647626e9c225044644c46b586630d76451c8ea87331afa35cc2738d7486e70dcc09c8225044644c4445881311c21aec39984d31f81222e01b822304424d4404b81dd03e2079c0338e071b8251ac7024659a25219621a4d43b06910dce09c803705b24c8c9aa88510012206c06f434981364d4409f8d7480bf059402f880d1026441447086bb1cae458202fd2211cfe198402f910511b61aec93d91610cb24754399868d0692222c6b98e551cb2388c943837326ae364a445c88b1aea398494384f51b29222e27384e91afa4a1c6ce43499c7638d42738e3680bf00f43308441111611248be85411bbe0d2409c9351012e077402f8067043e38b491b8daa80bf0d2409c809700d24d440f381dd0446089412b94990546374c6d8805f2929374e10f82211ba50d2610f8d651afe0d240cb81dd03fa02640328d66a933087c110813926a2025c0ee81e700d252646e9d3dd032e0d246e954999b623aac6d253538446)) (q (ReplayFast.packedGroup 6 0x1bf44484c9383421372448c2ff112213f2562ce25091e3882515c06724e247f2510ce61091e391a37fc1a10dfe137249ec76f0ec21e9c3ed488fa6ea43fc97c46ff834250ec1a4816507b6088c1e782252262128c171888f0dfe019c70282d9193d1bfe1128223226200dc04b880b11de24f47128e2b1c0a1c949af862d0c561bfa49ec037012e202c8688225044644c48fe8e1705b24d7c613866d056e1ee473b488f89461a7c39b84f52452053415b83b91ba50d260d0805f07b6088c1e782251af2355472f8e2902720d24738888f1c8a44c41718e1105760b6473d8ace911f0d247388067027200dc2478097101a202c88290d1088e18ac468893c8693019c09c80370446089439282f323fa2174430886b10260c6c04b82d9091e38448988e4484eb052456842098446087c02c83450412064a0d0c05f1be606840b283db04460f3c1ea82250ce21d0c13a82e304aa44c41a48d3b1aae35346498ac51a9e223c13582a7056200cc6a482ff05e632c451084790f7a354a510c975144228ac69e488f9aae1a4411282232262353402183db079e0f543678475097e25d46a98d3d14560bfc14f835d111e356c88f87a70f5e1e646a08d5f084e352c2bb87230842346a447c6cf08ea15d479f8d590f724c9c6a5888f1a7d324e6ab8225044644c41ed83d50d421a7c34e92351a920bfc02c82f319261f0c3de8cb0992734fc6ad8d4f1a9a179c2f48d530b2615a42a2857519950d261a481a10bce324c34f84fe99270d241ed81a1079e09d417181650e8619c45628e5896a735b47158e2312ea3632562c2550446089421e84a9006609ac3674349844a088c1e783db04ea0b8c89884e9158a0d22589c037007a35c21a4c4e9044a088c1e783db04ea0b8c89881a11bca37a46b4803d00d204e48c28df709d237a4348922e84eb05942698275293206840b284d304ea14343a1867107b60f5458982ff06061a848a584e90d9e28a41558cbd0692396c5a98dd91ad2380416c84211925396e6f2847d1bd1374e86d8b0e86931ef43d38348997b0f3c1ea8424962706845898dd328a60f3c1ea8cbd079e0f548da8ad09cb3179c27f4dd3a8a60522589d45302ca1d0c0a48afb95f632cc574830b162532ce183830f15dd2bee5718cb315f532f6a2a86a1053a0aac2124cb3862a2bd263acc75198e0c5465e4c358d22461a5a9cd6f1c6a38cc70380690cde4d7a515c22504421464094434989d2292c1a490db1926343418b8b0e869304ac6fe8de9069237ba13ac1a11a7609d40b24347a2d2037a13acd4d1aae19c41ed83d50bd209d45a98d4905fe0bcc51582b1068e4bfc6ac8d3f0ada152461a4a2b8e862d4c6a482f319621f4c5154cb19a960f3c1ea8d5f084e1c8c2108cc09457352c12a8d4d079e17a46ac87db196628ac02c826f1a7e15b42a4833b196128ae3a18223044a00cc4fa8a2b062a1fa450c4cb3879e0f649bc944f00b20d525a9c3cf07b21a841539379289e0a7c3bc8059127f0e741aa42759a8e19bc13a92e492731efc3dc87da84eb19bc16c804310a2215440d88951b36111c69e84e91a9e521c23c8d5283430594369873b0342134c49f8671094e09d449c8d3b1a8e353416c93750082517249cc16509ce134c49c8ac5a90e292e525848708fa390a525ce3f09263942514c03b006e35aa49cc1650ce21b4c39d84a714520aac286893894531a6ca46493982ca1b4c39d8671094e095c34d83cf07b217a451487db0f4e1d8432d84ef0a26476449c4a29879e0f543e9876f084e196c5028a5b062a29e213ac69b054e09d2253c69b094d24fe02f8df2927b13d46cc492580b250ba13ac255079e0f64a278275003e01643b9865b06aa51e425341a180be06846f9434980d2461491641a19a86017c0b286d30e760f3c1ed82e30cfa0684492834909ce059439d86d30d361c5425384ef05de452c8ec84bf1aee39447368d9700d23c9a492c69b1a860594369873b079e0f6c171867d04aa0d2449284a70fb61dbc3bc865b003e4cca492c4e70bd216742f385930d36089411183cf07b60b8c89881650cfa095439d86d307b21ec42b387610cb6129c277914b23b2146428a89450d8f24fc2cf893c894f0f6c1ea871509de0bf21a4c3cf0f4e1e843ed41a1844a088c8988255079e0f541ec85e908ea139c1a48d4f1a9a355423c869b0d9e452c6a982b10f7a1eb43638d491a960df42138d5f0342356a1a4c47504aa0f3c1ea83d90bd20d2423e84931ca6394434d86cf22960ac43de87ad0d8e388c71a837d084e396c0d08e58869311d412a83cf07aa0f642f48e3f1c8a121c34d86cf2296390c15887bd0f5a1b1c7108e3306fa109c7268e4b03430d942108a4a80bf059402f83490342134c27384a7092a12246e944a79a9e11ec6a641a18692017c1118225144a44c40d08d3b1a8e354416c8041264612044288d4f103613d46cd8d3c83430f3c1ed82250446017c512913105c60d2423a8221093a126c244943b1cba35d47848fc11c9e093c16c932309ea4b344268855029a36542c48813124a2b1406680631b9606849b5434980be088c1128349094e44c4512ca25092a126c7204a259aa212346a644a78692017c1128221094e34ec6ab8d471aa21c8416c9323027a2144435945b063634f4177889182a604a2253c223044a127424a849b0912) (q (ReplayFast.packedGroup 6 0x13f4082882510c22c6c702927d1c21326e02f8ae399361372056cae3015a308264dc223044a10ec02880329927250402f8223044a35cc21e8c930066014426e4c939bda0f541ed82fd1ada358c09b82f1029e249a58dc7370e2925065038459079e0f6ca5382e31bda017c0b28d69027a44a44a084dd027a088c112805100662c6c6498dd905b20ec405d89229927280c5aec2d91bb12c6e1e783d908ea120423f93b51c2239a42af856105b239cc6db8359067a27e24a0c165079e0f6ca5382e31bda017c111821f07b217a4112867129161cdc26e8051097a4ed401994870d9e0ad43bb856b06a61f6c0c987e90fce02dc6e989410a062522577cc01269d281e21d84dc927b0b6470448a784aa013c019488b87b60f541128221025213d417f43ad875a27721d8c223044a272c4e6803285db116489441a1a90a4cea02fc1a1076235441768e4f00d224f4a1d8d7500be2bbc2f384f709f2281c90f8e25114e222c7e04a0783420bb41d88d5100be324c577493d84460894514913116250ec60d08223044a2d741d894a51a8d229e1538f4a801311dc021850b1636229c0048e1a87630f3c1ed825d05c62d7469d82d902ca017c0d082ed15de19c4111821f044a281c69f91290da61cdc34d84dd127a10ec02d8939006645544e5819503360ec415b4a0785da06842f384f7079e0f6c12e82e31a760b640b2805f03420bb457786710446089436987370d36137449e843b1272455425c84511aa600cc5058a070e6a151c6af87d31ab124e61e786cf12720ada5aec05f03420bb45778b5d1927521ca244b5d834250ec02f82ed15de2d746b98069044608946498d6b22622c4c6b88097101a44149158446992701a40b286710076025c406880b101e44148ba88a925f235c45f18d7d0da624f48d58d6c96bb068426e8b5d192610ec1e783db04ba0b8c0d0943b0446089464d803302a6248a64dc3cf07b609741718037034250ec176821f00b6114422a8bab193632c46d8816b02e2026c427825e996300dc034888a9927068402f82ed15de05942f385e9196240fc0348037287619c497b80971c2e202c3699175192532c60d094a697c71c942854b5d96ba202c8ba82d90342059402f82ed15de19c45f192f7294e385c3698c9389ba24f48d58e04927b10ec1e783d90bd224f48d04be385b2088c11294a51c152d7616c82d5034250ec02f82ed15de2d74034806700ca388c7058dc9054e513c8a480591c6a36c40f5809a96bb00dc0d0943b012d2d4670b8e3b25fe36e2577cd791aaa397c729943b0446089457794a51c212bbe0348483006e222e915935e85db017c1768df2863f123c44742ed844a088c21e82ed04ae00cc0d0816507b217a4338831f0da6468426e845123da1e44433c76f0ec11bfe12b86fe863f068418f84dc9007200c721848f1cb9200e24984991c810d2671981f11c850c7e0b28225044610f41768257006606841ed83cf0bce0f6489884a300b60b8c8f684fd063e50ec1a4886711ee0d4440188d504262bbc5a882d91f8238344458e17101e1c949574803879e0f641a891ed0bce17a42cb880322220d740e08aef16a20b64706888b1b52381c408946d10f22d74183839296a3087c5d58c7f16a205a45a5cdb503e236b2577c3cf07b20d446b58d651ade07ac554c33716c1253608c8ad691ef179c2f482ab1d561ebc2cb486789461f0c3568741223a200e08c8b1e869306840b282ed079e0f6c112822322620b8c18f943b087a095c019805b006a0d246ba8d6b1aca12646bb91e31ace01940ef93391af50d262f384a309fa47b41128223087a095c019805b226200d41e783d906923f046d982d9100639740f6886722920d4471b833715ca2d2c08c81c12221219e4018e5d03da179c2f48dcb0b2e019499c87a11cc5200e8f18dcb00ca077c99c87b71cc50d2625191ed044a088c21e82570066016c89883cf07b212641a4911125da0aac1a887411c1a36d471c82d903d60cdc5a581c104251d061ea83d92286478c1bf4349894647b41128223226204641a48e17196239ac16c85c715510d261778225044610f412b803300b644c401a821f0e4a0d2416c8e0d1b52478c6e0806502ae25443818ac1129a23dc06b880286932bbc3658ace863f179c27e8225044610f412b803300b644c422080351a7635446ab9473027a1c9416c831f25da0464578431f9a7e0f3c1ec82ab1a960d4499d833710a232144358741063e10846af42ed8342088c11283491a7635446a4813d17c6355c17986930e4a13748988d4700820b6418d886910ce449c47782ed22e12f8e1a48d3b0342354409e8cbd09b91bfe33883d90bd21b4c32d87b90f5e1d821a4c1a109ba0d2437f8d6d00ce0684a1d8223044a44c465e8a291afa224604b919d23f90d2637f8d6d034235d4a1d83490446089424784991ae235dc8988cbd242a478c5148d7d1aca359c0ef8a2a8dff0684a1d83490446089401b86ff192644c44488e251c0a1264713921523c636ac6e1806503be4ce43db8e2c91230684a1d86ff0692324c65e803700ce224473084991cd632c48a191e3012639e46e8880b0d2e0da45f14cbd879e0f6c112822322620b8c1a4869f034205941ea873709ea48a40a682fd056e0ee457d4cb19cd648548f18db903be3742448c3db044a06842f383d50442) (ReplayFast.packedGroup 6 0x468c056808d02922502417c0ad00be02346fa83db07aa022404182fd105e468c15d893d029a2464568891f12832b3c1858ade927b023402f8089105e0aec1ea808307b60bf40308df509ce134c49e8e291c0a35b44a08e20927b017c030893d1ce2385c6be8e47128312549aa493d9452468c02f8061015a47f44308813012e351c17b8c21127a12544a0482f80be020c044808700c202b40468df51bbe0afc51284e709a625746db8d9d1b3236344178d909b6f386c405881321a223846cf88f325f639c26cfce291c5649ec710495d9bea134c5898d471b3e12544ae8e211b8e08244798daf10c2204ca414d9f9a8e2c4c6bc8dcf1c52326c72280cd0926367a6a3cd99092a3642512c08d00be02246ef82bf0106021c0308017015a351c5128d9909363652512c475011a37d46db849b144a12746e58d751c4a4ed472e8037019a0bc42b081a91b66202ca414db79af2373c7148c9b1cbe00dc06684991b3f06a4734880b0412520c6db4d478106021c04480611b3e35e46e78d991c52326c6a34d9f80c2022404380831a82179c6cf84fc9a8336546e58d751c4a386c01b80cd05e235026cfc0251bea1b4c33e80270d4a196c0418087011201843998e351b1a361c6b1868d006e025c405881321a223848f886b71b42197c3ab8d9e9c6b022470d880b21a249f46ee4e1ba50e35a26efc05f01060224056808d1bbe326ca2a8e1b010611a4273814d15ad386ea2a849b09ce37de71282f11b29377e1ea805f01060f6c04482fd015a023413a4d7b80aa35ea5b1c54706762d8a347c68f035d374e029814a9b6307041084dad83f602fa6bdc67d05c209da6b8c14100bd356e37d80fa9ab30f3c1ec83598ef20d626abc223044a194c32a80329aab01dc35e4d518bce45b26a5c5e722da017a6a4c66d067a3f2a6a3c037250e03346a0c1a9101534fe1b1936c9a7b0bc40f2836326d6467413f4d3b88fa117a63ac21f044a144c07d4c27828e2b7602580c294f3088c1128257011200ca51cc66f009228168ca917093eb079404d49e5891a3d12453c223044a229a4f1c2f70d2641020d4c251103e4344141827f020618e40d487f493c3120ca3e4989944a517c72049879cc247f4712496da192108a4aec495093a390a49ac08925d916a62d481a51b99247e39c80ad079e0f5448f8add1bda3804215860d15aa37bc9c980d6923f1ce42f386269233179c27e4911a64651d418d4905a4ea244232bc48325ed0eb62108d8287570bcc8c491fc84db48140b9426b8ce21b3a0b2c487120902d60f3857726ed02b602f8d69025e04e46c480771a85017e0b2805f015a134c1d6826b08ea130c25580b5123e0a946b48de51be637a46ee812f0cc239fc6c484ef1bed02d60b2805f015a134c1d6826b017602d41ed8223079e0894136803304aa0b8c4fa892284db02b402f826b0956059426983ad017a02ec2618475123235a46f28df31bd219844ae83cf07aa0a941578ddd084a377c03a8935071a0a12135c16500be02b426983ad07b60f3c1ea83ab05c609b413582690dd2095415982af246a195c32d843d130e10943988223044a438c51c8a5b1bbe02dc1c7896c930f059402f80ad09a60eb41e783db07560b8c135923504da095432b86e90cb610f415782b30de60f54212873114f20c6452d43ab82ca017c05684d3075a088c1ea8225123e095433e804f054a0acc13d8033087a261c1d5873114b60c4c5024987887a134c1118225130e1cc4871498787b60f540a285271b120bf41d587311bba0bc463a491f82ca02b42698de500be02b40b284d3075a35a44ae83db07aa010c6ec82d926ea214440d8d9b123d25766ec8de5111f0124447491f9b12512c27784e905fe0ab4a3f4529923e14a423d84911ca1247e71f8e45090a390a294cd3f1ca50ec60368f9e875b02b402f83db079e0f541d6825504ae0b8c4e583b105b214a4a2584ef05fd14a612b8d6d07aa50e46b182f1139d0ec610f898704aa35ac06c8513123d0eb61e783db00be0eb402782e3009a00d469e8d3b015a51dc6b48de51b4e0b64991885110aa21ac44a91f51bde1304613947f09ce13a46fb8d890e42516a1d6c223044a00cc323843d1a7a34ec056805f02ca0ec413c83ad124214a44f08731a8fe3792294c5e9098214ac29480b913d227944ae87311c0237bc3e985ad0ace278a1d6c0ad00be0f5409580c3017e145c4f4831907590ec610f8989087a34f405683db079e0b8c1d8893d199611ec4f08d6901b214944904d3f88f239a269ecdf31a7702b402f816507b6179c1ea86710e86130c367869b0d421a7c17f944b09fd346e9918663256532f6240848d1c7d324e0198ae3887a13e2056c05f015a095c5714b5d887a13da4a0cd7905b2384249ec93d1ae1035e70084211bbd02b602f83db079e0f541128221294e0b8c06b8cbd12820bfc094812b015a27d65ae8d68815b02b44fa494181ae25046494ccb8bce17a46b982d9207d32f606b8941192632c66ee82f31bed324e27a8de881af0f6ca538ded00be05941ea82fd1926035ca2a8825131a326c9918855112a32c414394589963014491a86ef239d326e6cc82f11c51263670282f11b15209636987370d361c5206bcded192604f41ea83db05fa0f3ca5382e302ca087c2f38c9b0c9e19544f9898d05b2035c7028d8b00da))))) (q (q (q (ReplayFast.packedGroup 6 0x13a488b8e331b22444419b936b06ba4cba081d1e31b8e019499c87b71c91022e6fa808b020637cc24d8495022108260ee81df2939040e6f9808b1bea040c104803d02210a4e2748d908413022c08186a3020608240458df506f20a4c030808309ae20bc712429386f2040c104829309ce389403384e709ea20be6ca813328a223ca149c3790cc2110408182090526022a344c4d71be90a4e34494550526018c41788c58266025a417c80b1026434447092d11b3d0a4e6c6829300ce244a344c08d01fa222c149812b02861a1c3908e2500ce26221bcc1030412022c1bc88c51bea04cc344882f11b5231627a84e7118304cc6ca4891826636121bcc08b041210f453c805500a6198408188c106f236cc93d84e71b710de6104808b020637d41bc880d105f44144174379887a29e402980550cc2230435680970136018c0f6837909ea1a2693d829286f3018ca358d948527179c2f4946f2255040e104808b0526040c02b805300aa224409f873306f213d434486610d76230600b822111b6238488291271026112404b809b00ca07744608da528e2524c5a548c1918a51b2344c2211c1236bc3318e470d0e1adc46d88e1224e204c8b1809b290638cc0ee94711b8d0de63998057027e0154029843d1bea0de47048daf1b22198c0318097101a204c89388e104ca1adc19e86890d0e392472588c11c8d0de6399813f22d6088444b9105102a236c04b809b259e018c03281dd0d12361c6d0837923c123160b6826491831b4c3ab86792341224609f808b0206014c00b82930412224404b809b00ce01940ee8dab1b86524c0f68e269123022c081805500a6015c00e82930412204c47088911182204c470880d220a10f46fa8e211b3e36ac39986d30d4a2dfc9678e2d0d1219e471787570cb5230640988e1269d22467048e050cc21ccc34686b682070a4c104843d011637d4111822514f2136409f88911182025c406880b220a43448b58e091c42095447980330106040a460c223044a0184033803304aa3812448c08b052604fc104843d14f222446fa84d9101a204c88288e122d64d3c7104891812e1e960338ddc8527082421e808b011a37d401a803d007600e453c84d91c1236bc33e8d7b05c209ec1a282be8413022c6fa829304121ce601e84d91bc91a8e0888df4841337d410f82250e721e94104812b09ae03ec41782d505c2225c3518fc084131e94a218208905f19cc08847a5827e1e9440692428f4b44143d2916b1bc91e9626c8df48e7337d400b805700aa03bc39c91050ce638fc0888e090e7704fc399931c8e731ce444d92851bd11ce6112822100d2019c0318e231b260bec09446a3900a2302149c08b1bea09d62f384d709ed08266fa84d71c9d044626b84d91c81040e26c8d90811737d402f80ad00c220bc0458081020628940888d6d1c4638ac01b92f7012e389440988e109a6367a088c05f011602040818df5105e2894088807f00c202b43468209006e35cc6b3873b1afa39fc8cf865f1ade1e946bf420980be018405680971016434496882f30d1a02b48c38e548223017c03080ad1af238a473880371121040e04584ef00be022c040882f015a23140818e531af238a401b921e820720bc0458275118a04446fa86d300be01fc0408025004e02b41e781030d16461c01b873b0d460a4a081c82f00be01840568e4f0e66040a088c05f00fe020403082ef022208247298e230e724b42104c05f00c202b421a82091af238a401b869925e1082602f8061015a023410f88c70e724b446b68dc326aa1ccc01b8e0515be251c55f8b1d012e0afc267880b101e08244358dab0636055ca4f473980be0184056886110261ce404b48c79aea389401b945125a123164f08e5f0912393a39dcd791ace35b46c08489118d09d613a8739806e35a213ac0ad00be0184417808b01021c5c6fa873b02061ce44a0921f1c51040e7298d731c9e00dc24d9320811720bc02f8061004e02b46fa85e7020619f40458e531b2635cc066895d250e202c868881f24fa388c08282ef05ea395436991a104ea192a045c05f00c202b404584890d164c6c34584891ac646b470d47398d16122405691868ce71984223408b80be01840568df51af2366401b8941012e202c868808b1b9e021471481ab8d322342045cdf51b3235e402f894112ea39c436980ad00c200dc04b880b22ea20bc0128027011a0f3c0cf88c5011639d435381ab05de0a4e127819c84eb1cec27c424f8da61ce438a41ab9bea25040308037012e202c40f92a0820720bc02f8061015a37d41ed83d50442468c5148a25012e2034405912722ea0a4c21a827505de0bf414a80850516040c7088d791b32373c127935f05b203343fc862b17c206ac2304103886a02b402f80611452025c405881f22ea1a2c23086731b1635ac6e080cd020606ac0d689d50fe919ce056805f00c24c743458df526aa1ccc98292211ae90a4e7298ccb1182382a13ac275015a28a46fa882f144a510c02f808d05760a4c04280ad00c228a46fa882f144a025c4059175101a449c0128e111af236646e7937526be25d44628e450cda39c473a86731ce528965128489128325042418e5e944b394c4aec49b092a393c2698e3e9283122423e84d31c8909d641782751cb124f66c592311c2d09d6046882f0d7a37d439d80ad04ea) (ReplayFast.packedGroup 6 0x16de36689ce875b06740458df509b210f40478a7907b60f54030808701061a8c17e84a728aa0eb46bd82b10d2e00f404b880d1016441486888ef088e261c2db862b0f620a0c7188e2b0c5a1cd438046979b8e38847238e330d26467a2dbc03d088e18ac33582831c59129e34f8208875b1a8c14583ad1c82261c01e94508517385c1458e46875b1c941bc91fd255e21721bcce051c420a2e01d8378833b023c127805f015a067403080271c9e29e404380831a81067602f8027015a023c6fa808b011a0f6c1ea819d05161a7c53c808305fa053457b820928a90a2e02f8061015a093c0458df51ae6050c01b8097101e22a4145419d89ba017c03080ad049e022c6fa84a31ae600dc04b880f11520674145cbe31ca9093e047808b1bea088c10f845900d20a2c01b803905da1a5c02f80ad162628a46b28d75242a4bfc6bb8d6f03e2026c405880f102245d44548879241a360434e84a703360ccc5f18d7d049e0eb41ca44a781161a5c14580370072359458992151aee01a40568a2925fe35bc0f8809b101645d49068d810d3a204489090d11bea0bb46ba805f08b215042d985b70aee18346b38d8300fe021412784a68d2f37d439c828a85db134c26b8b12851737d414584d70d2e0bb23a0c2a71af51bfe112822105f6020409446a3827e230234bc08f051637d404587370d361a5c034812b012e20348938df50da611642f387150232461c27c862b18ea0b5417091711bb11a5e10f82251ab50a2e6fa808b0516067602f80250ce21a6c01386d30cb60f642f48867004a1a6c01386d3079e1e9c0ce463b819a4d02145c069015a025c4088879101645d4868880d00be10d40478df5011619c41ed85e707aa17a41458303094e1a8404291870c5618ec3488d7d225637449af80cd127a1fe4153933302ae0a6c1998b5106ba07941c8428b815a017c040828a894f11645a9945526c10a2e90f91870d2238aa0a1c67107b60f5436987370d361b3c38a814309de0a2c17e41438bce050c38a4275888e43fc8b8424f8bce093c0a1c12509f10446177826a8207231c0f591eb10a9023e6fa808f0206005c13a805e820737d404581030d42179c00b805f04120bec04784d709f1040e088808f002e017c02a8057006a37d40458e211c0a388c034847d0206129c34b8e248207005c02f80571c42388c23e80351c56040c34893251b190446047801700be015c0458df504fa019c0a18a4b0222129c08194550d46202c86891fd05061a6472a46a3802e017c0298035012e0264099889103da365a253c7430da6129a088c01700be015c0478143149609f402a8df5011619c4046811109921cdc34d893884d71a649344143a90e022a088c27d006a005c08181111b263e946ce411180ce04cc04b880b21a245d48fe91ab1ca9040e1ed83d505fe017c11282212252050c094408f802e017c02b808b011a37d41ed83d50d3e023c13e81030222450c8f184ad29120bfc1358ded091e3792135c3d907aa09f41c28cb11bfa36f41b48cb68223019c34f805500a6015c01a801d002e007c6fa8671100604441358da91b661a5e09f8379812e203488292f884d7015c4018067006a09ac406880b220a43448fe844700aa37d4315866f0506385c177820884d7025c941813f1cb908263698b1a8223200c0338df51b5e38247208e43022204fc9418a2b2672202c7238e4921a21b4c32d87571c961a5c46884f51b21023e045869f002e017c02a805300ae37d41ed83cf0bce0f541ec85e9011e37741048743095244ec274911704d64444155879906a21d042cb856903821a8c1bc8e091c660d24554437986f223dc0998d9686f307b489142099bba023c045801700be015402980571bea17a410485690dfe04fc7208db31cba0de42a282ab18c91bfe6fa808b002e017c0298055011e37741048057006a1a8c37f88f703da026c4068811220a449c43c89411c664c247034941802e017c02b805300aa0de42f48569006a2504704854516fe38643d883cf0bce0f5421386211c3a10843068d1292830cdc46387051c921ec49988e4c91ef390c7068e3911e719bc9b448c78cde4b8a417c82f155a05ac55c482f82e205b455246ff8bd2005c02f805700a615a434f801f1bea0f6c10f83d505561bfc927893506063e8456c8ab702d605c4553839b15a51a8e00b805f00a6369a1bcce411b663f0471b92ab1cb9082634f8017079e179c1ec914323c612b4a4487c309fa0d443a0911102322c7c09f8db31f8239946e58e37066e0d9c66b41038d3e005c02f80550446179c2f482210e8612a489d826b056e0ef43d783a70f8607442cb408f81161a7c00b805f00aa014c02b808d1bea11d40818493011e08245628e270e8609ac149c7c3056d0826249808b002e11d48f3869f00be01540298057006a37d41ed83cf07aa0f64104874309ce13a488b826b22220aac3cc83510e820dfc6cb8e0d1b6a39ac71c81c105ea0cdc0f58b588413123c4018db31f82478c3e1866f1b9638dca41884f25c5023e2478df509ae36cc0478091091e11d48f3857110063f048a191e30cde39946e581570f8638dc9718367109a20b40d74103802e017c02980571b5e38840888103027e04cc1498e40822307b41048e428207005c02f805500ae38240298daf011611d48f3803507b60f54081880311ee)) (q (ReplayFast.packedGroup 6 0x17a4110807d014601ec03c80a1013e0bf42ca8c33117a141a047c6971bea088c10f822501ae11d4054805f09ae03ec35184d905aa023c12b8033087a0da437f82ad01562482047c697044a087c054805f01f60b546fa84d90d46035c23a8221011e46fc44582ef0b6e09d4135408f8152017c34b8df50d46035c23a84d9044a087c07d82d509ae0f6c11183d505fa02ac047898d124e24a4019408f81ae11d46fa86970152017c26b86a309b2089410f80fb05aa02ac047822305da09d421e84b11c8a39040198733129102ae1498275051502a606b84750d2e04446fa85e70bd201f403d80a9014e01dc03c859506f202b410486a309b20bb4055437987aa0f6c17e822115a22a9c5618adb034a141a06bc11101ae017c05683d500f60f6c03b82fd070a0de403e85e70bd201e42ca8df50442326c253850715ae029456545079b860bc46c344a78a52134c6fb8481092e39421c2c07d0bce17a403c859504422bdc5688af9158e02942d48aaa86f3035c02f807d1bea06760a1807d0339035e34b81111bea179c2f484d70d46136406b923500fa01ec03b80790b2a02ac17685290d363962176c225043e03ec16a82750d11035e6fa869709b21a8c26b80d705da030c0608369087a29e41de82b886d337d4112821f01f60b54351808f022214a431d8e111c8a09d6337827485db37d426b8d5081af1a5c6fa8225043e03ec374808f09ae0de406b81432251035e0888df50d2e135c04786a309b2089410f80fb0dd21be41bc86cf056a4b6c11183cf0bce0f541ec85e9044203040ee82ed0066035c3d887a70ace0d4c2c9837d0336076c10840d7879e0f542138de91bde37b406b847f14b50bb608882ed079e0f542138de91bde37b406b847f14b10bb66fa821f011e1364351811104460f3c2f383d507b217a411087b10f4e159c1a9859306fa066c0ed86bd237e0bbc17684a706d237246e38dc31baa37346e2847924750da61b48384894f2934496850714a50da61b183691c790e167118e271c42387c7178dab08fe3e9a1bcc69725b60f6c2f383d500fa222c17e871509f90d263378049094d04461a4811100fa12bc21e869714f208941118033114e017c6fa84d909ae48d4239858911760f641ea838506f2017c34b86b1075a05046f28ded04421c8c05b848d137229344b581a31b791c8e1ea83db05fa277c4e7848d1bed0eb606080c304160ae2088c08b1a860de46fa869702220eb402f84d90e721c8c02f8df50bce13dc27c81190e1e1a8c31d47398442179c11284f91ae204a2391ccbd1c9e11ec72043ad9aaa044608894871bea0f6c1ea84d309ae082402f807b00ee0bf41d680771b110eb603d87311bba4afc17880a115ed0de6a438df28223521c2f38475075a0d2425d84c10d2e0de47298723022238a427c86ff8bce35c437f84f682231c8c112822100ea49ac6cc8d71022204a2391c07b00ee38a49358d988d2f005c025805e86f31a5c1bc87228d47087c11286a286f3028c1bc805e8e4737d410f82251a961a8e17080fa8d2f352c23a85e706f2460431d46899c7e38849358d908c77087c11280fb05aa088c2f385e9044218ec01986890cc209d481f8fc10d164bac39988d912960a2c8df890f263213da344c5e7044238fc7208e090d161ccc33186b712962364149890f237e388417d84f68c77088412b86bd237e0bbc2db866304ea09ae71f826b1c4116de2f385e9207e3814135c07504d509d6024827486f3179c1bc44a796fe0cf494f43ad8116350c26083ad1bea017c05180a900ee247c48c43ad9bea179c025808f06f3050427c43498116350a176ce251f82399471b8dcb1c9e398c34a915e8527390409b8d9085173f0409b8d8a849f01243379170833b179c03b84fe811f087c11286f301f5022e6fa808b033a023ca438a4b09a65122104c4d70159023e047808b1bea0f6c2f383d5087a29e4104805f01060bf425384fd087a023c53c820900be020c6fa808b07aa0f6c17e84a728aa021c0ce83d909a6093c7108dc30926389c3d687c3070a38bc70f83671975093e045819d087a023c53c8209015a017c04380831bea0f541ed82fd094e134c17686710d3e11d43a1824f0d9e5154030808d05160a4c158893885270a4c2498e47069228aa149cdcd1a7a38e2145c0ad011a0f3c1ea87bd0f86109c0a480d715e9093e6c88d8d1b3a361c2498a2b03ca365c3e18d8e841306746fa84d9087a023c53c808b011a0f6c11183d5044a0824274808309ea2b144018a2100660bfc17982550526273a104cdf5087a023c53c808b0d3e0f6c1ea82fd0412179c34484fc833b023c6fa808b07b6088c1ea8225033a1d0c176824f087a29e425484e905fa139ca2a8a1d198e00cc030808709ae0f541ed82fd28aa286c50f83d9015a025c406880b21a2207c14591fd0e4635b46c68dc31c6218ec3df837b196d0a2e2f385e91afa38ac89593431ba106760ce824f849e37a20cec19d011e37d421e8a7909b20eb42db888b02561e946f2843d14f20894111803304aa0de401e8097101643448fe84f5051516de21e808f14f216dc03380631b1916de1ea843d011e29e41ed82fd0d46089411183ad006606740458df509b21a5c6c88e2105e216dc50e469784aa37d426c843d011e29e401e8097101a202c88290d106f24be4223898d26b9) (q (ReplayFast.packedGroup 6 0x385e016801f01f538462ea84d09c1b18048724e0b89ae13ea6bcc70f2821347e16780e901a5325623286011af12dfe5bf8c95062e347a704d3e3060116ee2dd85331c0f11342b44e05859e034a17fc25904ae0bfa6fbc7110e26196a6fac5330b7611342b342398ffe08e26f9c1c9038600ca6d7cdaf0605377e37785a89bbb20eca074dd98a7617aa36fc60521ca1b7a6eac60109fd37464238dcf906a07da6dcc08703ad1c1e28884fd0e0e36e2589c325162537360fb816327dd32ae1a9867d195507ce423883503e5334e6b18dcb19a60c341848c949b971fa46e4c3f92781371e3f58d509b8b01fc0e84dc38b7a432a6e0c4e109b6015c8e647fb8ff602626dec6cb0ea136e628884fd0e16196c3bf867f09b5219643284228b0317e42c04db38be236ca6dbc1b71f5536d62f883e51b6705ac1144daf8e260a7c17e46ed837a1bb26d5d385084d36a60b594049b4b007c01881949b43104c2144cb18a221d323b8c5390f221dc46584d9f8dc648926cecfdb06ca3faa6ccc5c70b31365e23d8ece9b2b0c941bd4d93817e364c02682348493088412482449b27012c05f4d9188ca363e30084f69b1b012c0604d8b86820f726c4c605023a13f26b2c605229e35948664d8783ca3ba26c2c07f22b5360603d829e9aff01ec7a741f98b5e07e26bec19f229d35e695e85949aef100c1c684229aeb1de4a014d7387f21f849e04d7187f235be3f28d508dbf047486646dd8de21f94351462d8dbe18b436e4d6d8c02249a6b5c77b03160d5a3e7c5d50f9d359e18c8d369acb06c408e4d638ef243a258ec4e3163a4c426adc2d10da92d663c08b589aab0f4c1754d518dde1f723e7c6cd0f9d352e302870f1a9508e642282389a97049ca084c9b84b6326a6a3c1bb1175350616683dc9a7b1804a084d3b80ee030a091c0f904690476091811c9a4f103411f4125824a4a02659c1211965335e82c8fb106c641aa0c6c085053905ee0bd818d0065332e0dc88ba998f24b42b74cbd838a453a386c5c30e1932ce08d8032899b133c26984cc99630ca43b04cab86a60d5402c827699370c9c0194899a1da22641ee4c9380aa4ad263ac081053d30ce166865a982325b48a94be3a01e135c11942d380f60a62068c0d105a52dfe18c831319552d6622685cd0add2d4e16686d496a3434c9444b4b8b9a4fca597c50d22a92c7628684e096370fec07c82e89627105c1ee4af987ee4e0a57bc1ad0bf208f257ac18b0add2b6e3c987970cb52b4e383870b0cb52b2e30084fc8e1b11942cc47098e121c3432d4ac780a64d62562c04526710e1602283848413130c1044ac380ce34f255cc21f28452ade033948e9553121ca484aa58092492253cc06f24b11c7e240871e94b71a2c9754a59854e4bba529c48d1821233e23d88ce949b019c8cf4a298032475a47bc77b11ed09ae49c826a822319b40884a25861a32ca18fc03b063d288e0348d3a944314ec9fd4a1f87e64faa11dc5f90475287601c9482943704bc69349e387d24e2a4f0c0452675277e039925293ab010497c42c7808e4a6a10ec06d2425056610e815884a7094c16349b983c2457237fc5cf0dfd1a8e1fc86a286d301f41b4498d80924be24c4c07526c1261e249921a92bb011c5bf494b83fa4f724a3c07926e5250602d8b2e927f021c98947018e3a1a4417a86d10e0124f610f90ee84630fc411848bb8c0a22ea283c67d0a0d24e621e8a78925b0174919492985664dc2493c08923d9248602e91d2923f087c1ff87df0dea1b942f585390cb5246620994269217430c11980cf222923de1928191127d234614491ca91831e4c3cb877e917b17c4a0748bb8832049c12648a7a4ae1372448c0f127f1222e0d1861690cf17d42f78610900707348fb45818b0208f2136c0cd007e09b23fcc5f9034a08f23d2c5a70bb11d5e3f5910a8e93181439cc11721991c8e20a937a8dff179437cc77b27611a8e3bc87d88d2f0fcc20993ea8d130bfc18180cf274118ee1fa938906a5188e1fa83b304d24e249d645e780b647449da45b78df61f722d4c51109c114a636587488a0f0154170827a894f19e4a4b43b78076198c8a243858a8e0cf40b9437980ce4b421b4c4ab184d0bb688291271f510a4e03d82ad12150a2e8c586010cea166c142c5330bd509ae33a84a30112115c8de91e684131a8415692db033b149c367414380f2056c0fd81d682230cf413240d7889a1342056d299050502a628684f8811f0d8c142408b8116023c6a140a1876e0ada047c08f014201dc6b840a1822237d4054847501ae01f40508441033a14a2050cdf5022202a406b807d0bce028472184d309f102866fa8111011e02a406b807b014201e403e812b015a134c05540ad8bce17a4088859507aa0f6c17e8df5015a13640a18e4f1bee372c2bb8c368287018423a8df508fe125c6c98d731c46394c066814313c6395206bc6970446179c112805f09ae136431180ad087a29e401984fd1bda37941ea83db05fa12342458e691b2e389c39b82f11446140c51340ad815a3944727848b1c7d02b60568e4308fe3902056c47908ee3972055cde51bde11e46f440a9811e1a5c0888df50446179c11280a900be135c0558c931b120f5412b9439143a0bc46ee40ab8d2e088c2f382250176324c1ea82572872273c6ee82f11b1102a61ed85e707aa) (ReplayFast.packedGroup 6 0x235a922d07b08f2424a921c33924770b6c1305067a0ce423481e8fad20aa07a41b18339072148de3b5863725b948d6823906d216648ce0248704a34f0ce490d870484cb469c132522f8672420a910c7a71c853af684a88d5249e3ed41b190629d673af423c8ebe9d633ac423c8eb2a17b488485e4add80422b72916c895089541ae7e090ab067241aa915c9270f32493a914c543254936ae1f78daa9d833b040f8849320cd3b067668ec108f207a476d88d51d39489623e81e5212a23547da5221a16a150c844521ba34e18ba909c8b30c1d48368218479207948161f987d8a40317b42fa9405251a183a65ec4131979432e0d1840b1fad1fb63f687da8b7316e486551fba43a08f28fbc3f32729459e28a9166a3eb0c941cd93a2a3db1fa49f2518d8ef246328f5c5ef1581477e8a885d89b8f0fcc6e34e758fd239d28ecc6ef23af1f9471e51d38b961b0426351cf8fca16da8e5c6e50da91df637a877d0fbd40fe1f482289cf70204a2b4d9f9b3e13ea3e7c3bd0f9d2d660c58b58955300ec5544a29843e28a2702c3fd1cf536861f88da091ef0fdc47b4111808a044229ec3e9286d047e08f8e04865f0cbc29e47118e22356a1edc3db01161b5c1e782e890b300ec7e0468980ea216217fc2ff0d1106a603581a89897067c6254f4d80fe3d32683c68725452dce21991de96e32dcc68385ad16e12dce2d885ab16e53bc62c48ef09b2b44e446a8d949ea340fc7a882f31ebd2b8e1f5822a8dff0704922427183161dec37f8ae304e1331e0c5877b198e35aa8d6c5f717cd29ce8d08a750b3e29ca8d1c5d50b8e11ca6b5c3b51ad546862d285ab15052ed60bb8bb4a33f17dc2fa8c1ca1ef03fc87b517b8bee2b328b6c4070ff1455604291c8a083101c8bd4d2781fe349a2cac6010b293bc604384728043008400b80fa9d0f17dc41c883b218e232c11f81370c253a067408e8702723bc26cfcacb08e518ee8aa904084e30fd4172863b06aa09c48b642cd8cb60b346cf515d9d8e4574771519587d608a28c6c3f90fbd46261848c98a30b0c341898c7aa3030f441e48352a2db0ca456942e584aa0b920bfc53702fd2c4e1108b12a0834104557516982f6430a8afc3e504550b9612c82e49cef39dc763915d88f63b4273bc489092a41ca354c43d0d5239dc23951558b6216ac55851178dae022a5dac53b222d2ea65da8ba9061a2e8a5dac31306122ed2137c26f00b60d5a8a2cbdb0b5a2cb2688c5ad19992dd65ba8b730b4e34425bac5ad0b3e2dd28a1caf115fa0c1c58a512b93960c4c4ed477387f21dcc3ef512987ee326c1aa835304aa05ea891c19f1fad445612a9114a23f03bc019417f864e05fa88bc3272581006600c80170251445612b82b69d0304cc0978e80a22301f402780c2a0bb210c11e4fd78bee504c11e4d3f9f863f5478090131fc63e640208d3e9dff17d4308408f80e2023a753cfd71dfe04e47534fd7827a04fc7404c2181061aa402f84730b1649b256acc2115a930c617a82f11fad2b566188ad5184940fe17a82f120b93086610903ea1ff03c411950f98bee101c3098843047d43de2069468a1df04e451550e3a0a20bcc8374ad586122b5286dc5f7080e505281fd03f15a13086189830d184141062d68b168afb17d42be503f860e2b3a7e5ce29243a2bda7d4c11728513e9e011801703353e860798f9f8a2613827c7c4fd0bd614d46fb4f4f881a1fe27a2d1b918d93d0614b871306010e861f983a08e73181420987389e7f1d8c3ed433f8ec60cfa793d0ff118d040e01e81029e17026442791709e130e9c14492ad0e4537166e28029004604a23aed0e50eb93a2e27a84ef098d39ee37b87750fb10db6190840b06d935f60c08e7a9acf18146be4cbd8c0632f21fdcd6718d9048e1fd81229cff104c81641f383e608f2727c3f3081e393a710c3211c4139d61f993ce9acf359c73a4e7b81ea08ba468c32b11a107360e688ba8503094493782809cef1e4473b4e798f2214e42c94e778f2a1dfa6dbc11d1b6e00ca73ad1b91a4123461d388d0867f058c19f4e7387160cfa738c5c321ed39b69f79435033139ae1ff8f0a8dbf181410f90ed127a439c36f45b787fa16da734c3fd07b939961de86cb057d38861f48e211c51398e015802502511d861fe86fb1c3e43a229ec53d0ec1397e72f813d027e3a12730d251056d397e78d81391dc1035e36685cb01ad397620793b89cb31ddc8744e55963a0baa729c38f10ca278a728c25504ae0ae2727c7e9271d38860b88e209c9b1bbc3eb4e4b87e61fa49c04e498eee370a723c4870d324632722c43b1c2e5092658c6ef19610c1615c8305057d38963bb8e249c871bd43ba87d69c831f743ed86e50dea3d0271fc40f073e109a6e0c6ef1b8138f63bb87d69c770f24866478d80a64a743c64e398d9a0afa71bc72307ae23426e7cdcf10790c1602783049c6b02440fa4e3386560f72717c67704f138b63cc81c1249624d46cc4e2b838218048fd4cb18e1e32c2714c3e90be205c41144e278806108a57bc40b15ed38962e787c89c4720ec114436d835a17e41b693af0479388687c833e9c3f0ba4172805525a5334e21f843b0acd2dfe6b18cd307f21de4a008b7e99a7334c20887688edb05ac745475788221d5a3b4c3f9075e4fa2317c76d0c5e1da270dc411143d38661fc8cab0fbd)))) (q (q (ReplayFast.packedGroup 6 0x20ac5548f851e2e0e1409c800b15890da685d8eef090e426a002c47524421a743d687a70d9e001400f8017003a0da4028875324560a7414f86ab15b61d0c39f8d5a8ea71e9c3d6924b000a0da402d80510d521e843d7805d06ae015c01a801724421a7423a86cf0ea61d0c39f82e711da0e0c4e98eef1dd60ce416d8c2293a7274c243806921763e2c79089d782722b124e9d0571e2e43bc84c48eda4421a74367873f0f4e1eb492586a90f5e235427482130602147c59a8b3706122a9a3a9c6a906ae11d4355845911aa11cc109879916722cec8358ebd09323bbc19c8eb68d571aac3a990950906429a3a9c4870932424a355cee91dc211fc76d46a98d523ba40f78e988d5307c40f58f8a87073adc827848720850da6002847524961ebc3d087ad0f4e0e0c379804d009e109c8c5922b0f3211d421388d506ae15bc1b486ab0ea61aa481e475388ea122c85d8f8b209e3af419c854919b11aae8358cd71879109e1b4909320ea122c84a4383800a488434e84750d9e492c3d787a10f5a1e9c3a18383009a012c027856f06ae0b9c213922b0d55109e00283830096488434e84750d9e1d0c02782e70f421ebc02683570f5a15bc00e801f24961e9c21386ab84e21aac36ac33706723e32355cc4318460b6c85e46a98ade42148468f830672151c6214427a4421a74367873f0e861ebc3d3918b09d21e44180851f0cb61b541e983cd084e2b521c1d2210d3a11d4367873f0e861c5c92587ad0f4e09b41c14005a4421a7423a86cf0f5a1e9c00286ab0de61d0c910869d08ea1b3c3d387ad000a1aac379873f0f42492c354871707071d4c46084e9100a48ac46a8063070623a6249803d20c62b0c7da4383a112422c82a86d10705230683a8493212920167b184931ead1d4e910869d0d9e1cfc38b87a71db63bac77688d509d21b4474e8e8900d60e0c9158eba87070bd4349828324c20e0a379c6f31d9a3ba42458ee08de71bcc24c849320f51bce842848f214d1aae3d387ad0d3a1e84910924b000a1aa423a86cf0d563ba484a826b11aa418c7da81e50ea61bcc280836303ca019c3a684f51ec60bc4561827f0076217c8278879241638ba3a9c4d309b21cdc8538f21217204ec01b8a2a8d5711d491087a70f5a1a743d0924b000a1aa436786ab093207c437984d309b21cdc8498e5f1e3642a4135803714564162379d2210d3a1b3c92587af0f421e9c288869d0d9e424c937874d11aa09ac27a8fb119ae41641c88f5b00ca21d417890368d571e9c76d87a704d63aec46a8e9d00e2488434e86cf0e2e1aac26984d90e6e1bcc7428e5f1dda4f7c1d582d91d6d1aae3d38ebb2496235474e836300e2488434e86cf0e2e3bac35584f50e7e3a2477084e105e204dc13f885d10d60c6c16a82db19263ada355cebb0e9a3bb426a84e90a4e0bcc7428e89060204bc56846a988ea1b3c38b826d0876115c2a086a908fe121c7778ee109aa134c39f8e851dd63bb416e86650da21b6c47488ed11fe20149728eb704aa38bc13b833307ea1dac174875318651aa677484830a22429a136c26d1dd211f4842426d88f2121c76640058f5a1e9c002826d202e146e23c8ff886d30da48428477214d0da622c847f248909c6906904e84db00143d687a704da40141b4827084db0014910869d08ea1b3c3d087ad0f4e09b483a909521363c5c335848b0a86010c92287430e7e425c84c88d7245a23aa136d031244211d4610826c84e3405c7fc848b201d09b634e84750d9e147c0a74005a4421a7423a86cf24961ebc3d3800504e209b429386ab0a3601f427086a90056032446046ab8de63e8228dc7a70f42426c910869d0d9e09b429384570876492c49486ab067219b478b80410a821c1442988ff0ed61d4c28d8d6b018a00943bf84e08a37274c611877f05be425a136d22108ae492c3d087a720624b6c7e480c71a76415c7ac909b1e2e018403c81dd1f5e0d8c13689290a3509b6925836304a21e9c78b92210f42077484d826d04f2146e355804126d909b60ee854106660fd40c591f51f0a27640ab826c84e3001423a922108ae1a7436787af0f4e135426c851b0d5624a471780f30e9a031c69d82708a3711d400284d924961e843d3851b05aa03cc81892db1f92031c82b909b212e01e40ee866506723ebc13083632269146e23a800509aa488422b87a10f5a275c81880c71a762b7495e851a93af492c3d787a701ca032480288c1a442115c21d87a10f5a01f48c580c50f32370c8898cc713ae276c1c489d28d5738741459042800b1e9c00286ab08fe135480746ab8f5a1e9c80b40058f4e1eb434e922108ea1b3c0028f2124d249c421d87170d56418c03a84e10e6e1bcc85c892907560b6482746ab84ae01ec6c086ab0f262304384874ca4e31c5c26982090e7e42d483190b905ba01d41d55269825634ec0978f62800b11d423f926900091d762b58dc30bca14d43ae86d507ae0f4c1bd879ca4d3488434e86cf0f4e01e47e48527201d001692587af0d3a1e9c9348fb103d215dc002835d1b02335a002c7a70f421ebc910926f1f6242ac92580731cce0e4443b8875224e434441688c3035e416400292b70e0a3f02937c33304f241aa934d2210d3a144436752598f32074292bc03724f1494e01d8096a4a3019c04b51a98d3246a2925c7a70f5e3faa924c04328f6) (ReplayFast.packedGroup 6 0x15ec231441f8d361cf436740ad8d1a02b21ecc04d1ba50ec68de8926870b02dc0a8438387f24f0a191c1a322a60e2c6e84267808a19b4133427185b63c2a01ac8010aee18dc2d9876b11f622e2007c079009a241a002c7a7000a00d400782ad1fb5003e007847524961ebc3d687a704e23b0484292251dd109c63d387ad001e09c4136c26d11823b6a138c0050f4e1e8492584750d96003c01a87ad04da1bcc13884e91d5e11d401e8493100a42ec831936b2296203482791270e0909c684690551d9a41d48a584e9207a3d5c01d936b04df213c38240358f4e003c7fc87a70f5a1e849258005001e1ebc01a826f08ea11e413888d5200909c63d387ad0f42492c002800f0f5e00d41378493064609c41598eae86471e9c3d687a124960014365800f0f5e00d41378479092609f484d90ab1f6e3bbc274836300e207a48c58f6509ce1e64178830104fe32e45ad885f016e21e45798319072509c63d387ad0f42492c002800f0f5e00d413784790a860c8c1388faf06720ec2191c7a70f5a1e849258005001e1ebc01a826f0a8619ac249832300920ce438283b1109a214c7d890d111fe13a43b58f2d0c6e0872191c7a70f5a1e849258005001e1ebc01a8e1d1f823adc27286d5231509be13e8475210a42ec853826f04da3ba484a88d509d223a4402426f8566413c0248705109a434413788d5212a1a6403a821d23fa0e0a137c705109a43447da88c306c601c484a936d04fe13a4178841e806b11d428086f3084e0acc156918b11aa15c401a826f210a42ec8278fb500920d8c0388705109a43448fe827f21720bc427a8f6284df122c846903d20ce3eb443a836300e207a441691af26d900d682a848b20c5003e00286cb08ea492c3d787a10f5a1e9c00780350b1609bc85d9063055a452c3558ee9209e23541ec826b03ca04fc032805b158a3e2a137c58b08ea11fc24c8385064616e446a83d903d209ba2dcc2b3054e3aea1c2c6ab055a415a137c26f055a38c4145426f893211d475d8eb7124e09ac19c826f00b60e1474c82130b7246da2c5c475214e42ac82c82ad22961aac77088591f82235413581f10e0a0f6402b885500ca397c9944035801e1e9c01a900e876307a41c840358f4e1eb480b87a7006a11fc8024035801e00143d087ad0f4e0c8c01a83b11cce39bc70e84990566357a1d8c7a70f5a1e840078323006a11d446a83d900e2492c910828b07623ba4853904f03ca01749888541072204fc199833b04f63e2c16a855d0bd613c42c590b887631e9c3d687a1001e0c8c01a847511aa0f64925869d03d2188424c8fc1262215041c8833b1f0e15743548473010617ac2788f5b215204cc561869300060ec2310c28b0f4e1eb43d0800f064600d423a88d507b201c492592210d3a3b8475b805d262215041c88333067609ec74c82d50aba1884354c58f23a118861458473010617ac2788e891dda04dc2c5c72507550e461b1839110ea162c8688632864742ec8558e7d09320a2c7774035a4961e9c3d6800f08ea23541ec836324420ce43368323079e0a2c01a84570a82162c1c881e91b0d162e43b887511f6434491b43d99f623ed46eb849905163a72191c69d0f421ebc9108475000a09f412e924b07b20d8c19143d984de0d5c8c083531b2a115c2ae83d90ebe17ac2c7879c8647492c23a92210f5a1e9c191918b006a4f3c22b43858d52084c5b3850316c90c8e9258339001e0014365847524421e843d687a70f32162c2c78cdd06460a2c01a845723a215aa01ac03500b61aa49b643239cce18842818cda801f0e1400784e908ea235426a800524961ebc3d087ad0f4e0c8c6eb8da30ea609ac718875d1abe01f402f475d806e2b0a3a9ce6f1bae07a473e85e904de016c02882131b7615ac5b1432388ea003c272869d0646005c23986d58b1617aa191c26b06450e1600784e908ea235426a80050d96492c3d087ad0f4e3c847928d831df63bcc14581e900d63a141c28f0f229609ac786805b02662b1477b438589aa1eb43d38f21249611d400788d51df607a46c187a11e4a09f41b18323006a01749b68f0c8647139446a92210f5e1e8434e87ad08ae134c8e88dc322760094273875c801f135400286cb08ea492c91087af0f421eb43d3800f0646014415984d308ae0b9c2a083851e4a3c5c7868f231e1e0ce4336869905b60984426885110a6434447388ff131208743b58ef30c7a051436d80c9144a0c44574441f9ec607a479643858646001415987a7070a01047e74385a44211d4191805108ae1e9c3d0924b070a40a42a091a6870b001415987a71f9d0c8e19187a70f5a405c243900487073d8c1b7c4ef21710da631b876a86471e9c7574253843a366c40d885c801f135423a82ad22960e0c1b4800f00b6115c269854104a63abc0f8901684a7094c01d870510a2215440d88130646121c0348f210272024a191c03b1e2e04e416c917284a70ce43368e851dd6098c16c804110a2214c9b688e7103623fc1ae8d9b0ed63a2431e93570db61c74776400f8d521b5412983231d323a1401f811126da214c007927e864700ec3a9870484a73ba484a8f8b1e4201a44eb400f8806214c47f882b109a19b413e87830ea635746b08e991d0a107c2a3838505b21dac0078157064618f474e836f237621c417782530ffd1d4e42a881310a6)) (q (ReplayFast.packedGroup 6 0x10ec3208695184e0b9c4e6843d08761c6c23d863705ba41fa38dd04505b642b2320c64108ea191c438871b0e9711dc803471b803e009c23a8265018610ec81d907f05b64b144e646958d2a41dc23d909c8d2b120423b907c8c83099423a864d0c8e10ec32086cf13d21a54522872523891a5600f8027018a030c3268c27028a0b9c4e68315061627744e8841106020c0c14f83cd1e5d190600f802704ca11d4061874b0e2e245400f802708ea0994061812b086210ec34a874d0f621efc3d38a450c8240ec83f8c2120ee19a416d831b0e36239443446418d2211dc7e0909f214641a485280490cde1b4438287550c812916850847721011a5600f802704ca11d428f80c2884f1a542134945948a26a40b8903e8e8b2a8c3f18a6e84cb09946af46259aa61682132c265090e360a136c43d08763fb2132c94504ca09b43a28a4b0c4925c6333897084db099438b89450c8e007c21d826d1d8e18943a1873f0d961a8c7728ee704f2199c3688eb512e3012416d946084db10f421d826d04ca2514323801f14961d0c36589710d4609e43dc8eb11d661f749f283fd150a11e45288eca950b3b54528c2db28c5292e21e843b1b0e11e42428ec892e309944a287430fad25166218cd68c4b10f421d915c84cb357c1328a4b0c4a10f423c84911da61e843bb8d4f0b41099631282650ae2357c66985a08dff214c47f876684cb2a5c21e843f21f618941328cd7087610f473b8ee30f4e001437f851312891bfe55187e314de0fcc3ed42658c4a10ec21f82650ace1682132c43d149611e476b843b087e159c323864d08ea10f4525847909223b4c36785430c4a2a2454285b112e20ef437f8ebf14a209946a68a6084cb10f423c84911da610ec3f18389000a3b643aa836504ca3ae41538eb08b43468454785a11509353e21e843f21f53536300843d087e491c2c94a4b88763a8a4a2c3fb128918965258d4f08f2121c21d8c431a9a18926c3cec309223b4a6a7ca4b188610f46c38d4f0c49361e5258d83887610f42498fec9ac3354c5304d5f887a10ec6adcff11ffa11f47544a4b9496335c312c61d0c49354e3bb8cd299af10f421d8cd71d8e3b4423b8edc99af10f421d8cd70906123c8394cd7887a10ec83b847d211d292e21e843b1496354a649c6c9098d2d768c78fe896a31064866457b8bfa2d72231c5fd0bd502ae21e843b08c615ec0558de908ee32e22bdc57b08c610fc30e8b510c3617aa5a8c43d1ab6004456a461d887e18742f5457b88c610f48028cd908f232e480b4463992610f421d8ff91fda379423f8cd71fe1004623a864d0c8e10f423180111ff640143a286cf0f6200143de87bf2002400c7fe8fdf0eaa124c75282b31f7e0ce4132401188c611d432686470862009c00f847d08f22d4480790171d5e00143db87c3205640a47f5866b0eaa357c4388859018603148f49025204205140ee8f9d1e7a01ac1b3857b0021357e7f582b3055a3f3c7ed8d9d0092485c6aed0d30e092d46231847908fa11d43268647000a1ec43de87bf200e3aa480990151fc61d1434a86cf05660ab47e18fd5009201d41b28b510e09118e23a864d0c8e10f421d8ff91fda3fbc3a286cf0f6200143de87bf1fea3fdc7f88fdd0eaa1a542438ea3055a3f4403a836508c64a226adc48b08ee3ff266ec43d087633747f684811fe5337623b848d1ffd336621e843b1ff211dc80248bf82d63dd2231c85f117e118a621cc43087a10ec66c4cdb892a365a66cccd91d8611fc7624cd9891611e47674c438926310a65cccb91bda335c8074a938a322a4a649ccd9192610ec30e8de521c9336621d8fee99af186c8724a93887a18145494cc7907a22b42a64a93822e13e2541c61112e717d454b46c7998e2a0c54985ad0a121b1c4b94cc78b3e169c54489710a121b1e05c86c69973187c700861921c9324e21d8ff8988710f421d8499090e41c261ec549089509c633482709867011c3378f270895162e95b874305cd0996336804904ca162a610c2ef05ea0bcc7aa8e7b20a52d9e03d8204825b04b40494b6580c604d424d809696b701945ad4a0580d200ec5024b638cc61ada5adc03b03ca026259dc54912ba0cec8834b398f0247d2485c3f112152b5656a9011200e12047fe45799f323e5c3068f9c8aeb15d47ca8579200515d62bb85751f352cde334869c95e7173c2b74ae981e624b256ec7771bf12b5656a9009090a3fea56ac49708fe3ffa568d223131929363318a5a93b71a64241813f149924e602e89392659276643a856a8ebf1a3409f87330ebd1c6e38d923893af082c06249d3826e142a486c0791b590de61798378920f45f487a916091db01bc942480183d22002474c35d0ae2050a46ac069007207ac04c48c1a446257245cc075121910a63dd842890eb016497e48718d364d2a42cc7430d9d2016471927c8fff493c70989268fdb4c7c04d47ad827e142a3ced25501311e2e02c93168ed72284942475f8d6e49d4928471d8e3a0eaa3aec0370276025a3a9d1ff0b711c6632e87188e7b1e542c946f383de16ca332c6650a86110a140c2f30da20a02355c699043a434c12746a987e61fb234ec2db22e118de31b847b090a3c4a31bcf1109223c52056c06d05e202b2310c07b009e0a9406145b98cc211ec8ea458b8a8619ac3b544638aea1a543c5442780e6) (q (ReplayFast.packedGroup 6 0x1896293819a8c3b38a4457854e8b4303c426e437d8822191c00f839f0512109487883cb04f60df43d382b88b17104c3b4423581e208d2296c7790a370fe41aa44ed9fbe3a842448fe488631fa41fd43978a26136a1cac21f21c90dee1928397081e0dea1b7c43d200a004423d901c86cb22cc2ec428192b2267c0d28984840b0014102843d087618443098501099229cc21e843b0a02324c36342658bee271a102ca7514e63bfa0cdc43b27ed0276159827880bf271c07f8a30800b10ec002805f08f212147f9809d03360e54102927683370014312839504ca11d40cd87f1274e009c00f91b90189066e21e843f03361652136c4132669066e04e801f04ca11d41ca80271a9e18043cc826d018207ec1ca801f08ea009c13280c101860ef40cd800500be121423c843b01921e7c3d390871f02151c546426d8ca6193421e8031004e051439c84ff03a21c541dd80b708224f841e68dae83370e5413284750062009c00f819b018209b439c92591a9d09b621e843f0b29066e132843d087610fc2b481fb0b29017e04e819b000a017c287836514c5017e136809d00be1b5c0458205000a354c1b7405f80be511404e826d040a09940cd800508ea009c00f802d028e03ec0608281043e08c41b7c0c90c3a0dba02fc09d04da081402f839507de4e1a1cac09d03360a061ca850f14c5017e04e826d040a191c132864d033611d421e8027003e0acc13c80c3184e21c436792c7028a017c91e858b143230c4799426d850209b21cac19b000a0d962d58d60850300142488364833700141ca847f090a0a040cd87e1087600447f9439588760a0421e8fec86df38342d0428183361f8400284790922122c21e80111ffd081613282b50409066e002843d08760274140819b040a0dbc1ca847908423f7a1cac4211fb9081623a8265004e081400f92b9018600143268647087a10ec36787b90f5e14b42b785990b410d9621e8ffe85030014132843d06ca0ad41ca847905010e5621e843b1fe612147f6436586ca0dbe002843d0876146c8024365800a10f42108fdf087611e47ee419b833610f4136828189223ffa0cdc43b08f212147f9409d800a027421e847909163fea04ec43d087600147f7847f1fd9001621d8ff10d2a1d2c34a863704ca10ec0cd871b05660ab415a800520ca4144836903510d21a7403a884d1ea643448fe8430800b0a0431b82650e360ad4159819b0d2a0e540029047209e1cac210809d0e7e498c824409d819229a2002c695072a01d4140819b0876001484290b510d21a744268f6321a247f41b74005850218dc132871b056a0acc0cd8421000a0b6c39586cb14d236ac506400588421a541ca8075000a099438d819b08ea009c00f843b20fe1e8480f809d06ca216c42f912710f24dd41c98f1d03ba13b21cac28104ca18dc38d82ad0336416c831872b08420ad406486cb14d10016140863704ca1c6c15a82ad0566066c21d800520a64144817905b20be418c33383390d561cac429897111fe18f43b34005850218dc132871b056a0ab40cd869500ea1a641ca885b043a00143a14395856a0acc21d91270d56413c1ca86408d571aac37f866d05b621a4130833920c9190682390350e5610849028a68872b449c21d87170e7e0e543209263208d190689386ab0c821bfe83f923320d9190689386ab0cda239416d9238872b420482488692161001634a86990c6e087403a91fd04ca1c6c15a86cb000a0e547a9843189de41ba1cac6950d3218dc10e807523fa0a04132871b056a0acc0cd8475004e007c21d8421118610c406083951e8e13bc824439583ba19041ca8877224e1aac336870504c2012416d907e8d57420c43490b28c830cdc19c8f8903f63eca218c14501923d743958a6885031c6c3d387b10c6e099415a82ad0566066c34a843b0c821a6435580750dfe1d0c42d9127050240ec83290830cd2490a140c63704ca1c6c15682b50f4e1a540cd82b30f62190434c86ab00ea1d0c42d912708761bfc218866710d23d1c81a904b209a1d541b284ef05024122434c2db049d1d0e8fe82830e86027487184ef1ea51d0e85b84ef1ec11bfe83f9047203e41b485980491aba0272355c6950c6e066c132871b05660ab415a87b10f4e190434c843b043a216c89386ab246a41fa355c6950c6e066c132871b05660ab415a87b10f4e190434c821d10b6449c21d86ab0cd20b6c130869d245e4192355c63704ca1c6c1598fc28d3b0b6c35546418876414c828902f20b6417c830866f00921a7419c87550dfd13b60a380c08337135c320819b0e8640420cdc6410c6e1b5c045826508ea007c21d843f0bd6066c28984eb215e3c7c15992db209221a42768f5e90d3010416c8d9b103a21548b8824f0c56094c829419b8a2610fc36b808b0c8217ac30084ed0c0a404400f8475004e099406086fd0c6e00c415992db056a0c0437d819b03b6393c7808f37025e2bea0cdd0f31aa60774018801f0422066c3bc8d3e8c831a5421d86408e331a1c38c463788ea1934323801f0c6e09e413b871b0dba1b3a38dc43b1fe21a5423d90108d2b10f47fe4637887a3ff400f802704ca11d4061864d0c8e10ec31b86950d9e216439b86f1139a1c6c16c88690282367a434cf1908ee3c4a38dc43d087640e47e0469588764044320c47b1fe118de013826508ea) (ReplayFast.packedGroup 6 0x576002850f043e17f42f5839b01ea04740ae90e70792430a1cdc21f09c213742f3822e86cb101c1f285ef1d0e08aa134c38f11c9089e27085e709b9081616c89108337033453c40e1800a039488f405f800a0f6401980e1032500c6018805f18c2169c62f405f8b5a168c633403196822d142cf8b42804f2dd4013402d800a19f4a4b400386e6000c8c340279a2634642d18b76803f0e6c96440118b6e1ecc8744005805a2a74013800508ea193428a89c7005a2a740cd843d003e254c0088a8d0bda00c454b859f21b603f427d836509ed00c60168a9d0c9a066c21e86011b221ebc27f4011803e254c002864d0a2a271c203802d153a004421d843f169617342b489a902c617bc74390c0803f001428a802d040a2a72002c02d153a004453e80050b3a173c54685ed0062232c41d801f098e09a200fc51514fa00142ce864d005a2a744e380110b9e2a342f690db12a6017c2e3801f152e101c7eb81ad14ae067c2b694070f52089a2b6c0110a2a271c53e80050b8e2a5c2ce802d153a193420385cf151a17b47eb81ad14ae067c3d18227915e27ba00fca9d152e2a342cf801f119620ec134401f9352007c11342698fe2193400889a90b4243041da83f90ef2058c1ab89ef04d2284ca00831515451456302822121c90e5646588ab278a4fba016d3bd0021007e3f0802d0ed21d12008c01f00222a74013c02d0e8a1a743f08768802317f49d9801f0fc200448728627004e0e5428a8a7c803f007c54e93b31972007c54e819b0af5007e326801f0022254c4d4869d09ef0c6455142278bde00c60cd843d0c2217642f9850109ed007e0168a6f0ada007c4c085ad1519007e1f282270062007c2b681950022254c4c08a8d0d5236cc7bf883b0fca232c55186258a1217622b6c64d0bde10ec21f8d530eee16742de856d1506058c28bccfd11950dbe164830284cb0f841c784228157180c2b14011a7e226a40558a9d0c4a00142ce843b087e089c2f780110b7a25cc28b836f0c221ecc465883b0c9a43040b1856c802302ac54e82270c4a00b421e8031003e10ec0ca826512d229840b58f6f1ee211ec23b8f771ee60044293874484cb02ac54e802d04ca02ac3128005153a16741b787bd19ba1764465883b21821aa64c0816b151902ae31280ab0fc24e7a312c625153a4ecc2e88a7c8c9b00b453746258e62189453e44c78a26131a312c02d040a09963128744840b10f40cd851909f6046407e8d910d8e1aa413282051192431c32689c6840b18442ce82048d531aa43f84731952629f2363c5cb1aa51aa629284c68af714042bd436f99b20dba326c23f081a28c2323c7f90b4e506a016c02d0c3f1fa42db43ed8fc216da17bcfd920460bdc79d402d805a1fac8dc89ee805b00b455183ed12a5186e0b18228805b144c016461987d636ca013c027003e130406043d59bba232a11dc3f3236900b60768a13005a281c30d897101aa066c21e843b04761864264423b87aa066c21e8d91251e13ec07e86c704762b8c4d4423b847620e2016c3f30fd24e04016461b94fa371c3268647000a21dc36787bd237118660a084fa8853199c924423ba18e08ec4c043d5833610f49d983d50c36187c27b43d5833615ec35483f32766186487283d5085108ee4e3823b152d194e08a88028c8335d473645178fc219021b2c51714f90a061b2853c83370a04288819b050116864a28a8c8aef0b6c13a4563822a2d42275c0d5029d131e21d85a086fb501c2b193ee85032a8c140812b06fa26142bb83ed862e284a140c64d0ca61c541be84c70502167421e8031004e10ec4a9811909f213742f986010bfa035407880f3153a13ac0e986c7138e2a5c4d4898107da06942e58da510be2a32363ca9d0bde1fc42e58641132e1ef443b44eb8b3a17542e787f107db284c4d48a7d07d6140c909822a86fb143c1be4395887a10ec3a5437d872a1934329871505021044280850d06fa1f84885437d84962a742ce85d91192431c53e836f138e17dc4f7837d14ae454c57b89810b8e2a5a1bec3ed06f90e5654e851309d61404140843d0876254c28686c70f7a0e543d990e521d21cc470b8a13132e03646b446c78e8a0dbc53e457987d60b741154577887603e426e44c7887a181409384f88503194c326871504960a044ac843d0876143426484dd01e20e549f78601128e254c9d98a9d087a2a8c54b85091ff6401c2bb8f968503194c3268715000a29f412593b3153a10f40188027087610fc28684c9130a046405c80a90c0224540e98569098e1f844c08a8d0af216b445f8280898f00c401381d3087610f426384c927662a744c091db0f7e405c363900e930b10ec4b886fb09b525c621d8e1709b925660028a7c922b00c400f843b087e36947838192884b0fc421247438bde1d0a472d16d21925132457c3a727e921de66e843d08763fbc7fd847b2011217e0b58f669087484c714436f88760dbc7fc47f18bde17b44cd47d989123b12320c031003e10ec21f87770c811ebe07e850121f11e868a884228ed318942db8e448e97396c6a1432382da0c8a3a1c60f116614f2395c8430c1d00b66e38e6b004e00b49e693d10252194c326843d0e2a382c879471b8ef21bfe3f494068d571dec2e78af48d3b1bbc9fe469587fe3542320d159032615b231ec3fd0de21f6231bc3fd2735)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x262c1898917125605a448d4239805e00740c982551f9e3dfc57a8f0481b325bc12b801d005e09540958351032608e47e78fdb1efe262c06c804505b20b6c2a08f052042135c26c900f1ff219bc5068c3308963abc7f5888d056a0504868901d24fa3cf211cc96f06a2095c12a82391ca20aec1d380bb0fca1db211cc6cb08e608e23d3c7b10f6a3942088c33d243604423b6c93101422594048876d1532257c2118315110a26844bb8a3d107614f211cc0a112ca00bc00e8193004a09543df87b10f7a08e449181d11eda476c7dd8fe7067a258a239c0a1074e39443d3847304710d464b783b307f20d424afc95f132a26ac504496f803a0094015896f07661de44b8496fa7e225bc05094030ba526be16e89ae9263100c2028931124628524d7c2db1df926ae4fe8a031416389c2d8850323bd25be01787771cd925ae16c8aa4929317dc8a9486587ca21946da4931880e100c4d9492384ae096420c896a8edb0f841f189f88d8f16b44e340d981b21db44b740d981b21b1c51d45d39262174c4918315129124c64988a65062e28024b2cad312c92656500895f071a27f24b2ca33148e0e3c4b24239847227cc50b8315144d08e611c8a01061e282a11cc30706162992050c99501420f2412d8255075e4f6a050c995082602844d583b9132a104c0508411136226bc18593d5137d02864ca8411141e28b411c89eb01420c244a74239932a10445168a0f058a29041f3840f14aa0c8410d84130802009401781d112fa068c4ee80fd1b7e08e24eec411145a103c52a897d034600bc012841303a2095c7c882f11e51028605b80a0937717dc693499983463e724cac25904b60fcc1ee808b0dae47b24c7c16905b63da24b5c11505f9028612b825501410fbe12c825b07de0b9488b83dc92ab1bec1fe82e4927714c430e49378442104c54e476d92c605c44aa46c782d22662324c6c71ab5174e1898319141511ce12b825b257509d61de8237816e44520e9c257003a009412a8e611ca1024604887e7273d03660b5816d131d02469d985c90c9200742e88457005e174c0cc87e704aa39b45a2809112d6277449b89951ede3bd47b480d904e902469d985d3005e172473685d1003a009406081d30c9e1704239864908ae066412a809112c625540b8823681230954048816d046f08dc7b8847d1edd08de7498e911d1a11ec74a87c30f6e3a3c19c8e96812324ac4c780910ed9074e9d985c9005e170400e85d3033217443f3802504aa25bc51d8a7103a626ec5448a5d071e4e7c060893b01223a7c3dd8ea083a729fc4b78025005e08dc0d281d3273e29c44b7801d004a030449d80911d3507e604881f8969714bc2a64b45803a00ac2db80fa96371b2c7284af585b2262a56dc3e91ca52b4e569838b0712259a569c963071a28d21a8c01d005e096c12a835306a21dec0ca45218a4218a2551c33722c607bc89a498b93f2257c0b4898a953b0fcc876436d87120db254bc3891c412a4e3c092c2951f0a2489c4a8d8f323c22054c60108ca02a2544c41323ed25b64b6823c950b0a946c04a838df62c6a2ffc5ff27390b4616891ca94fb14142ec4a79834a169c7eb4a75822e3eaa539c5a70c2129be2fe850f0c4d29a62fa89c6884b0ee421240298052008c4b84a638b4e219a530c77d044218142f5853509fa13e453089d50ab61f7a0c7c3ff031e505a530c4fd09f2275426d46df88261b7a522d405148a1fe21b7d28d0a9d0b8e164836f05fa43ac01682e28ad715ac72b856694af431c30b4a51880e292e6e8823c8c3b17c40b8861c948b22b44234a39891e145251bc37105a528c605980a7006528663cc81c11b31284e0218448941b00f4247806728cd281e16e80de940b033c029800493df124c98549e9a19a0f2411949dd946e05a44ca431d8d360c72462c06311891aa60ef86a893af49f48ce936a93ab1b4c352865a825b018c01b812c93a3403479d81351d5927362e886c90f89271e2f6861093531b2c3a7499f88a203d426e415d8a1e46cc10f85fd0ba217042e9815d0bd649cc27c8fab02be105c6dc41bd836606f4070499b8bee417430749978fc63f5a42cc67110b126162419362800b0014867490b800a242a4c0c005197925ce002916892e3001489442cd800a0b323b9c0050ee525a60028c9a82f700140bd4959800a3e3a4a9c0051be525160028db6923f00147204915800a37da383c0050e0d24460028d8891cb001456948bf800a3592092c00502490476002811c913300146594877800a226217fc00505fd129e00284a68dc70014371485f800a247a384c0050e111fc60028ada838b00140e247ed800a444a3bfc0050efd1fae002929281c7001407147af800a3d32165c0050595196e002865a8067001401947a38d1a019c331803b0f464a243d78099071640cc9a347af8cc648223d1c68d0cc64a423b4c1451a751d7603e84a508e646f42cd43698cbe0da4431474b826a461a3a2c05921bd0906042824106ee446a398c733027e1fb204ec04f01391b1e3638ea508f23a8a363c493090e3fb2354c03b00ca0262326c15b03f6013417645e7826e04122d1c2df184516861c48e268af707c4723456d80f60ab4933451593aa464c3ae44f780ce494a263c2a913ad10fe3458b62887b120c502443b82660b6c51c43d9828e36321cdc12f0409) (ReplayFast.packedGroup 6 0x11dc23c900d202a051c8818fe9043a216c474d1270f271c1439fc7b7204d08768fe821d204613bc79d4111818e11d43fb80510cea115c2a0873f028e403423f901523e6485481381111ef91cfe3fb8675018e11d402884570a821cfc806847f202a45bc88191f3242a3e6c7f490271efa01140ab81e11a911cfe34c807504ba134c26a901f1e0626bc131804104a6213479d90d123fa08062779022818f1fdc34c807504ba26cc7568793201a051c26180c71fee134c26a901f05ce3c0c4d7826315d6213486891fd0506408c188873f1939031e3fb89b31d5a1e4c80684c3028e11644ca88e91fd20ad410080c6936700ec4e1900d13663c0c09c921e938700ec4dfc13f243d26ce26a8ad11fed1fde80d87f720361a6412e827d08ea1224240847b090a3ab48068ff7202a051c4d98051075a4c8c03b884d1e76434410e49b3a0363c0c3fb847b09aa3fda3fbc6630fed26c693e8f3a8f271e4c577901a9357300452d4793a4d63cec03b87931e06243c0a0884d111a26347fb84bd09b23f2480f82b50cd22cdc16d8fe9008a09847be8339247e409a3c9cfa52046223c7fb84bd13564a540208b372606407c813831d0e6e1ec415a879293571a644c5901b0e6a40ac3d8890f204e2134981498b8e66346a0a3c699028e05147818f3b05b2010412948e991d23df41a492ab204e1edc80a48e98d3201d4326885b11364a2447491a88dfb1bf44ca807922de030c0609015056a07ec4c58fe8932b400c4ca82b5220640544d0c5990aea31624cacb5d1f351bf613e807d2062030415a8fe9132a3e6c1c0836316121bf481184e709ea403409b8f3a8dfb09f437e82f3134232dc80684e9060126867d2900309ee3ab403e87250d2604ac09e8f03009601c47fb8fc5203612c481880c1056a3fa44ca8f9b25ba216c4ccd105131926568f181fb202a262e9558f7c80e301f412e827d1bfa0a2c252901b018603043318913057208040388f9a89ef04fc27b919d28c925de390868704ae04fc24d8c35261e1adc801806511c23e6c4098a0501363df40ee81ed1e92162480a4973a2ea46a24b8cf431f3525be7be864d11b5145628a81031e0628147be47c583da079c7be8a051f351e4e7f4902b01921084686432d8f260cb41bf46bf8eee1f948eb86eb0dc21f6c3e283cb0d7e46c432d49638a6a17aa4b0c7772805257e1ff87de82ab115c2ab85ea801700f40aa800b05da203404c494f807a124c932493789264d22498c15706ce07840d7492d885a0abc4ec4295882a50e414a492b988e2e846368c6b16920f6e29e88b314c50b8e4a988ba852b105416482fd052a0ff417180e3044638ca171c3fd082a0b241ed913f05c506161f28883110a431c41d861703c608a2091c1230bda17bc0c28b9d27e22b620c2c41d03091e36116878c92471fbc4e6491b8b7e2a4a212c411084909a61f08268922f011c61e490d891a336a332c48b0cc923b6033925686a30fe41a847a7809a2432014c01b005115b6262856c8f430fe459c478b85522d9a3b6c1fd0f150cf624088ec84cf0cf4133409d8cee0272374c6e916a51c5613e8c4a8df30fdc4b942cd91ca0b32304c04126bd174e2e786f8830b18241ff8407030a048c3bb91d921d24f2c38a88830ba609943d0831515be1db462247a1959e308c3b6c19104691c5630493cb043e101c8638b490ff246f463546bd8a2646f435e8225044611bc07080330cb3115426e460b8a262b2a304c5ef174106162f787e1030a18249e791d907fe2e7c3f18b988c131f842f785ed173a314c1ff87e31aa2318a0c2c1230bde17b473a8b9d27a22b62091c1230e2a182430587e10bde17b43b687a107fe43cc9e68d5109ae318c1be9006824717bc38a81230cb2061438a85ed0f4e31948628af923b231546348c2b188a0f8c13447a78bde17b43d0cb9d23b22e7a32cc5ef0bda1e843d38b9d0cb22e7a3d3c21f237a31923d0c7150edb17bc091c319062e2e640918c248e2b17b4355ce7518c91966a1985ef0c0246f42888ab9173614146f64655843e46f2091d0e90df603e4091932705cd193e3008d78830b17b40c28c648adf0ffc5f193cc830b17bc2b785cf030a2e822b7ce7523b21ddc87485d2830b1ddc1ff8185229a15bc26c822e8ba72d1c59e8315166911ce6b5892d0d55112e3d0861087df0ff437d939687072554507434780820d1c8b8435184b609549ed40d992aa0362172c02514d603fc4aa80d913ce0c544e5425980e247f481191f1203100963f483f301fe096412d80251c020f72012d38d0caa193c38a840f126e03fc12b8fdb204a0bcc012802f136228544e7937f03a226644b040ff88e61f841c191b913d502464a7809101fe0d4417287e10d2a112a172c0ff14d60c6454f835107fe03fc17280d922550b9637882e486a303fc1f7812b06a111ce0488a9887df04ac6ef87e5168903fe6e380ff014210441f740ff926e270c49b8a2d0caa193c38a812b1cc6095c07f8f3105e63ce2225c7e107060fea1ccd4410fb90e0e54f87e314d50d464aa85d281230e0c04842bb8f3e43a211cc3a91c5908de2d2886683a70e6454740d9814203641de82371ca21b2c2e940d984ae0074012802f04aa00ac4b780d903a603ec1d9819304721e9c3d587bf0576030423a83511ef63ddc7b48f7d1dea19b432c930286a3)) (q (ReplayFast.packedGroup 6 0x18479d8f7d016a403426a8f03007e06847ec84d51e06033409784b50cea134c80f8a07102e207447788550e02408c43882a704c63f320d0c4d51e061a64269901f05ba094a05ac0611e7601bc33a8f7d0a0204dc0d0869b049e06f402884570a8202d47ec80251f9a0acc494809d0d9e0c7416a83330ef61c5c80f90270c5e18b447388fc816b014405a41bd9efa018479d806f026e093c2808ead02a200e4241921f1fb20a4c3e18fe9018e23540498aaf101a18ac10691271bfa06f2149c0610a0205447568f7d05f64052127c4591bfa11d425e84b91d5a405401c921f03da3f6404a880d1016449c8ba845f08ba18ac2ba81bd810a45249838fe925c23f320d0c0610a023caa05ac29325b6053c15692db00f61a8412b8d81018a0ea40de82108127120c3a540619efa068403f8077010602047cd8ead20063f6401c8061016a405425c9207204e1fdc01c80b5202a0cec4ed8093201906867be8dfd03423f349838fd904fa400c1278075202a12e4988855f204e0d4415982b11d5a3fa401c80c70676024c806839b1309024e06384d51e0604e4049839b902221e43de933120550d460d08fcd00ba093c80a84b92622155c6fe93071fb209f48018075256a38bc16a835120460e6c80684d509a61da4781901f1d5a04e438e439b9fb2408c16a8dfd08c61c9403a8fa5075614145bf43518972017433a841f25b21f0c81580c51fd2032475680c708422cf2127cdfd03423f3413e824f200509f625191e7237a4c42127c1a11f9a093c7568dfd260e3f647be81ed0072019c2439210849f16746fe93071fb20174159828b097a031404e876920064c44806847f076a37f41459003097a19d47d29023083e1dec3e441a19efa00947ec824f201a135427484b51e06400c0d0901504fa3ab415680510ed109f616c8045027207b40348ac50126409c406912713c21ee47f441a185b201141498ead027201a41a882ab1fd2031c0d0424f9efa00947ec80450cea093c13e901509720a4c756813f06a20aac7f480c7066e0e6c2af845700ae3c0c16c825f10a2215440d881322e50e6e7be8fe9066e3ab412e902706ae2b145568069041a478c801435185263ab4350829f0f6e1f0c1ae90271fd2031c9b6427d9efa00947ec824f04fa0bec75682ad00a2030a17dc59d011a04fc24c81ed15ae2abc155821684fb16747be824f008a11d425e84a31d5a400c09f81ed00d2261461a8271101a408c80f91271e960bec39b82ab0c2a3fa45558ab306162782127c24f202a09f475682ad023239ea13ec12b0a020114046849903da054c04d84d9101a407c8938b36849f04ac28082931d5a054c02b84d904d6407c801866905b610f2102c9951fd104464879002818f07c40f59015242a3df2038d19724d900966fe80c72006044475680251fee0a2c80d824f201a1ccc1a88f3b09ea408c1798071025605041028f0280e300947fb81111d5a031c80183511e7613d4811824f201a37f4145901b00a2129403e825d04fa0eb4038849720290d460888ead018e400c6fe80251fee0a2c80d824f201a1ccc178927d073604dc42e8f0310d6136418d82b585b6407a127c1111d5a031c8018dfd004a3fdc145901b0d1a198c27390230e42093c4028f3a804b009415a900c804b009479d80c720060adc0128f3b02223ab406390030d261c941a8888f1e06012c0a08fc5203612c437e4351804a3cec063900302223ab46fe848d0916406c80a918b0b0649b2197c4f520050ade27a9022856b009479d824f818e13a480140258092031c801806d056e3c0c01281370c124032012c1111d5a0adc781804b00da0bc402480c7200601f43af900d14a6406c3818025049e2134428881f10d6179c18d80cb0e5a1cd480f902b070619c43d889d5065e00ca012c0c72006044475684b123161804025827d1bfa0b6c80f86710e6e0c7415a85850bd63fa480a85390b1a122c4ea83810dfa00941a8827512c91c0e806806d05e2408c8fe872510ba23c4381475f856e3c0c03680c720061826273902323fa216c8938b3709ae407a15bc66f03530b6409780cd068d04460639003007604447fb875f20361a7c3048493091e4054806912509d23e6c79d82b7026606a4781460982223fdc337803b00ce031c80186091e060adc79d84e9201a04fc50642b782660ada3afc1111fee19bc01d8067018e400c24a89130ebe0874811411180ce031c8018111203625048fe927d204613d479d49418076216c89384f7a6462cdc141cf0309b2407a088c03b00ce044427b8f3b05e22314406880b224e434459b8283203e18ac26c92e51e0513de063900309d213d480684f7204504460639003094619d434f806702223cec27484f5201a408c09f849923fa405443089411de2204c7be8a1d1f3504464d790150932044480649af818e400c251869f00763bc47cd8ac30fef1f0c7f442b7818e400c33782b7166e1fdc80f49958f8640523fbc4d7141a403215bc067109a2154868881323fa2314811848f043b139c80641a980920bc49ba80cd03522132088c0c7200613a479d84d51e0604440a3c4e72045044634992d6818f09743fb80c708ea0444756803b090611f4243900d1fee405426a8675242a3c0c7be81390f863ab413e8fe9056e07ac4388a2b2045044606387f70d3201d40888ff70092) (ReplayFast.packedGroup 6 0x37f401ccd6d261a249a01ac33d1e75000e030901b007201c4801868b01b615c40019015090a00d425b900d0e6645e445092b0806b01c480180612036000c80a848501b615c401c80451f9a1a0c02e8f7d262200d42a0892d1fd207bc05a85b3054a22dc4b98fd88007036c2b880712006000c79d803900ee01147e6868300ba018480d8f7d097647cc8bf85bf204e031432f8137054a40347ec848114b647fc8d440db80e2400c01c80451f9a01740018f3b00c2406c7be80db097647cc8138137201a1ccc240812c826f1da40a282af054a45bc7f48fd913723e6a096c061203600e406d91f3204e197c03890030d161adc0228fcd0d0600e406d917f0a8212ec0018f3b00ee01747be88db11b220a40968279018a030c94b833303ba05047cd8f0302ae00fc0b9412d807201147e68071025a400a06dc071200600e40228fcd0d060174030901b202a121406d84b7201a1ccc09b81a10d7604b446c41a1a0361ccc8019015090a1a2c7be81a11f3615d44ef81e3114223846629027085a08445a141a184f2406c39981a123ba1de43e541a1a02a02e40d08fe903de00c45a387ef0a41068605c842d204e151c6318923006104de030901b0072036c25b900d0e6601c48019015090a1a2c0228fcd0d06017409b82af085a09dc81382d50cbe1acc46c917513be3e6c8ee812b0e6646441778a3702ff46ac7ec4137a0361ccc80a84850d76236405a812d854a243c7ec40db808a3f34988803523dd02d689e8278806b01147e693110a8201c480180612036405424280031e7600e403b868300ba156c813865f0f960abc95c8279018a3e6c19981dd006901c601c80451f9a1a0c02e825500063cec030901b1bfa13d4252859b0eba408c35687211fb20bcc038926d09e64aa429b812501b61f2a038c6831bfa01c201cc0451f9a000c79d806120363df46fe8ead007202d40969003026e11d424e9311202a155c936413789d23ab47ec80672036403409f8097101643441bc82b6825b3ab405a8fd900c2406c7be8039091204b44df900c825b018480d8f7d0072134c80f91c3027204da05ac06120363df401c80b5203e04b480191c3027e04e4806813789aa3c0a096c061203604dc8118687016a407c394865d008a3f340018f3b1efa068427486b7201a2384409812c826f02d480f8061203601147e680031e763df47a582a31fd20cbc244868b120a235205ac0451f9a000c79d806120363df405a90231e960a8c7f481eb09de403424d8730816b018480d8721016a204c47084d3267a403205ac061203601147e68f7d016a04b601c849b027e30d450e809b20063e6c0f593151fd101160018f3b00c2406c7be8045025a06a480f813711b6449c99184d91e0504de756901b026e400c526817f201a1c8410041379d5a406c0d084f5026d06a675680251fb2406c022825d0e522cdc42a91271026236c0bf900303422d8c35486871f36408c7a594a926ad068624d84e9201905fe244843e825b406c27b912711b604b480f872902fe06f4801417fa03e406c27a81a0825b00947ec86631bfa19ec269900d14b6400c356875c8007018480d80031f9a198c096817f1d5a129425b9003201a0cf48ff8a5a82ff04b423a80031f9a018480d806302664d540bf8282826f408c343872116c504b60018fcd004a3f64030901b1efa011409682ef05ea408c09b901f0e522cdc89388db03523ab4099817e83533df40228061203637f48cc8d7f1fd20d740de90031ada06a49548f9b204e07849b641bd8cc61a2c35a41a99fd2018480d8f7d127e2a8c80a417f80c2406c0018fcd1efa011459b885510261ca40128fd9118a287498e849d1f36400c49f9014826f000c7e680612036198c26c81a91e0504b60bf8f0309b204b480f90030e522cdc16d8851224e21ac46d831b026e403427381a18e32408a0bfc6630351055616c8346825b1a2c33184d9203e1ca4a1f8b368007018480d8f7d0006000401f80391e063ab40aa8fd905e249f442e886121a223c445088d9025a400c19e84d520190556341805d01fa37f4152807b127235ec58c9003203e1a9c811870102fe23d423a876a80071a0c02e80fd00c2406c6fe80031d5a0554152807b12722c6480186a700de408c0bf8475250a25d444e8f0311e235ec380901e82ff0a943108ae927ad05560018ead00c2406c7ec82f124fa216c42e886121a2206447888a111b204b4801833d201a134c26a901f1e0604bc0668a06825b018480d86831bfa1d7435290230e42341a06dc07d055e4ae413b8279222230e40bf82cb06864e62001c68300ba018480d8f7d1bfa04cc06381eb03be07b47f48f9b202a000c7ec927d10c2204c5b29251201a11d4244815509ca400a001c37105464c540428299053e400c17786850912000a063c0c708ea036c801849f0e62403206dc0c708ea4dac405917500c64a12063d36b101645d44eb8fd9026637f498883b12006470c19e901f016b134c80640619efa37f40308f3b016a400c251828b1d5a00e409980c71fb200947e6805d04fa4c4404385411f36077c0ab8ac3143a3fa440682b110524a2c71740c79bfa0a2c75681330072018c044826b04fa015c7e68f0305b2033406d810505de24d41558fe9018e2784427936a81b7033401c882110462064893880f01b6097c0b4812c816b))) (q (q (ReplayFast.packedGroup 6 0x3f34331804108ea00ec047d1d52005018602080051d5a000c03090270aca24941a79327218a02f40cb4061808211d401d90030d16001475684bb202a01847cd8f431142238448140618d060014756804108ea00ec801868b0006016c6fe815b00f207ec89880cb00c23f6415280bf04ee09e4139812b05960d041ee837704820b4c79d82ef06e501860028ead0082000c0ad81fb00c2409c32f807908ea00ec344900280c3159442b403b800a3ab46fe828b094a010480d40059bfa018480d803b1f9a023c7cd80052006021c13e40058006018480d803b1f9a4bfc7f48dfd00b6023c7cd8a591fb2019c128815b242a40540f8825502c637ec6ff8435090e024c79d807f140a001478180cb006e4d443fd857b26ee203440585710ae62064868921706ba0d841af81db02b2090c8e89311096a403409d80dd01be0fac16283c6812700ec7e68061203637f4001805b011e3e6c52c8fd9242a405424392ff1fd207c40d5813326b62182047c00300c2406c90a901500763f3497f8fe903e202340cf8215011e400c2cc857502ca3f641538b42811f000c030901b242a00ec7e692ff011a067c10a90151fd207c433a805b1bfa128c13e826b247e115c0118fd9204e15041c88333124243140c9403b8006016c030901b0076400c13580708077000c030901b242a4054243806908b200ec0478f9b0aea079c3ce408f804a3f6412b800300c2406c90a9015090e01a401d808d00b6056c8a480851fd200cc554808f01962034405880f204e2064893881f115248fc25a900d018e3cec4e88093020a142c315830b22e1031e12b8a051e063a0c980408f8cda00ec5548339266d01860478fd900c2400c0208475011a000c22780c7201a04b47e680db026e02040428fe91e7627447cd833d230627d2096c08f1fb2018439d9002818f010423a80030966135426990151e06407c0638fcd288e077409640c789aa0104259844f089a023c7ec808d0006016c06d81370046021410a90d90329023e020847500061a3404780c7101a202c8939175089a0514259849f09aa134c80a90031e06407c7a182631f361db47e641458082031c40788a908ea403439987ac818f031c05a412d83ce3e6c0ad805b089a135486c9156818f023c020847500061a0c1a288ed1e06113426a8ac7201a07749b1408f808211d47f486b1011a000c0478f03018e3f6415f868d0f4623b47e68813264e0512063c037008211d4030900300d24d547e680db0102021479d8f9b03ca031a047c04108ea000c047812d00c30224030408f8d6202347f48fd9057e1e8c7e68255264e35ec813901f0cbe1ca404780ad1f36281479d412da0063fa409680db010a3e6c0f281a9037a4052096d0031fd2095c09690230d160104358808d1f9a0b0401d8f4b1e76024c0d4900d0966405206dc06120061a2c12b804108ea000c34181371fd2036c78180370272461a06dd003011a010435880db1f3607940d081bd8d16010423a84b309b2403480f89051309036e001805b02b600cc0d490150ac207fc06d41a9811a0104358859d03431354267414591c2218c813412d8d16010423a8003025a40540f8914711b223848ba88131e8648c49a88f9b00ee3cea09bc2a310e904b603480410966403438f86570cba0a0a03bca051e050186020849f201a018425090150d5a11d439882570006016c0f881e71fd23e6c0ad894b06e200cc150911d113250b2030c041093e403425090150d5a11d400180611fd21cc40f38f9b12960dc427882a126ae4332030c041093e4034250901508ea07c439840418006016c91f90270cbe01840208ead00ee3f3401d8705224e236c09693b5203e1c6481181450d7647543938136828b122424d8137843a400a096c0771f9a0184001923f204e0104756803b0e0a449c46d885311fe0ce42a0856106d2127480a4077800648fc03083870d624c442b087ca808301dc001805b00f601047e6868326220a9413c818b01890106096901500ee0184001923f204e197c6fe81370082449c46d89030762400a020c003247e409c19c870504c2010478184d9056904de001923f204e018419c865f00b64ed480f923b0006016c9da901f025a405491f902710a2449c45488db12061c64801902309ea139c79d900d0e52125c4e9412d800648fc81380610cbe016c2b09311276a3f3480f872905b60ce41308851224e239c46d86db0c6a1ad203bcfd9000601dc2b09311016b00947e6407780c20e1c3588003247e1f2a030c003247e409c32f8fe900ee3f3412a931100c215042b082af054640547568fd9093a019c9a3891311b2237c470902321a24484409927d11da3cec78184f5140a1f142ba85b280ef3fa4001923f204e197c02d8077016a00947ec82a91d5a00ec0968561276a407c59b872905b6214489388e711b61b6c31a86b6825b01dc1548ead007602d40018dfd202a04b47cd806503ce4d541388282825b095c02d815b129607f4042837103ae00cc30191d100b6036e5149156816b01dc0388dfd05523ab424e8489202a00e48014077804a3f6403b8ead0006016c06d80b50ac2115c3e08e42816b000c02d9015016a3e6c755894b265602141b886432266115c301855d0e79036e0ee83b70752493c80140b5893a079c59f407780061e2c038c0251fb101863418874808b) (ReplayFast.packedGroup 6 0x4fc756406380123ab48a48f9b00ca000c7fb848f001600147be8047012a2034882895d018d002e0048ead000a3df40f581df1fd245247cd4009800a3df43508dfd256e3f340058f0300123cec0318f3b1e06403409880031fee0334337815480c7000c7fb80470986216480f82df1b36018c40e900311d6139c46b902280c70b7c0018ff7008e286c6cd8479103a405442a87b704ce409a004c00b1e06000c7fb8dfd256e3f34337807b28ae1a846c080051efa3d2c8118009201a130c27488592006407c21488d708f223ac80a889500bf1edc48b902680130b640018ff7008e04f439280092006462c258925d1c5604640ee81c11f36055c02f90150f6e409c2a48d4880bf122c965400b80063fdc6fe92b71f9a19bc03d94570d42360420a835d000a3df4025804100163d2c17c814105fe40c496d80bf200611d426281b3202a3e6c039805e8083130c613400b9e76012c03d86a11b02001480680410016400c8c584b1018a0ea4926400b9f3601ac0018ff71bfa4adc7e6866f0d4236041ae807b000a3df422c847700be405426284c70016031202fc57516e5002e6fe92b71f9a00147be821100161cfa020c04b00063fdc6fe92b71f9a1a846c0807b000a3df48a48fe926de400c23b805f0406010202fc04b00063fdc06284c500834aac80a400b80063fdc23b8348800b1a8412b80031bfa00142b8806f00163ab42b6807b1b0201348c5901528ae10542ba815b03f61e9c4a3837500661ebc86682cf0bca0f74069822d00be0d348ab400b80de40340018ff71bfa023401e848f00163e6c03280411f9a4bfc3a293271fd2020481381e513a219ac7dc80948083002c7cd806f201a018c0208fe880c7000c7fb866f091e00f47dc8b5a801701bc80686a104ae000c7fb8dfd02b64524042818d1fd21d141778fcd0016400c8f1901503e2018c79d8a05063e3c0a031c0031fee123c01e8063026a28e404c8f031016014c40f925f0065002e6fe80850e8a3f348a48fe902b6000c7fb806f201a123c01e808d04ae11640348a390a2a3c0c79d89d100a6002c04b84c9101a07fc176406f800a1a840018ff7017a3ab401e806f08ea12fc2549015200615d40349149010a3fa414f81f106ba24dc04c9027102221e403bc3930f621084815406f817a3ab400285710d42000c7fb8dfd10b2249c80f900308fa01dc80a87b7204e02247cd80dd1f9a1d14040806f1e7503760018ff7007a1fdc1378b5a81131a8403b90150f6e409c05e8ead00063fdc0028571124e400c23e88591bfa452404287bd1fd21d147e683390d46310203bc0bd1d5a000c7fb80050ae2249c801847d0d42216480f82571bfa15d48a48085031a3fa43a2808903e23f3479d944700ed02f600285710ada130c8c59015001e15d2002c005017a037475684c30f1503760018ff722923e6c06d889322421f0c3dc9015204e124c0f385430b65036e0018ff70f861ee480a8987204d02f60018ff7000a4bfc7e6804922923e6c05e8ead0ada1e2c80a84750962400c039845d113644148be80c78f72409a05ec00525fe3f34806804180063fdc247804922923e6c3df87c320561ee480a860d204e079c914400ba01a04d407e80031fee123c04680c6800b000c7fb80051d5a002c02080bd201a274424780c782a22b5a05ec0411e76002c0028ead1fd21a840448935031a0a6c8018f9b03ca000c7fb847d18b208e459f40898d42216480f8fe900063fdc6fe80bd200602246b68927249e1d1420a8fcd018e124c80a91e30ffe1edc2c1855925920f2c1eb832b204e4d9419c8f0305d6168a063c859203e018c001843b1fed02f63508859203e01be0018ff708fa00f4462880d1016449c8ba886924623f349a690228083002c0028ead0d42000c7fb8dfd01023d2c73d874520463f3401d900d09d22164801901f08fa01a4348886922ee118201dc0031fee123c09f894c801700147568fe904ae000c7fb8dfd08ea00ec80184ad095202249279015201a1d141ae81f11f9a0104447813f1e0627bc502805310163e6c10a882d00ca002c0d7404180063fdc9b390271d5a07c480689d113de204489087b1205618342da403b800a3ab4034847500063fdc6fe804101023d2c3a290231f9a1a4401d84608083001423a8041000a3ab403484751fd2000c7fb84bf202a117444d88a3220a20544c38aa9204e4c9c7e640419d5a01a40018ff7007a274492a8096800b095c03d804d28ae0bbc002800f02b61e9c23a84b1006604ac086900301963cec037924108b9001603d94570d42360420a8dfd256e3f347cd92c906fe001423a84b1200601cc0204093911e3c0a020c0031fee117401dc99911350016026825700f61a846c0832b00660f5ca2b84151bfa15b480a80031fee4b6c06280052006462c71587eb276d001622c84790b323162001cdfd0006016c0028ead0076400c020901b0cea485425e9015247e409c0498fd90d424adc104878b00f60ab414e8d811f9a40347f480c5001e007c50c833908fe15d467440938076000c020901b242a40540028ead097a024c00785750b323e6c0128fcd25fe1c547f440938082406c0028ead00c30acc05a404180c23f340028ead008212dc80684bb202a11d401d90030d16000c04988d922ea3d0c19e8f9b1e7600947ec8257140a262c781409380c2)) (q (ReplayFast.packedGroup 6 0x240228fd880bf00247ec80031fee017c1528fcd012640540018ff700be00247ec82a51f9a0aa47f492ab1efa001480d8d6d124e01ec030864d03f6236c1ec86bb00c71ccc806406180063fdc80a82a51f9a0aa47f49367204e165c29c80611332236a030c0052036000c7fb927b0d76408c39484a7203d017e80a803b00123f6449385711ada01ec12b80031fee001480d86611bfa493c49a835d082a031406181c11c56007c08c8f9b0b2e3cec035853b16e600cc7be87eb023d00ee002901b00063fdc025804d009e3c0c7be8fcd0a8a25aa004c03b0012400a020c0052036000c7fb8661135500ee020803b1e7501060018ff7000a406c3308a5300da403448981468077001480d868d00063fdc33084f52046244c39080011f79002e88286728013000c7fb800520361d4c002901b00ea4a12002c0051fb202d401d90150f860024756803b202a4b7c7cd80411efa055c0018ff7008e002c7f481e116761cfa020c0091d5a00ec80a92df1f361314005805f000a3f6497f8c491fd100ee0048ead00be00ec801892904aa002c0028fd900063fdc2ce80411efa4bfc9938067204e15c42cc866b0a8646a403c815b0f4e226c0719105011101060018ff70a8a018434d9023000a3f640048ead00be00ec8018699009e002c9018f9b00f2018c037806909861da402080c31e760bdc781812b033501be030869b20460024756805f0076400c00580031fee15140028fd90d32480c7cd80631fd201e40b18929013a0fd4027902706aa19ac4ae8327064a25a487e888d0ae245d403881db2462030c0858f3a80c70024756805f0076400c00580051fb2000c7fb842d00dd01860048ead00be00ec801800b000a3f640018ff700c24bfc216806f1ef9018603080630b3a0024756805f0076400c4948255001600147ec80031fee3fa403885710b3246a444d889f220a448403b8f7d264e056c3d3902701c619ac2a1808994263c0a03bc5450de501c60048ead098600147ec805f0076400c00580031fee019c7be806900df230481340699fd207bc80680031fee1514023800b088a18343d8902a80cf3fa40028fd900123ab402f803b20061a64494809d07ea002c0018ff7264e409c2a188011f36050c4a392ad1625018e0048ead0b3a017c01d9003013a0ccc00580051fb2000c7fb8079014e3e6c2ba85992356226c414925b1efa4bfc5b68fe880c3017c33b86cf00123ab404e86dd125100ee04e89290cee09548c5869f09621b3c3b882cc8017017c0048ead00063fdc23a800b202a122c23c900d20061a7c01d8fcd0cee0674888405f80123ab400280611fb1002e23a80091d5a00ec7e6804f0016400c03e869f23460312005c7c300763f3423a80031fee11dc806800500123ab402787690cee21c417b8fd91fd24b7c7cd836307020c04617400980123fa40018ff7000a3f64005805f1efa07b4033894f018d017e0048fe9000a3f6497f80b480770014038400b840a00260028fd900ce000c7fb803d00160024430881311422adc04c901503ca3e6c8f180688017000c7fb803d000a3f6423e8493091e400c80a900d23c613a40058f9a801300147ec806700063fdc01e8009111a225c40a8ab7013240540f28f9b23c60442005cac31e7500260028fd900063fdc01e80091f3618cc2234009800a3f6403380031fee00f401d808d0012400c03184e713a2025c405881f201a3cec0058fcd23c6021c80a805f1f463df202fc255000a3f6402c815b0066032c17885e68077002480180051fb213d4a3290228013002c7e68255000a3f6403380031fee00f44618989242e3e6c177835d0076228c40a80090132025c7be81dd025601640ad805f023a371202fc1331e7500ee002817e8017002c01d880d220a017a034d1ab2005018e7ec902305ee4bca02fc003131a3fda01dc0051fb2000c7fb800b007a2adc5ad90151f36478c80180051fb24a543c9400b800a3f6403380031fee00f423e8493091e400c80a900d23c613a47cd87b706c6409c382884d21a209fc27382f6800b000c7fb8005055a0a9c1558ead1f9a3fa401e800b08fa124c2479003202a40348f184e91f363cec0f2936b11d22032005c0031fee00141538fcd00162664406400b80163df40018ff7000a0ab4756803d05563fa41538fcd04ae23145ad8f3b1f362814049400b80063fdc00282ad1d5a00f41558fe9054e3f340f588c710aa204c9b58f3b0012400c274900d00de123c479400988fa2352002c05f1f9a002c01d80091d5a000c7fb80051efa04cc79d84e9200611f403481030692031c7f4405f801600247568dfd027204cc7818f3b00aa020486f400b8016002475680031fee00147be804700c63cec02f8897102a4daa02fc0630076002c0048ead000a3df435080031fee017c80f885901b611d425f8fe9042e23cc5538fcd0e82052202fc0091d5a00147be80031fee199c99f805f2029018e01d800b00123ab40018ff7000a3df402386a118ea13a41ae900308fa01a404a880d1022441443c895d204e002c0048ead01b601dc7f4403b8016002475680031fee00147be80471bfa4034247806f00c63fa44798fcd011202047a58e7b21be408c01d8055186a054c8018aa7095a085a044d00d001201bc0318ead000a000c7fb848f0016054456b8aa7010b175410b406fa01a) (q (ReplayFast.packedGroup 6 0x1d343b780608077076401d809d8632254201dd3bd007629dc4bc813f13824ecc2e4809d026d04fe9d9859d0b8204d45484137950e04dc2d789788277267409a8956824b260c092895a826f04dc4d14139a5aa153209bc97902422a1a09ac5f901f610bc8b6413382ea01ea098c38d10c904b69e290c2824b26f4090c433087217c40b58cc71b6904763f386268237371c5504111843610e421b85e3109608f2085ca87032228fa084c23d080e29b2082c21b087210dc2f1884b108208fc098822a820702e40a540ff8172084a07dc439086a06942bf40e38aa2176c2aa40e187fe1df40c7821f0bd6258c03a82d10a6e00cc0348d1f09fe11c401740df864a146a06ec2c900c214a470f40658ee21dec032862281b710dc21c882681b31ddc2b384db0a6a1b9401940cf8d92148c26840cb9fba3f9423d8fde818f0fc436f40c58d861b0462e4035806a0314595817116f903160b4816d17a500d65de8b6102d6339a00ec01d0069007e00e801e8187007435f40bf803a0b8a05ec01d0d7902d600e8a04815b007453040a7803a28c2050c01d13a9027600e815c813700740704099803a242a04bc01d1301024e00e82cc812300743b9408f803a05ea044c01d12b101f600e895280f700744a24077803a247a03ac01d122901ce00e870680e30074488406f803a2392036c01d117d01a600e812480cf007408e4065803a1b8a031c01d10bd018600e8708809f00743f84049803a0712023c01d0fd9011600e877e8067007432d402f803a00ca015c6c908ad00764f5801d05ca00bc4b08b1b077a190200ec045134a011c4f580d901fe27ac02487e1003a00bc12d825500560fe48ac819506b100ae00e802f032600ac520816912f900ae4aa82551ed200ac77a82d9141d00ae4aa87e1003a00ac07d86ef0a4e36f2023c049003a00bc4c9896712aa280402387e101fe017c0c98a35009e05a43778f7880bf0fe46a8404785ca1f94023404f92ce264c00e802f04aa064c4c78a34809327ac13a8090808f09547e7838305b61bbc810404592aa0282021c7771be901060788605022e27a201ec51301e2138201dc5d122cd00e629985bd0c0211b439e40358fd20fcc48f40258e9e1b4c3a8401f8242046c019895311a1003e36582bf009e0ae2005c37706ea0f72004c7d10f1d00160ab806b0fe9000e03580cd0ff90006002901b00063fdc000848d201a11ec80184e720460114330872111c6001480d80031fee000424a8ead091a403423d900300123f3402784e700fa124480a8475001616247cd82591fb21ab431082a509d22a1449a80c5003e0a54896400b800a406c0018ff700021234806847b200611d44938fd909d226c2004c00b1fd2000423a80031fee001480d848d201a11ec80180450922405424a8ead1bfa002410182071f363df48b1884d21a24b7401c8fd88013000423a80031fee001480d848d201a11ec80184951d5a01f41ec8f03000a406c0018ff700021234806847b2006139c81186610e420022005c0052036000c7fb8001092a3ab4246900d08f6400c273902300fa124480a84750cc2082c1ec8f030e424df47e68009a5ca0b64428886b28b6017a000c0031fee0004756803d000a406c00788d911c245d440988c51e76002427784e92046400c3438a228013000475680031fee00f400788e11026231479d88db220a00247ec82570016001480d8661201a132c09f828709ea025c04d8f03204601944bb8f9b1fd22814033400f800a003c80d40018016001480d80031fee00d47ec8001201a130480a93450016000480684ab200600d46008fd88003000480f80351fb200947e6804f04aa001480d868d00063fdc39989e50082294c78190031e760504067850705c201f437c91cc8003001480d80351fb21a3400580031fee198439486b7015a236c46c8f3b220a243c80184ab201a45ac0008913056d00d600580052036000c7fb8dfd00f600d4342868b200612ac257900d202a1ccc01d8043203e15dc7e682a516321a0481381090cc9010e002901b001600d434590030956403439984af202a1a1c81180031fee1aec46d9105050e3c0c0218fcd009245f4813876f094d010e1528d7a806b000c7fb80052036198401a80470e421ccc811900d09ce010c0474047806a0182021c0031fee001480d866111b64414224854111b245d400584c1095640548018907058e3d0c8138f7d1f3607ec326815b10ae3f3201ac0031fee001480d866100863c0c0248fcd054a35ec80f87290d6e23648ba88db220a011c7be9327204e002c22185430db2405436884af0982408c801900d1e9600d2030c0031fee001480d86611f79002e002901b0016003e35d806100c5002e0018ff7001e3ab401e80052036002c46d406783d63df2030c0031fee001480d866123aa1ae4022900280bf13a479d4045800a406c3438146801f003c0048fd900f6017c9338f7d008a400c002901b00063fdc2dc88db220a257481387bb0f663fa4628902a80bf001480d804520061a2c0048fd900063fdc15282a91f9a3fa402f85b9221a25ba02fcf9b00e6001480d8003119e3fda007c00520360114801868b00123f640018ff7202a003c15282a91f9a3fa495585b91efa236c46c864d22ea25c2007d015000a406c02290030d16000c7fb89a1001e489c7be404580be) (ReplayFast.packedGroup 6 0x119406b40db82aa050206bc14114f616ac54540998132035c0a9814081af02640a085f702ca00ec2f78219087210dc73a80d70bc6036c42588891082232c3098a6d152a04241f2840722da108c86085a5033e04144bf838702c629ec07f895081af02640b2803b028217bc1e28a950b4a035c53c897e81af39d45368a7b03561f94550831912a202e429280d713d906be1fe914c83571ddc0de4099952a06ac2a0803b028217bc0b2810b0bee184446488b10c7e10e431c8631086a02642be8787120223ec3b28adc835700ec0a085ef02ca042c1e085f70c22232c41d8229078a22ac46488b10c7e10e431c8435152a29e404c857d0f0e240441488fb035638a454541ab807605042f7863f0866004c00384390c6205cc3b3854a81ff173407f419b8ef637d20b2c19b0fc200ec0a085ef07e639d40d5883d115a2a2c6e487db14861d8c0b241ab833639d454587e1007638a46e48a428337066c53641a18c7e18c419d8766833705043f1803b0fc217bc0cd81a101862a844bf81af148606ac71485ab107a29ec45681650ec606f63e789ec835f171c3b886a30ef20ed402287950f9106860a087e3154206843f081a88357050401d8e2902e220f445681488353050401d843915162a542cf86ef1b921f5c3b1861d148506860a087e30339066e0cd819da3b22a820cdc1211515030e5458aa11c7a16f406186eb0dc206563ca8791006504860a0803b0b5a048203ec2cf00f9064e30281170a2613f2038c2211c8614446ef86ef0bd6136c29c853b00ae01bc03841918fd23d120c6c0450e9905fe1f281ad0bf225b20bec6e7217d05ee2df813a82cb00ec219843902e2154a0aec4650a1a363a0a3c525043e1804054899f0bd6043c089853b005d051641881ae812f180c10f850d015217ac4cf853b00cd014e2098603012e09b201dc03b00a62a6a07ac50d2861014e4d3815d00a62a2c2d5859f14f62a54232814521e610cc21a80f51ff613547f640f58a121a7455040b587fe051ca0c80b5045d03a607480f5005d057602993cb12fe169c32a8a9482b311343be850d01b2119c8e9415592fe16b45454153952a167c5454149886610e42f6854c828f016c91f93b512bd04fe3b186fe816b13644af4097816a453a029c9a700a6025a085c439086e086c2fb8d0a812f087c04b87e10fca04e454a8aa1027e27143018285151600ec54d85ed086610e41ca810a827f0ffc10f813f237a2a2a09fc03b153617dc21984390bda271c46588ab063215344a881630469025e1ff803b086610e49e69407279e1d8c54d8a95151617b4377854b154222ac465810b14da4f444a88509012e04fc4e24097923228a4a1a8096821700ec54d810b028b4fc44a8413f8bee183a09cc7e914d904d68de80bd044a088c6f28113026904de08c80bc80a7014c4d3410b8fc61892029d3f100a50276209806c813310e421a813680a7014c01d809d0fc21a5409f87e1280e1d8c34a8433087217d408593cb013217b42a588ab119604e44998a670a12183a09cc7e10d2a1f8c55040998132297a085c7e1279a10cc11893ef21e6058c26c8de31bce04e4545409d80a6042c04e4139886610e421b85ed0271042e6e3823127de058c08585f5086610e454585ed0a9a22ac4658610821700ec2188942813b00ec04e8a9a81f74fbc879943501f50276536809d021617d421984390d3a2a1c2f683950c21042e9e5805281f703a4099405392fe042c0d280531306069c4c884171acd020621c84370c22020446483c1077e21f2029c141021603ec0d281a700a605240cf8145137a051c5274145834a05144b093f113820c6448e4145a7e205120a4c19f136e29240a3c4172059051610f81a7033e25840a3892f082e063c0a24147843e067c0c783191a0a105c0a2c605048a050e0a385ea81331f843f18695150d020e3b190e8810310e421b844b07860f14685405387e2430c04083f100a608ca040c19f034a05141f8841d034e02048f289bd136a05f488080e9005e020c0a485d8810710e421a88c9116215f43c189ad073e5022040c19f0102026473f89bc8103067c01180830102050c0cc837b149d050e2198435028505163f08e6b02a5050e7f685611ff9042e0a085f501f610e421a857f116a20dc0a189a7028a1f8408581531b420e1c6e641539cea26f2085c14501f605044d387e108664fbc085940714be0df42b28ff0821710d421c85f50afe22d441b93ef02c607dc3f087e3071e1a540854149936e4f446e3891d0a1227020a3c53700cd051607d8a8b028217d421a84390afe201c46685d901f6269c0a1814512c22a820a2c3ff0a0214244e28951022e02b20a1c435087217d42bf88b510962a2c73a8108825b1eec3e087da81bf0e7406f40fb81f6269c219843907fe05042fa85ed138a04b445588cb0c221f8434a8aa10fc6031c536414180762a6a07dc03b087210dc10d85f9034a03ec45a8807109608f41e2887f0bda2a6a09fc3fb128500ee53787f3007629b209dd1bd0a660894111813b037e11bc9d4413b808e00bc22a8568826b115401741258f0243a201dc03b06b600ec4bf851d27e217ec09d93a5026a04fc2a08124827f04ec28e85fb27e2050409ac13f0269050609f89bc82771f9c2ff4135826a2a04090813a827f17249d94137835a2bdc217857e80c3))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc028816500d213a40d491bf09c1014615d819d0c0203dc028859709c614e4085405180a2016c1074019802206ec0df81b50382180400c8e790662057c6c2804900d204f4112841b1cd1012607b8048803300440df81b50b1a0064033813d02ca0894936406781ee01448874019837606fc0da8019027a059407584e91d4d006607b8019059201261fe86fb1ca9006607b80191d01004600885c30091015e59885ad182d012600884650c0239e40ae80a90a1a16dc37d90e909b6138401a877508a203ac03f8075009204a201ac3fd08ca180473c85990f3e1e5408587de802343140438011218a019c87486fb0c021e643ba876f006a165c2cc853b08da11bc01986e909ce13d402b40358b6e43a43da879900020ff437d83992856065c30081cf038e055401a8da71ef23ddc7b685eb0cba16347b8815f117236140058f6a82ab071c0e790e90ede1dd43cc83fd0df60e64a1586010a0a032c2c98ad50bd2057c2778d850dd2002c0aa415f8df6059407b8b1d05cd032e300858d08da17ac0198ded09ce05f2043c01103bd019e00890c50c0216dc1fe86fb21d21dd43cf80670ede165c2cc85e90a7611b43ad80330e221ba46a084f5048e106a033c5b721d21e7c3da83fd0df60e640cb86010ae2021c2c9815f00ce00d47b88f791eee197422d406787fa1bec1cc90e903c601fc0e8806701ee032c2718051035640447fe84891d5106ae0d58b7083c7078c0b290d500f219220f1c0f723c22c746aa90cc810f18042c6808708da43a43ba876f0bd600cc11091e11aad015e26d84e100ae05920efc19703bd032e27680510195077e31d81d91ee905960b280eb005d07664178abd156205a458141d78712112a0b2c165005d0716848890d0fb241c20dec69f0f9506ae0c08b6f07122da20d4c0670a7649b42ca41a18d821b14019419d88da1e542cc41998b6216b46924181871a0e3c66f41658596034a0aac6af00650136026822e82a71e640e088ae82930f842d0413d837e04f20a2cd310b5634b20a0c38f0b5a112a09ec1b5005d04be2fb8809137503e607385b6806300c4076801281cf1fa400940318026371c9f7801322020fcc59287e91cea1c6c8f69407002e136426b80e71b26032409687b90c5213441fd812f0061039e00980e7164a109407c40e780261fa459293ab01920ee407340178046005c0cc41398b5a3282099cb850b5a34ba097c5090a0a34a2088ce3d1c4a1b94027401380261f9c53740dd87fa4f3a010c7e507fa1bc431e8e050ede0372009cd33022204bc3f08d51079e0f7c37787d70d2a16dc59285110b52136c06a802100ae4734039860502661c3c27d80130e8d04ce09c8bdd183a33442f7813322bd04e65e68c0b197e17bc1158133a43a26ea039d16500e504be0888d1d027204cc3778b25025e16a2099c1331a3a04446a58cd1060e32a209cc69d022104ce8e78110825f03545ee8365183904260848d1c81034fbc0c0808121e501961ff821f00c904860af8db88237057c29f4111964a347418c8d3482171bdc373803282131f8c69a410581ee006a07cc0f9199e0c5c63b40f986220c2465340e7986e0c44634400787d208aa002c0070009000e0038002802b001c00a40db800e1fd206bc4db0bd611045a540c381f22cba04cc40515b500c60189006812b0e34608409386ca04bc09e90f88103039c099401ba1d21bec2f5875909c613848a0867f225e006c29f4065828602b201dc6f10c0a08848748ddf0a22136c8b2867f228203dc037809308ae119c94740138d92479a006c2c91505002629c8032800f0034550800700121f940d44009801a0672003c00914da0034550800700262a2c1258a2f080a00e40b2803b028217bc186830712a228444f68fa900ca25fc56d8a428027001c0048a6d024225fc6a38fa9145e0c344a8400d801229b4006830f145d00361258007800e2712004c009000e1a5c4e240098012001c0b2803b028227144bf8e75151605ac0a488ab11961ce42ec89510a12046a004ce7501b5001e00480070a82026473a80c3279e29b41fe8315142100260038099028217dc0b2803b0bde002472487e502c62a84114941d028210cc284813512a10026006803a800f00ec06b8009000e00361f281388013035c2038138800f035c0408139013215c40a085f702ca00ec2f7863f0866003400386390c6210d4004861712da04446df8845218e379c6f5859110762324000822b0452184c0f7813d0f0a2404484912711f6205497281a11bb637e434093110b3611d404a8d448013035c04081390b3a02640a085f7007617bc10c8439086a10dc0cf800900260e1c0f4897f0422058c114883910fa34e46f5858f0da9004e0a085f702ca00ec2f78219087210dc211888310fa1eac6f0400981ae020409c80990ae205042fb8165007617bc10c8439086e000400984231106221443e883b001208a2009c63f0026003431c81e906ce05143c240098002035c04080990ae200246f087b51516151c6fc408181ae02642b881410bee059401d85ef086610d40858fd71be2379c6f58587094237fc9888ddb010204e2004c00d0c720d9c49888310011020601d81410bde059430888cb107608a4115800d0c62020449892e725c903fe05b821281af05040b2803b0bde035c701810a81af059421a90050132) (ReplayFast.packedGroup 6 0x358c6618cd5062a31ea0dbcba3062a2ee2022c1b7196a372c02241b785321ce4022c1b7008a339200bd1c1002e092214cc1b7008a339430f81b705322c1c188830919090a6602281b71b8e339209dc5c302750a5646581fa84df322430c8cf6848b016458a41b7836e162c6b88294846711b46ea4053a41e014c11941c38a9e1d8c3f487da8243169c2cf8b82810f1f8c67a40458532040c02281c305324fc45e2404583860a6402287e10fc633d429386ef1b7a311a022c2a107ca17bc0e18299008a2da4679826f1166021a022c1170a26181427e8221008a02b412283c902410a8614c82278c06045c28984f900ce11bc113809b1bbd0116385896300de011422984da84ab16ac12a429f8b620952133c30704cd070e14c81b79ae2070a039c073280106c6293838482073ea408b860514ea06c40db851309f2026c27e810325990a768de80128537167c909413196ae46f4098429985320a6c6b18b0685370a6418c8d63239e33d214cc41d05321c5c02a429985322c1c6b88b2885330c3465a8d7119a90a5e3bd8dc2852b358c02a427d8b5a328a13cc5b114f9082e28f820a832314ac708414b8b7e36c2075c513276e09f40a540af815e03ac13c40af8916125c24c8ec8814702bc051802e81df03cc077418d800a4ba2079c0f30df63e7a0bcc119031903be0c8802b8dde1f943eb876f23b2390c2938ddf09b601bc077802b0e8d0586195817902c10a4e268892105810a2e3008067013501863f286ef0a4e390c03087d680eb04643008074850f14cc2b542838832045411086051176144c141812083931494a184191832207246904285828e08d20e4cd37062a32b203ac60b0bd614e403a41c3a31a047e08b86050a2613f405084f8817f045440186051176144c27e81c9038613e404d92cd023e137422880be848b105c08b8605048a144c27e81c9038613e404d80a11f3d074e1ce81d2850717ac2c684f8824318141108117048a144c2f581212579074e3bc8325009e074a13fc067044f1804289860b09f20284237822682230ea47218110844f026c27041478c0203c410f8513028e089a048c6f5012101361ff93d30099063628f8f410e1e063213ec113005d061e3e98caa810b02e4042417782ee061c01741038a32040a13dc3a51c6d08162e28204837f09ec0df8b7884f70c3c1858b4e82ff0e240bf4279a0f242742498ede84ef134434f84c884eb0e2c4f181691b9d009636583a70e9e1d4401286eb009e1f1c3b784a7060909ce465827190760062137c5f514e509b65f2831517c1015602a8afa84d72fd418a8be884cf0c3c5d8425d880a09920c0c18104ba389c1898c9084630b3c118426398760c1c616426183ca09920ddcbf30376301212fcc91060e32ea12ec3e307c2321a03ecbf3060e2fda00fc3d7079a0d52007c3a70512003c00f872300fa38da06fc77901bd07b60b681ec84b7437490742599986303c12bc40d14f1095628185d884a7101c04a41af87ca17bc2fb8407030a184422581af1fad078e0f1842284a30f8c04a424f8a12507a123c3d50bb1090e5c387e316f5078e18a81e2824f180c093846d09fd04c65d98c91194a100c0984241991636d45d3423999321f8c6574231882a4692105c70f1352046410541d383a6386205dc3a7051202ec71c422d981e1f8c60f421d9a0a067c3cc88af18dd07be18a8ba683d30e344328c18830b0f940f78185289a20e40f48a5683df43041f2818503de5132107cba5062a2f0a104c5f70411082e28f8e0883cf22cc0f342098b5a0c8a103c219107e503a102c5191929080e59985b1182906660cc8b810b562e0a100cb870b5a34c20f0c309062232ba0d7c1e10a2d05662e5815882ff102c0bf41858bde061202ac055035d06ae18681aa80ab04ac02a40a18c96028207bc3e901ed07fe1a58d8a83fb0ef488441fb8b3e29a2065c4070195008636e802081f3004407c41d3882a074a0f8c40712d907b62d3920083d7101c4cb41e78bde183a0f2c405080e2fda0f1c4031a09077e2d690ca839f17bc1f2844a836b0e340da41c78716438200ac82b002906fe1838b5483770f8c6bb408793c6021a0dac3e51c4d06be0d58cc1062e31ca0d5c3110612325a02cd1891985015618c8a25062631e2026c27b00b20154117404b80960132050d1c7014106a64198835115623349df860e82fb0a5c3cd838082f718040bd41659c422e0a0afc23f243a40fa008c5b70fd200420aac5f70e5626ea09ed3b509b904ee0ca87cc82531f8431b410b8bde16ac42140f7864205a473940eb893a124476240db80ce01a2065c403180900466b180108127100c56d408799de36cc5b4405181b6205a024c5ef012500d62f785ed1795006668b8ce51c522f42008c0190c6e004200cc7e5002318040088039006a16f4862813b003100d62de91f90f22042c0d740198b7a14cc3bb856a802316dc00885c70c02021c00c84651cf2286401a81b5037e0cc40244019a18a021c00885c70032180415d8051144207040df90e90ec61dbc3ba875b01d601242c680cb0bd6140c6f785ab1641012615d86010b26057c2f4915b009239a4034841a81d72aec5878b1716022a5c58440878022171c0dd8050803300442e385b700220064028406784463762028c2bb0b32067430082bb0b2e14e408585e91442)) (q (ReplayFast.packedGroup 6 0x32942cf8ca88147007c0168027076a167465285ab0189007e0168bb30bee00b401385ef0c22232446590c710760ed43bc80950146436c30b90c101fa067c0b1852d06ae007c1e8830305fa32443538a8515ee084c2e38ca8814700b46e58c98805b35c401680a304960c5460f40a3805a092c6e58c0e805b35c4051802d027b0c545ef413995822f741028bd6805b028c0168091862a34c2016c315005a167c0484095876a0fe404a80de8123167401383b5028a024469a402d8ef2009c1da85ef0bee0fe430890db119603f441d919502c614b41ab801f07a20ca418182fd005a1f7a051c0a3004e386c5e840a38146009c3288d168147009c05186511a4502463b8877907f202443ef86e5032a02ce0d087ca814704e42d5859f0b3a009c2fb824f014602ca062c7710ef20fe404887df0dca00cc0ca80c4814719443bc83f91a3a343c048810d0fbe2ed43b886e50066068405140b38ef20fe40138b25176a1dc46e58b0f01221f7c3728033034211b4059813c8273009c1da85ef0bee1844465883b232a058c29680df0652009c32885f70c2223248638779004e0ed41fc8cfb01221f7c2058af70dca3f5c68e8033032a067c2e381bd0b3104ce2f993c881a3180427c84651a1d02ce05980690151032e0d681f0812b0c943768177044a08c2046c2c907dd009e6b1802680af048409940279ae2009a01cc40b16dd009e6b98dcb004e00de5bd8b87062a2d5a013c0910666002c1fc87790fbe1b940e98dcb00722be47e38163006e015c013808d1a0a340420385ed14f20c54646408d880e17dc0d18095071a29441f185a70271009e303802719f6432c2f68d1680af17dc3b8803300ae101c0468d05034602541c68a5107c609f2046c08d062a3242046c4070bee068c04a838d14a20f8c0f985ad011a30a41d980d080af33ec2fb8949218e23243638d16806f00dc57c8057233e303c60c80cb0d8d015e01b8c0f183e00dc18c8285159900e6048833300160fe43bc87df0dca074c6e5803700ae17dc01c81d5030e066c0d781bb03de101c0d18095071a0f8c7c983b3172d066e67d8bd11292431c46485ef14c6432c2d881591a11061e2fb819b035e06ec0c386c717b5066e2fb8607004e06d401a81870c2100e602b80910666002c1fc87790fbe1b940e98dcb0ee200cc01c81bb179e33e40da85ef0336432c2d88d0c837717dc0d784071a0a09445d841b5806a33e40ef8d14807300e42fb81870d8e345c0d783151759061e46488cb218e20ec4a48187062a09020c3c26f178d015e048833300160fe43bc87df0dca074c6e5803700ae303c0658c1d14c62e52065c8d3111206ea02bc0910666002c1fc87790fbe1b940e98dcb006e1dc40198057281a2e5460280cb007207a202bc0910666002c1fc87790fbe1b940e98dcb006e061c6068b931806032c1c681cf0b62015c0cd8c12830f02441fc87790fbe1b943b880330666002c0e98dcb006e061c01c86c71831061e4698889030e2fac5f681b51711061e465883b062a2e2c15985ef052d0436167810d01ca034a0a7c1190151024632186450121036e06d80a8827b143426740db8c02036a091ce231195034614686c3057d028e051846b0999023e1f585ef045101fe05f8282806f0ccc125800b9b96002a014c113021e026c32c802e801735c46b1805b0492011400582a5037e10342d381a51ae63f5c2f7826717a1002e12481bf006e037c12482b51ae6016c02286070b4e053c1e980df02c6069420687f9108e20d40fa808d231a0e741fc8779064a0d4c33e86e5009e00a46e4818711ee087c2b8800b07020a3c02a813d011d002e8e4800b00fe38e415f85d7104a3d4201bc249056a10346b9805b006e034457c8b8281a317b42cf82b0806f35cc02d85a704920ad420687f9218e23242ec8501034a095c42388350bda4634372804515f2106c2b881d51b92087c1fc8055046a03c40b1803703ea04b43de808d029a03440ff82c10246314a15ac249008a0a92159cc090c322e2a158cfd7035a34145b583151699053e0b1840d0bea15c412b81a50bb6292c2c083870f064bd48aa9138806f04ac20685f504ae06943fc85db1df2211c8638581106a201c46481f50afe176401b84832431027e0a8814f013e026a157c40d28d20ab62f782ab8bda2f6a09ec09b276d016e6e5805a807b00f4078813c80b735c402d42a18b8a0a82098c5ef0bda2e3a02dcd7300b634d402d8249061e347202ecbd90b562f5202dc04504920aac6918c1f055a358c02d805d1449016e1fc87790fbe1bd43b886e5006600e430080671ac60abc289827f0226043c04d802f09ba016c228931101be0c1c6ac8130855f0abc02481af15650abe1868abe855b0aac6918249050a358c51242ab84920c3c0228249181e0aac157805d05590a8628982a080bb0ed45da85130ef209fc089810f02ee026c017835700ba1372157c77b0a6616f42b3844102690ab620685130c0209fc142806701fa044c087803528d2026c0178b7108a21372142c3f705090aae00880548543119405c80a90992044c08782a0855317bc2f68bd884ff180413f42a78c02144c9f342a5854a0c3c1838bf0854b30341858bec854706b44cd42a188a200ba028c0511b35031606287ca85330ffc1424249996a372c124429787d6186c14b42499ae2) (q (ReplayFast.packedGroup 6 0x173c10980cb016e30aa00ac541002a01462f780a4802b17dc0ee90db03d6184403588cb10760c5400a81432182457c187816f02ce03344f88050800b0004011800500ba01ea019c535006501ee2f78bde80bb00142f780d3062a01742ec850301b22eaa02ec8c911a6431c44486170292027a01ace0708d2011a002c5f70a8218440028025028632bc2e780ca804b007c5e185cf00f900162fb861111a62224465883b080e3f5c0cf90db03ba0c5400a8143029243048af816f019a366c40b800513f609ec4e4401580d6007c10789f72182457c01f815702e6033400a402380da008c18a8bf2804701b460f40018002345c01180010b56167c289802501523472012c0d11a11008e0008035003e01b408340018002008c02e807b014602b465285ef0bee38a441d8885119605243098501003e32440128c2c815b007c64340a380f6028c05680610305032e1f285ef080e17dc10d801f039e3f5c3088387033e2324465883b045208ac0b18335066e0b5c109887b016e44b470740ad87ca17bc2fb801f1c5220e441d90c7110a232c30b944d0292184c0cf83870a0202b4131802504bd02b63f2820b082a0cb40bc40a3860e018412440918712032a03dc2ab17b617dc03d8611003e16ac5eb8ba1278e02e449080ce80f701ec293801f11a622240a480ac80bb008c000805d014603fc0488ca507ca17bc2fb801f1c5216ac41c883b218e22144658617289a0524309819f070e14040988c2b193a02dc0734131861e30b4648827b18f502460ee802300ba000405180ff012217bc20385f7025638a42cf85ab107220ec863888511960c1c18a8617047e0524309806b0a16229440f882d0d1d03fe051801f01fe32042cf85ab190602a463f40ff803e33bc05183150b56167c00f8ceb015233c2073c6cd052501f61f285ef003e232446588d3218e20ec4448617045251340cf8163070e03fc03e40a387ca17bc20385f7039e3f5c3088387033e232c41d92a7045101f6611831518890176011807d00ba2eb42cf85ab175e02a45d5405d97b6008c03e80e7014a16ac2cf812b00ba220c8638617033e04e202ec3e1062a0524a2680a300ba34141c380b7051238e204fc19f013d039e00f8bbf0b3e16ac5e080a9177901f606982ab0285008e03e806d0046053403680e7026230640368e290b3e20ec442814902a22f946018153183505460a4831517de2fac5468be082632e3c2cf85ab0261039e00f8bfb0b3e16ac5fe80a917f1008e036802301ce0536152826a82632e340548b9081cf01b40988b95183238a441d8885119605244338611183a46b45468c04815b2e840128bc880fb01b403e40258fca009203ec06100f9000601580010b3a01b400f80ad01ce00d4083d40d04e61842073c5010b3a039c2fb814d0bde1844465883b020d05362ce81430bda0aa428185d517a5050e20385f707c23f5c225819f0712027a073c06d183e140c2ea8c14815b007c0008501015a338c28185d519c102b62ce806d01a617bc01185f70c22232c41d80ac81a7007c10740018b3a000429385d9119620ec06980e7006a050c714800701aa314c05b814c828706c45cc40e78b3a1764465883b0a4e039c2f7810789d6001a073c527003e2e8403080e7060e2eca073c0b70b8e39942ea93c70d96249c5db89210389034e00f80010a4e034c2938385187d034e2ce85d9119620ec03d85ef015b13ac8af407b803e2f12011c01f17fd00062ce801f0bb2232c41d80190a26167400085d911a62224465806d07c201ec011944c813f029404f827b03de341204fc0a3172d008e807809f02a21ecc01180b70172499c805833b1ee501ee03d8b948003007c672812b0b3a176446490c700da3cd480787a90f7a1f043d985c70baa00048048fe120161d5432f876711f243448ba881f015a185c62d84271fa6249c7fd40ad854a041a03dc83b1c523062038d14d09a602b2036c0710c0a08843bb85eb01ce14dc0a1806d00f6034c1e480ac81a743341e483d3229a135c06940e78312115457940d98b9e02e40e4844d0a4a09dc37a80d880e303ec03880e70d2e345a0c1c3071999039e03880e706263292073c07102062c8a038c1030306062c00f81871076232c0fd824b00e2039c48c824481cf004c07383a080e3007c0c3883b119607ec0cd83e9107208642f681b50c0624646618b15193233ec1628321081221ec2f0824f00e2348a0dac3e9195233440738b251a060b1470183210812081a0cdcce5123233ca0c5c1830206092c20e80451c5220ec46581fb0026180c0c5830d18f60c5c0388cd4831710748a141879c522c1c45e8c868307060c34b8bd08307092c20e810317522b02038c7e500e1037e1d293f4814b099c0db401f8666372c06f80a5003e01141248177860e303a06fc0a50666007c0228bf2818b07f457540a5804e060c6e580a50bde03145d940a59ae20292062c333003e09241838bd0814b0294199801f0492372c183830b1a450296199801f00b602942d28027018a2d6464f40c58ae20312052cbb30666007c02d85f50c22232c41d8249081a3f5c0d68dcb1922037c0b190c11931028e18a8b9e803f009c00f824b12361e840c583b50b9e174c239853721ae084405281da805b085c106859d2245007e0138183003e092c0168bf2803f007c01680a3018b) (ReplayFast.packedGroup 6 0x2569f880870fc62f4468b859f06661f840564087a7e200ac5ef8095004e021c121853d1072431c01a80af22da01fc1164095805600d43f080b9010e02548ac93f100562f7c058822d1a4634c40658d04810f021c67140b9805600d43f080b9049608b40888d231a0a0db43c18c6f077a389205cd3f100562f7c01a85f5016208b469184071a6200fc0658e29033e341441c90c7047e03f413d8c6e8163092c01ac035001602c49f887e107e639d405c8249008a2f145b48cef17fe05ac2068f3f014902e605883f30fc24e4401a80b11cea04841f993f10fc2033c06880a701723402068d3f1016200d40678e7516de2e0c39c8fcb1665033e73a8b2d17922f6c1048b950826033611d8ba081733cfc49d40a78bde029a01ac0b10fc20e8405c80b127e215c40668045143e39d46e58401006a33bc66f8bc517fe33b42f8859f035a140c4cd40cd81621f8405c937f27e215c419987391cea00d42fa8be7174203346808cff0a06042a066cfcb18c902e63f080b107421f84058937f00564fc405c8dcb19e902e634b8b9f1cea2f946318fcb189902c69f885f50162002c05c87e317a22dec67285a70e6a1d0a05cc02b0fc202bc05c8cd4814f169c05340b1805602c43f18cd50fc202e62db80b881973f2c062cd73010d02e61838238816f167c49d40b18fc202bc05b811127e22f443f08d170b3e35cc05180ad816224ec2818763015a343a05bc0af0056330c081822d27e21f8405b80dd061608e205bccfb15ee211441d8d73003102c65e885ef0bea345c14d8018815f00ac691407786fe0e041e5829100ed02b63e78c56814f069c13a40a58bda2912051cd7319c901c6110802b0ae2045c302824b0e9229d40c9811f072e17ac1e4864b00e2046a050c5a70bea1844469888904c2096204fc3db17a209a45ca408f81e60002044cd3102e233d203fc10300fd01668c2805880cb181403240858be236a2029c3f100a501f6389812680ab101c02a407b82260a9a036c1dd004d002e199800a80b70ccc02d40698bda06a2032c18f00c9011e1f4804680bb1fa41f9801d1c861f7437286c10275011e2f68171007900060768000807f17dc8fd8e28807b17dc0918610806b0eec04285d501723e9c10a815b03b500166068c0904aa301a000c0351932000434e80351a460c5c01a8005162900d601e80010d3a00d418c8cae807b00d40028af0806b0c4c000869d007e001600090ff079a4fb40ba8d7d01e2224428993b701d6029c01e4001800a0004016802b000b00146918005006a3262014c513005100d6000831700ba001458a8113021e144c023803480bb001464c8005062e2c540368001000a03f408c801f281a303c02a823f04e2211202ac40d198500b62888dc0802b019c1504005805a001400a85f7000203f4203823f218e220c8208387108a20ec86081631192012402e801f15ca38a40a48aed15ce2b3c0a58089018900b600a805d000a17bc2fb800101fa101c11f90c7110641041c38845107643040b1802d22be035402483151bbe007c02a8adf160a02c4714814900d22c8403d8b0a802b01f400a4089846e004a03ec06d00ba0c4c566405d800a000402e85f701fa101c11f8845107617bc86d90c71106212487c8501023201f4044808f1c521bbc8ec87e51b7a30a2047c01f184602dc2ce86cb278e24840c880af18fd02262fb80fd080e08fc422883b0bde43e408c80891c5243040b18501194a00d601485370069022600f8c85061e092203ec5ef1076457c06a840707ca41048608219003e0c5418382d70af20b641248335078e01f43778cd480fb137c4908e1480bb00ac02e407b8366058202ec00100da04640a64005800a00ce5d98313158100963f28cb0800b00ac0008119014900060028c9900da0014012940d0a2200cc000805d2842507c28280d10026167c8ec8d1680bb00040028033004a007c57f8ddf23b235bc3f28b110f1a05c47bf4025800a326401985ef000a000402e85f7162a503ca10824f283e20e42808505218e343405480130b3e2bdc68a8cf928620094088405d806600140368001181a2b24a06824e80672f44002c00500ba00ca035c31317e501760368051862601245f94033806600140008051003e2c1c8a18ae10e1e193ca058b2502fe2c32028c00115e200fe18a8b28806700040368acc800b2ecc1898004804b1f540ac402386322f7a002cac1000300048ec80510066008c002812b004a01742fb85ef0c22232c41d801f13fe31f46398007207e103401f94691fae04040c6405d8046009400085f70bde1844465883b011e058c57180d50066144c7cf80350f12028495e403380660146002800101b205ec68e85a51a1d00ce0008005004600942f785f70c22326428988cb107617bc0478ae302c603544538033006b173c8f740338bca17a40444025800a2f42011c00500da303a002c001000a00940118033017a34d2019c59d0b4a144c69680b9089a2cbc07a84c901ca02843c48034804700940028001062a008c18780bd18ed00960128005000200cc09b8d3480671694086859d0a2634b405c844d01ea09dc26486f50dca00cc01a4025800a000418a81371952008e2d280d9193d00560368bf2800b00140288001000a008c00a84070bee18447eb88cb004a067c41d83e10286112c860838702c6)))) (q (q (ReplayFast.packedGroup 6 0x8bc12b8f4f034a169c0b185db108e431c41a8807119207d42bf85d9165e120c6874079801202b405c8cef00f22da205cc009016309a41878b86815b00245bd8d1700f317b412b405b801600245998bff181e079456d40258fca1444012404d849200245dd83db16bd007e00f91d9009901660048140803f013400f8dc7239e016200fc04d00b600248e7801f000207640cb805d8fca3dfa02dc69d009b017460f800900b603e4000804d0162017460e8bf30caa14240048b950bde091c021820280b7013402e800900b602b45ff405b80ba013405885090012016c59985a70bb2234c44482610171016e051804d8012013407c800100b602c4284805d18322ffc5f98b330bda16b41f3824702da17645ca88cb11a621b44448261181e1fa47279407180a1d8c0e3404d80f2017405885f50a1230645ff859f063201346078b95004e2ccc09f81ec817339d460740b1959a017603c805c815b049400f4079801201a66b1801e80bb01740348cd500f2333473a807680f309242fb800900ee01e407c800116be16b419180ac80f3002428485f70bda01e430940ad9c9e32ea02ec0691376431c4648009015a33d405885ef0bda2f7c698805d170e09e469680c303c102c64dd88451076002487b812f0a0a34b40578043165e34d406a85a7000e2e1c02e8bde815f002469882010002167c07c40ad862201a201ac21f006902960218bd681470024051406980d22bf202ec00900b9028e72c8000811346f45924069960e2ca403480f906162bc2034c40d001201a455a8a7904d217b458a80879cea2c8a034c0090002431456080690103396459140799192431c57b8cbb1c9e01de18c8cc280df101c004864680d300242cf804680bf17b400481fb0a62167c1b7405da2320002025c0810001009e0048026807f20ec14a401b81aa006a01ad1bd0061009e86280008013009c00480c5006a009c05140258dde3934721876f00de1d32004c7e100be00940138249004e1f842db8c87061235c400440359b9600fc01a802707e61f849c08044807f0fcc3f093811cea00240138249007e012c2848cef16d217b42d681548097371c0138cf4806b009c5ff4009804e00245834027806a009c02583ed047101360f38e288097012c00480350fc60c5c58a404b8196009c01a83131a4500d601a804b0c3e031c5f9804d1cea012c30f8ca50b5a17b405783f3004e1f8410493811c9e31c4647850902a9013605c804b8fc200d4a0387631cea009c004804b009a0074063805d1c9e01dc60f8509180a30641c5816d0b5a07b4034803103f21e547388c1480ef012c18b804d1c9e009c0438e75004e34c202ec035018e2f9c03b804b0a12013400e87e1006a501c3b180090d5617b40b685ad041207b40348155189e00c461d83a300ba05f462e819f1c6901de0138c6e809b012c01f83f30fc24e04064404b866600d416a804d0fc2501c3b18e7507e600fc0048089015a05b400e80b1077239ac9c086c3159a08245868afd081e1e5c148840d00ee0af4052807900962c9402e80c0819700240138b28806b1f848dc803481930c245af40b9807e1f842db8b56806b39d4199803f032e0fcc3f080c9070e00d409680b71eea16b463240b782d205b45ed4035807e393c73a83f30fc22cb479f80348163002457040af80122bc2013c0250252009a04acbd1016e345a013cdc700b2009a02ad40f1c523292013c05500121f8434a8dc70dde393404a91d70ec6022405b8013015e50ac01340af952e2c52056c00915690156004917b0fc21a546e386ef1c9a2b348eb87630eea1dbc02a8089012a02dc71480131072431c11f80fd00de34f204ac009158102260048b22804f2c34004c0090fc246e4013408784123412013c0090fc203240048027075e311a01ac16516dd009e00483f30fc2009c04393d11cea00d49c6842b0802104c5d08be7235a09fc2f7808901fa057a044c16902e22d02043c009007f1f849d340359b8e0022013c009006a1f841f9803f004e33cc5c293d117ba1f6c29e8763107a21bc07b8d031c7e31aa01fc009006a1f849bf8c6a802b377c03d828a801300ac00480c5010e0a64004802b002a090c3f085b704721f8c0438bdf0a7a20e4863830719aa00fc11686171116087201fc53d107a21bc2f783330c06106408a8803049a34140cf80f704ea1d8c2ce8287040100563f08e43066600243f180870056171c9f8809517be08b42f784070a2601ec300817b002a019c6988089028a026c714803f1f3e137441e819f0dca110445681950a9a14bc2cb40098146021c01587e106660024121851300f61804033809b09ba110409a8d17226e17b40b685ad045e2f4429e883d115a038c2a687630a5e466c3ed40a79a1e010c68b4009810e00ac3f085c71c864fc45e8810300f618040bd822d281a019c68b809b1c523e7c41c86e5218e06540538597033a0022053c19f038208f42058cfa812b3ea4043c02b021200d63f08035271a021c3f180a327e2021c3f18bd1005617d43f080950eee38f405682431c861b942d380a70e8633ec281872f009e343c46e85cb03424042056c7e1005602549f880870fc62f442f78035049608b406c81111a1e33ec2d2850308160a8a04ad3f1010e1f8c5e8802b006a17d468b859f012a090c053874319f6140c68780bb18ad) (ReplayFast.packedGroup 6 0xee006800917a22c5464c803b2841010659281cd159900ee005824b281900d607c8011001a0ab429e80551569006600682ad001217d430888cb107600b400c4017802e2e0a013c00d1792005c6804023801a2e8400b8c64803700240248022801b4fc434e8027003601b40058b0719ea003418b8c8680631c4c11940278d3a4fc401d8035009a00c4013800a80634fc4018801b007600d4026800b00da010202bc0091aee014a026cc1f06322b32020c1cd008100c601d83e100360e3c0ee80090062015c2fa804d0bda05b43638059089623344698763106a222420181f7033e016c00d800b001a257c02986e50dea013c457405b95c20c64637405380da00240c08b0c809b34c418c8b22806b1a7400d803501e20134004803b07c20e3ca268887110209a410f80b8806b0134004801b007609a401a404d8012006c2fb803b071e0f84a26888711021b1c0f8819f04a609a40058d011a5e1e644578c64809721b4022c5bb067e37d2020c60308320ffc10f8097117601f403385eb016a072c031875b01d214e4271867910ed00ee34e803b0256002c022804b0a0214242828d2d133e036c018801b1cea1fa40208d30809700243f4856e808b00ec691800b001a0c5c64c403b8d3a4fc401d850100162c545948503163e267c02280db1649011600d8e750fd22c8c020d4070ec6016201dd3f10076006c58a8b0d071601045928053159a08240434041803600242d381a70bb2233441a825a80774fc47278b14805f1d5c00540278c0a038200dc0270036002c0068b57005a0c4c5bd402d9c96002a00fc5f500120f8418c80911a09006e9f88027156900562e580b280230024000808f01f1002e008802b0016007c34e80118016181400a80450442002466a802d177617bc0088b5f009a14f40b48cd1107a20ec8de88ad119633342d686c704aa17642ef8cc90a0215340ae80a90b86035c22088251d15004600a800b005a2eec2f78605008a08840048001011e03e40088afd0bea142430988cb1076006c003402d80822bf40638076803f1814110803b005a38ec0394017801200ba00ac04b1cea012c6e38015003e012c1f9800b008a0ccc0ee812b002e02dc0cb82210c0a17ac297805b11961fa43ed876300ba142469880af0c3a2f7a02ec0090bb23e1c286819880b70fcc05b82ad03ba20ec455853d17b645140e1401788260fc4880920f127a005a025c04b23b2016a025c05b002a04ac00f800b008a0884025805f0539016e00a805b003e077400580450666065c05b806500120172032c12b003e002c022805f01f206aa02fc00907b6008c5e8405b8d3a012a02cc16d00bd012e00a90c50355005600f800b002a012c39c800b008a08840048ac123d60fcc1ed853d02d22c9441e8603115a46f42f58b230a5e16b40e1404b802a031c0054015803e002c022822100120054025805900e2016c12e8885107614f48de8bdc80b7002c11080ac80b347ac02d404b8016010400a800b04422c5404480090016011400f825d110e22043d2850100c9005600f800b008a0884004804b00b20ab402d806f0a7a05a441e883b115a221412e8d171a3a16b430182810a02005408f80d680df002c1138bdc80b7002456080991629016600580410096007c005804500122c545918b25080a099404b88870d3a2c7c44082551651012e00f800b008a17d40388b15164610142f68058803f007c00582210096016c0378b7b1cb22d5c1898ab500e246f45c2406f9cea016e00f804b165a002c02283331706065c0b8805b16f60c1c1878b57239e2e1a02dc0090fd23dfa025c00b008a0024000808f0096396407c830d007d012e051800b008a012c00580090002023c00882210c0a041404e404b8012023c00080f90106025201fc00916462b04017c03f1c51007e005804101f6007c1868ab4803f031c004804b16f5002e0178bf7003e0024017808f00162ffc59980f317e6016c60c8029183a0f6c5ca93d102ed016e004801f005e023c0058bff166617b40378b9507b614f402d8c1d1076371c03d860100ce232c60f801d04aa393c3ca8c1503a21c32037c02f0012007c047800b17fe2ccc9e8829901423072017c01f005e00240478b5f049203cc63d83e700de2eec02685ef02d2334401e80291a2101be004808f16be09249e88299198609a4668402f80f201bc00f802b017a00bc2068009011e002c05885ef001233cc5c28adb1cea3472017c009011e002c05e80c10012023c03d860104fe019c07e810f013600bc15793ff08a20662060c00919e634bc02b8046817b17bc004808f04ae2e1c079830b16ad00a605e8029237901e6037801f005601e45ef8e5906162eca058d1bd04fe00a6111802880f30024047800b178a2cb420685f7055a45145ed825728d201645ee80fd17a2371c13f405987c20162037c01f0056007c9e8821f0012023c005806f00f202b405880c1237a33ca060c01f001203c410f8261110e220405cd1bd001234d4597829f1a5502b68de8d1c80f3007c004808f001601bc07880ad016202e403c8cf28173007c00480f10bee098444388810d8e01e469740b1801203c40478079170902b607893d11a3a01e60a3822e80df002407893d1011e01e405680b116d233d40378503165e33b2058c009011e02c2056c00901e24f442fb808f16f6)) (q (ReplayFast.packedGroup 5 0x2f6a007c0030012001400781dd07b616b42d880132856005c10180431831005e00481af014d003e007801700222e14a158b32802f003c001800b0b3e005c1258b32802f002c00480011996005672c8c18801f000c0028009000e0004008859f001e0124040400f9cb2345a003c00916f6012455a4005801a00148a28b2d0b4e16c40528bdc800b0034004800100220ff42cf85a517b62f5c1d48777229a1bdc373804f11ba0052001c003000a0024007800b000e17bc00b853d107a20ec4378885119618442f9801904ea03dc0a4819f0ec6006c1f985630fbe467c36b86f5011601d200dc8bb181d006603f8c04802f003c0018009011e002c599807101562e12003c00d0032002a001c005001e17dc004808f0256002c17780170bde0fa401e861102d205bc0b388cb12f600e441d94691fae000c00340178016002404685f70436023c0068b2d17922ecc190838b2196252420581a307ce17744238849078e07c443982c317a20dac20893ba800b006c2f78009001e002c00280170a7a20ec46586110052009a00bc017001e006c0028009011e00a45c24017801e006c00485ef10ce232c41d800701aa4f6400540058012002c04683e90bde023c00b80230a7a05a441d803d11961844013865317e604cc08c814f0062307c18a801d0009009e05f919e804700240478b83170a011c3298b3280370034007801b1c9e2f4200dc00d001602345d980610279006603f8b94801f003c73a800f0036006405185ef0012396401d802306262d5c0498c90804717bc0048ab501262c3200cc01b07d217bc007800b0012008c0198019004e00d429e81690502371c41d803d1196010413c85091a5a010c69a40358bde002455a8b571b8e091c2848b868033006400540338012396401d8027002650ac0288009156a06bc5664027801217d41ed8ab528422d5a011c0a3001d006e0078e75001a2b045e8831923b22f7a00cc3f3059239743b0400f80120064007801b002203e40118035107622140a4805316dd008e006803280370f8400682ad001217d4013840303ad003e00c841d001a0ab4004800f01f2004ca158033006a20ec46586110bee01ac8bd400f80321074006800b0012181c2b8803f0036005c596809f00be003c495401780120f6c00b401b801a0ab400485f50c22232c41d803f0032002c00083fd05921bec00d800701aa0ba200dc009000243a42db83fd1ade0034005801b172a1e7c0dc80df0045006600682ad0016002400c80f90076371c026883b119618442ec85f700aa142400e8d3500fa307a02ac00b164a2b3403e801c809b006407c803b0016104400680350199) (q (ReplayFast.packedGroup 4 0x169c676804319e5003e0028001000617bc0048b0719ea14241238e59190d001e0518000800b00340018bc48003000c5838cf50a1200341568bc519de00240008b690b5a176412388cb190e22ac07c90e90ec60212000c00d055a000c5e28cef00120004008859f10ce14c4465883b115643a437d87630a961104002861f19c900168af80d509c5000e016800300160024003808f011a001400783e90026005c29e85ad0b6220ec00a8885071e052403081e31921005e00785ef00122dec5b78b850292221441d903f1c52058c7248b82801f00340048bc917a24514596832102920e241f085a70b6222145ee804b17ad0016004800b011a0014009800f0b5a16c400a818500c202fc004808f0016080c05d826c802b345c68780431a39003e0058009011a023c5bd8b5700c2003a009c009011e169c0158036801f0c545c340078006002c004800f00320fa400383db0a7a16b42d880f9002620ec00b888500ae092c6074007800e004407c8b7b00362ad2003c003001e00642cf8007002a2dec55a81211cb2006e1898b56802b000c2cf800b001200041258014800f002c00480070002008472c800d007e007c68b4019801a00245e48bd106420f840a48389110a21b400c9145165a169c2d88bdd008a2f5a00cc00d00120004008859f1cb2) (ReplayFast.packedGroup 3 0x3000a047400040058bfa0002001c50f0003002c01280010fd2001400480070632000a005c0070005000600083fa8013000469b4007800203ba002c0011a41000e5938001801201a4000800b00fe001c0018bff00060024000808f16d200142d6801119dd001600680050006002c0048001011a321c1f5808f16d217bc01e816b005233ba006c00500060024000808f16d217bc67985a72196393c66f400780060024000808f000a00246728b69035e2ffa000c007005e0002003c00d0006002c0048b07178a3394024824b17fd00060008003001e001c008cb690b62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34646 : (runProg 6 (evenMask 217) (s34646,get4 s34646 0) p34646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h63 h80 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s34646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,(R (R Z7458 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z599,Z4326,Z599,Z599⟩,⟨Z1553,Z5248,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6346 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z126 65),Z3613,Z7750,(R u65 Z126 65)⟩,⟨(R Z958 u20 20),Z4651,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1824,Z5436,Z1824,Z1824⟩,⟨(R u113 Z2557 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,Z3852,Z314,Z314⟩,⟨(R Z1197 u88 88),Z4828,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,(R (R Z5692 u63 63) u127 127),Z2030,Z2030⟩,⟨(R Z2810 u39 39),(R (R Z6939 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z496,(R (R Z4120 u63 63) u127 127),Z496,Z496⟩,⟨Z1410,(R (R Z5020 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2212,Z6094,Z2212,Z2212⟩,⟨(R u126 Z2991 126),Z7251,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3384,(R (R Z7482 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4384,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u24 Z1624 24),(R Z5313 u20 20),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R Z2482 u110 110),Z6410,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z173,Z3649,Z7799,Z173⟩,⟨Z988,(R (R Z4719 u63 63) u127 127),Z988,Z988⟩,⟨Z1846,Z5488,Z1846,Z1846⟩,⟨(R u113 Z2605 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,(R Z3988 u20 20),Z343,Z343⟩,⟨(R u29 Z1255 29),Z4885,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z2067 102),(R (R Z5746 u63 63) u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u24 Z2847 24),Z7021,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z513,Z4174,Z513,Z513⟩,⟨Z1445,(R (R (R Z5087 u20 20) u63 63) u127 127),Z1445,Z1445⟩,⟨Z2244,Z6162,Z2244,Z2244⟩,⟨(R u124 Z3080 124),Z7309,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,Z7533,(R u1 Z41 1)⟩,⟨Z767,(R (R Z4466 u63 63) u127 127),Z767,Z767⟩,⟨Z1712,(R Z5342 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6538,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3735,Z189,Z189⟩,⟨(R Z1041 u88 88),(R (R Z4767 u63 63) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1862,Z5538,Z1862,Z1862⟩,⟨(R u124 Z2662 124),Z6838,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z380,Z4030,Z380,Z380⟩,⟨Z1341,(R Z4945 u20 20),Z1341,Z1341⟩,⟨Z2136,Z5966,Z2136,Z2136⟩,⟨Z2877,Z7084,Z2877,Z2877⟩⟩,⟨⟨Z548,Z4239,Z548,Z548⟩,⟨(R u29 Z1472 29),Z5121,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 Z2274 124),Z6238,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3097 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z7616,Z88⟩,⟨(R Z905 u20 20),Z4528,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1789,(R Z5398 u20 20),Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6614,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z275,Z3799,Z275,Z275⟩,⟨Z1140,(R (R (R Z4798 u20 20) u63 63) u127 127),Z1140,Z1140⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z5598,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u126 Z2762 126),Z6862,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z455,Z4066,Z455,Z455⟩,⟨Z1365,Z4981,Z1365,Z1365⟩,⟨Z2177,Z6027,Z2177,Z2177⟩,⟨(R Z2942 u125 125),Z7156,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z568,(R Z4276 u20 20),Z568,Z568⟩,⟨(R u29 Z1501 29),(R Z5193 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2304 45),(R (R Z6307 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3264,(R (R Z7436 u16 16) u80 80),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3339,(R (R Z7462 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z607,Z4350,Z607,Z607⟩,⟨(R u29 Z1564 29),Z5261,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2447,Z6362,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z130 65),Z3619,Z7762,(R u65 Z130 65)⟩,⟨Z967,Z4660,Z967,Z967⟩,⟨Z1828,Z5443,Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6747,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3857,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1204 24),Z4839,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2050,Z5711,Z2050,Z2050⟩,⟨Z2817,Z6951,Z2817,Z2817⟩⟩,⟨⟨Z500,(R Z4128 u20 20),Z500,Z500⟩,⟨Z1414,Z5058,Z1414,Z1414⟩,⟨Z2224,(R (R Z6110 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R Z3022 u60 60) u63 63),Z7275,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,(R (R Z7487 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z694 u16 16),Z4407,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1655 u80 80),(R Z5320 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6426,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨Z177,Z3691,Z7814,Z177⟩,⟨Z1023,Z4736,Z1023,Z1023⟩,⟨Z1850,(R (R Z5498 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u113 Z2615 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z347,Z3996,Z347,Z347⟩,⟨(R u93 Z1287 93),(R (R Z4900 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2074,Z5775,Z2074,Z2074⟩,⟨(R u24 Z2853 24),(R (R Z7053 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z524,(R (R Z4188 u63 63) u127 127),Z524,Z524⟩,⟨(R u124 Z1449 124),Z5091,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2251,Z6178,Z2251,Z2251⟩,⟨(R u124 Z3084 124),Z7317,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,Z7548,(R u1 Z45 1)⟩,⟨(R Z773 u80 80),Z4471,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1736,(R Z5353 u20 20),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z6558,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z193,Z3758,Z193,Z193⟩,⟨(R u93 Z1070 93),Z4773,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1866,(R (R Z5550 u63 63) u127 127),Z1866,Z1866⟩,⟨(R u124 Z2671 124),Z6842,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4034,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1349,(R (R (R Z4951 u20 20) u63 63) u127 127),Z1349,Z1349⟩,⟨Z2156,Z5978,Z2156,Z2156⟩,⟨(R Z2888 u88 88),Z7089,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z555,(R Z4253 u20 20),Z555,Z555⟩,⟨(R u93 Z1484 93),(R (R Z5137 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2280 124),Z6258,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3101 124),(R (R Z7407 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,Z7705,(R u1 Z92 1)⟩,⟨Z920,Z4540,Z920,Z920⟩,⟨(R u103 Z1798 103),(R Z5404 u20 20),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),Z6630,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3814,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1145 u88 88),Z4802,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2010 103),Z5611,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u102 Z2770 102),Z6868,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z471,Z4080,Z471,Z471⟩,⟨Z1380,(R (R Z4990 u63 63) u127 127),Z1380,Z1380⟩,⟨(R Z2184 u110 110),(R (R Z6042 u16 16) u80 80),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7188 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z575,(R Z4300 u20 20),Z575,Z575⟩,⟨(R u29 Z1506 29),Z5208,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 (R u124 Z3303 124) 126),(R (R Z7442 u16 16) u80 80),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3355,(R (R Z7468 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z614 u80 80),(R (R Z4367 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1581 93),Z5271,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2458 u16 16),Z6378,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z159,Z3635,Z7770,Z159⟩,⟨Z971,Z4679,Z971,Z971⟩,⟨Z1832,(R (R Z5453 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u49 Z2587 49),Z6754,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z332,Z3875,Z332,Z332⟩,⟨(R u24 Z1211 24),Z4852,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5732,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u103 Z2829 103),Z6992,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z504,Z4143,Z504,Z504⟩,⟨(R (R Z1437 u20 20) u60 60),Z5067,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2235,Z6130,Z2235,Z2235⟩,⟨(R u124 Z3028 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3430,Z7495,(R u65 Z32 65)⟩,⟨(R (R Z720 u80 80) u110 110),(R (R Z4420 u63 63) u127 127),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1659,(R Z5329 u20 20),Z1659,Z1659⟩,⟨(R u49 Z2493 49),Z6446,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z181,Z3716,Z7823,Z181⟩,⟨Z1030,Z4744,Z1030,Z1030⟩,⟨Z1854,Z5514,Z1854,Z1854⟩,⟨Z2628,Z6796,Z2628,Z2628⟩⟩,⟨⟨Z357,Z4006,Z357,Z357⟩,⟨Z1304,Z4933,Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R (R Z5849 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u24 Z2858 24),(R (R Z7069 u16 16) u80 80),(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z539,Z4198,Z539,Z539⟩,⟨Z1453,Z5098,Z1453,Z1453⟩,⟨Z2260,Z6198,Z2260,Z2260⟩,⟨(R u124 Z3089 124),Z7376,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z7581,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4488,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1751 102),(R Z5363 u20 20),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2515 113),Z6574,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),(R Z4785 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1870,(R (R Z5576 u63 63) u127 127),Z1870,Z1870⟩,⟨(R u49 Z2682 49),Z6849,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4047 u63 63) u127 127),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1354,Z4956,Z1354,Z1354⟩,⟨Z2160,Z5998,Z2160,Z2160⟩,⟨(R Z2892 u88 88),Z7100,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z559,(R Z4260 u20 20),Z559,Z559⟩,⟨(R u93 Z1489 93),(R (R Z5147 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2285 124),Z6278,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7413 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3574,Z7733,(R u1 Z102 1)⟩,⟨Z927,Z4562,Z927,Z927⟩,⟨(R u103 Z1810 103),Z5419,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2549 113),Z6658,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3821,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1154 24),(R (R Z4812 u63 63) u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2020 103),Z5639,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u126 Z2775 126),(R (R Z6886 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z478,Z4096,Z478,Z478⟩,⟨Z1394,Z5002,Z1394,Z1394⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,⟨(R u124 Z2976 124),(R (R Z7193 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z585,Z4313,Z585,Z585⟩,⟨(R u93 Z1529 93),Z5218,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2336 45),(R (R Z6323 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3308 124),(R (R Z7446 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R (R Z7475 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4380,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2466,Z6390,Z2466,Z2466⟩⟩,⟨⟨(R Z165 u20 20),Z3642,Z7793,(R Z165 u20 20)⟩,⟨Z983,(R (R Z4706 u63 63) u127 127),Z983,Z983⟩,⟨Z1836,(R (R Z5463 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z6763,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3976,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1221 24),Z4862,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u103 Z2063 103),Z5738,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2841,Z7009,Z2841,Z2841⟩⟩,⟨⟨Z509,Z4162,Z509,Z509⟩,⟨Z1441,(R Z5077 u20 20),Z1441,Z1441⟩,⟨Z2239,Z6146,Z2239,Z2239⟩,⟨(R u124 Z3035 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,Z7522,(R u1 Z37 1)⟩,⟨(R Z745 u16 16),Z4432,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5336 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),Z6506,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z185,Z3726,Z7829,Z185⟩,⟨(R Z1037 u88 88),Z4755,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1858,Z5528,Z1858,Z1858⟩,⟨(R (R Z2652 u20 20) u60 60),Z6809,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u24 Z365 24),Z4012,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1322,(R Z4939 u20 20),Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R (R Z5895 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,(R (R Z7078 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z544,Z4214,Z544,Z544⟩,⟨(R u124 Z1457 124),Z5111,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2269,Z6218,Z2269,Z2269⟩,⟨(R u124 Z3093 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,Z7611,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4514,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z5376 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z6594,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z261,Z3793,Z261,Z261⟩,⟨(R u24 Z1107 24),(R Z4792 u20 20),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 Z1969 102),Z5591,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2755 u38 38) u62 62),Z6854,(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨Z429,Z4052,Z429,Z429⟩,⟨Z1358,Z4966,Z1358,Z1358⟩,⟨Z2166,Z6018,Z2166,Z2166⟩,⟨(R u113 Z2927 113),Z7144,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z563,(R Z4267 u20 20),Z563,Z563⟩,⟨(R u93 Z1494 93),Z5174,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7421 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,Z7742,(R u65 Z116 65)⟩,⟨Z933,Z4576,Z933,Z933⟩,⟨Z1820,Z5427,Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6694,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3842,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1186,Z4820,Z1186,Z1186⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5659,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u102 Z2779 102),Z6925,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z489,Z4107,Z489,Z489⟩,⟨Z1406,Z5008,Z1406,Z1406⟩,⟨Z2199,Z6078,Z2199,Z2199⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7197 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4318,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5237,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2395 45),(R (R Z6339 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,(R (R Z7452 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,(R (R Z7459 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z600,Z4330,Z600,Z600⟩,⟨(R u29 Z1554 29),Z5254,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),(R (R Z6347 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z127 65),Z3614,Z7751,(R u65 Z127 65)⟩,⟨(R Z959 u20 20),Z4652,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1825,Z5437,Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6729,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z321,Z3854,Z321,Z321⟩,⟨(R Z1198 u88 88),Z4831,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2047,(R (R Z5697 u63 63) u127 127),Z2047,Z2047⟩,⟨(R (R Z2811 u39 39) u63 63),(R (R Z6944 u16 16) u80 80),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨Z497,Z4123,Z497,Z497⟩,⟨Z1411,(R (R Z5041 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2217,Z6098,Z2217,Z2217⟩,⟨Z2999,Z7256,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3385,(R (R Z7484 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4402,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1629 u16 16),(R Z5314 u20 20),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6414,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z174,Z3651,Z7800,Z174⟩,⟨Z1017,(R (R Z4720 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1847,Z5490,Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3990,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1266 29),(R (R Z4888 u63 63) u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u102 Z2068 102),(R (R Z5749 u63 63) u127 127),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u24 Z2849 24),Z7030,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨Z518,Z4175,Z518,Z518⟩,⟨(R u124 Z1446 124),Z5088,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2246,Z6166,Z2246,Z2246⟩,⟨(R u124 Z3081 124),Z7310,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,Z7538,(R u1 Z42 1)⟩,⟨Z768,(R (R Z4467 u63 63) u127 127),Z768,Z768⟩,⟨(R Z1733 u38 38),(R Z5345 u20 20),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2506 113),Z6542,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z190,Z3737,Z190,Z190⟩,⟨Z1042,(R Z4768 u20 20),Z1042,Z1042⟩,⟨Z1863,(R (R Z5541 u63 63) u127 127),Z1863,Z1863⟩,⟨(R u124 Z2663 124),Z6839,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z383,Z4031,Z383,Z383⟩,⟨Z1344,(R Z4946 u20 20),Z1344,Z1344⟩,⟨Z2150,(R (R Z5970 u16 16) u80 80),Z2150,Z2150⟩,⟨Z2878,Z7085,Z2878,Z2878⟩⟩,⟨⟨Z550,(R (R Z4250 u63 63) u127 127),Z550,Z550⟩,⟨(R u29 Z1475 29),Z5123,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2276 124),Z6242,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3098 124),(R (R Z7404 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,Z7617,(R u1 Z89 1)⟩,⟨(R Z906 u20 20),Z4536,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1791 u39 39),(R Z5399 u20 20),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),Z6618,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z3800,Z276,Z276⟩,⟨(R Z1142 u88 88),Z4799,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5604,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2764,Z6863,Z2764,Z2764⟩⟩,⟨⟨Z459,Z4070,Z459,Z459⟩,⟨Z1368,Z4984,Z1368,Z1368⟩,⟨Z2178,Z6030,Z2178,Z2178⟩,⟨Z2946,Z7157,Z2946,Z2946⟩⟩,⟨⟨Z569,(R Z4288 u20 20),Z569,Z569⟩,⟨(R u29 Z1502 29),(R Z5198 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2312 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3284,(R (R Z7437 u16 16) u80 80),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R (R Z7465 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z611,Z4354,Z611,Z611⟩,⟨(R u29 Z1565 29),Z5262,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2449,Z6366,Z2449,Z2449⟩⟩,⟨⟨Z139,Z3620,Z7765,Z139⟩,⟨Z968,(R (R Z4671 u63 63) u127 127),Z968,Z968⟩,⟨Z1829,Z5447,Z1829,Z1829⟩,⟨(R u49 Z2578 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z328,Z3861,Z328,Z328⟩,⟨(R u24 Z1205 24),Z4845,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5712,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2819 103),Z6953,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z501,Z4130,Z501,Z501⟩,⟨Z1416,Z5062,Z1416,Z1416⟩,⟨Z2229,Z6114,Z2229,Z2229⟩,⟨(R Z3023 u60 60),Z7277,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R (R Z7488 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z695 u16 16),Z4408,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5323 u20 20),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),Z6434,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z178,Z3708,Z7816,Z178⟩,⟨Z1024,Z4737,Z1024,Z1024⟩,⟨Z1851,Z5499,Z1851,Z1851⟩,⟨(R u113 Z2616 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3998,Z353,Z353⟩,⟨(R u93 Z1292 93),Z4911,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2075,(R (R Z5778 u63 63) u127 127),Z2075,Z2075⟩,⟨(R u24 Z2855 24),Z7054,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z525,(R Z4190 u20 20),Z525,Z525⟩,⟨Z1450,Z5092,Z1450,Z1450⟩,⟨Z2253,Z6182,Z2253,Z2253⟩,⟨(R u124 Z3085 124),Z7318,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,Z7549,(R u65 Z62 65)⟩,⟨(R Z774 u80 80),Z4472,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1737 u38 38),(R Z5357 u20 20),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2512 113),Z6562,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨(R u93 Z1076 93),Z4774,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1867,Z5566,Z1867,Z1867⟩,⟨(R u124 Z2672 124),Z6843,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4036,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1350,Z4953,Z1350,Z1350⟩,⟨Z2157,Z5986,Z2157,Z2157⟩,⟨(R Z2889 u88 88),Z7091,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z556,(R Z4254 u20 20),Z556,Z556⟩,⟨(R u93 Z1485 93),Z5141,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2282 124),Z6262,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3102 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3547,Z7711,(R u1 Z99 1)⟩,⟨Z921,(R (R Z4550 u63 63) u127 127),Z921,Z921⟩,⟨Z1799,(R (R (R Z5407 u20 20) u63 63) u127 127),Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z6638,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3816,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1146,Z4803,Z1146,Z1146⟩,⟨(R u103 Z2011 103),Z5613,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u126 Z2771 126),Z6877,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z472,Z4082,Z472,Z472⟩,⟨Z1381,Z4991,Z1381,Z1381⟩,⟨(R Z2185 u110 110),Z6046,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z2970 u60 60),(R (R Z7189 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z579,(R (R (R Z4310 u20 20) u63 63) u127 127),Z579,Z579⟩,⟨(R u29 Z1508 29),Z5210,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R Z6315 u16 16) u80 80),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩,⟨(R u126 Z3305 126),(R (R Z7443 u16 16) u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3357,(R (R Z7471 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z615,(R (R Z4368 u63 63) u127 127),Z615,Z615⟩,⟨(R u93 Z1582 93),Z5273,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2459 u16 16),Z6382,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R Z162 u20 20),Z3637,Z7775,(R Z162 u20 20)⟩,⟨Z972,Z4680,Z972,Z972⟩,⟨Z1833,Z5454,Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6755,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3881,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1215 24),Z4855,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5733,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u103 Z2832 103),Z6994,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z506,Z4146,Z506,Z506⟩,⟨(R (R Z1438 u20 20) u60 60),Z5069,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2236,Z6134,Z2236,Z2236⟩,⟨(R u124 Z3029 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,Z7513,(R u65 Z34 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4422,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5330 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),Z6494,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z182,Z3719,Z7824,Z182⟩,⟨Z1031,Z4747,Z1031,Z1031⟩,⟨Z1855,Z5517,Z1855,Z1855⟩,⟨(R Z2649 u60 60),Z6797,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u24 Z359 24),Z4007,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1307,(R (R Z4936 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u24 Z2859 24),(R (R Z7073 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z541,Z4206,Z541,Z541⟩,⟨(R u124 Z1454 124),(R (R Z5101 u63 63) u127 127),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2266 u60 60),Z6202,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3090 124),Z7380,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,Z7590,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4498,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1755 102),(R Z5366 u20 20),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2516 113),Z6578,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z244 u101 101),Z3764,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1091,(R Z4786 u20 20),Z1091,Z1091⟩,⟨(R u102 Z1962 102),(R (R Z5580 u63 63) u127 127),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2708 113),Z6850,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4048 u63 63) u127 127),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1355,Z4960,Z1355,Z1355⟩,⟨Z2161,Z6002,Z2161,Z2161⟩,⟨Z2893,Z7121,Z2893,Z2893⟩⟩,⟨⟨Z560,(R Z4262 u20 20),Z560,Z560⟩,⟨(R u93 Z1490 93),Z5150,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2287 124),Z6282,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u126 Z3195 126),(R (R Z7415 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,Z7734,(R u1 Z103 1)⟩,⟨Z930,Z4564,Z930,Z930⟩,⟨Z1815,Z5420,Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6662,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3823,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1155 24),Z4814,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2021 103),(R (R Z5642 u63 63) u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u102 Z2776 102),Z6900,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z483,Z4100,Z483,Z483⟩,⟨Z1395,Z5005,Z1395,Z1395⟩,⟨Z2191,Z6066,Z2191,Z2191⟩,⟨(R u126 Z2979 126),(R (R Z7194 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4314,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5221 u63 63) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2382,(R (R Z6326 u16 16) u80 80),Z2382,Z2382⟩,⟨(R u124 Z3309 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R (R Z7477 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4381,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1604 u127 127),Z5299,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2467,Z6394,Z2467,Z2467⟩⟩,⟨⟨(R Z166 u20 20),Z3644,Z7795,(R Z166 u20 20)⟩,⟨Z984,(R (R Z4707 u63 63) u127 127),Z984,Z984⟩,⟨Z1837,Z5466,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z340,Z3978,Z340,Z340⟩,⟨(R u24 (R Z1224 u20 20) 24),Z4863,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨(R u103 Z2064 103),Z5739,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2843,Z7015,Z2843,Z2843⟩⟩,⟨⟨Z510,Z4164,Z510,Z510⟩,⟨Z1442,(R Z5078 u20 20),Z1442,Z1442⟩,⟨Z2240,Z6150,Z2240,Z2240⟩,⟨Z3045,(R (R Z7305 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,Z7524,(R u1 Z38 1)⟩,⟨(R Z746 u16 16),Z4442,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5339 u20 20) u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2498 49),Z6518,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z186,Z3729,Z7831,Z186⟩,⟨(R Z1038 u88 88),Z4758,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1859,(R (R Z5531 u63 63) u127 127),Z1859,Z1859⟩,⟨(R (R Z2653 u20 20) u60 60),Z6817,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z366,Z4022,Z366,Z366⟩,⟨Z1323,(R Z4940 u20 20),Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z5954,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,(R (R Z7080 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z545,Z4226,Z545,Z545⟩,⟨(R u124 Z1458 124),(R (R Z5114 u63 63) u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2270,Z6230,Z2270,Z2270⟩,⟨(R u124 Z3094 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,Z7613,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4516,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1786 u39 39),(R Z5377 u20 20),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2521 113),Z6598,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z268,Z3794,Z268,Z268⟩,⟨(R u24 Z1108 24),(R Z4793 u20 20),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z5593,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R Z2757 u38 38),Z6855,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z4055,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,Z4967,Z1359,Z1359⟩,⟨Z2170,Z6022,Z2170,Z2170⟩,⟨(R u113 Z2928 113),Z7151,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z564,(R Z4270 u20 20),Z564,Z564⟩,⟨(R u93 Z1496 93),(R (R Z5177 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2298 45),(R (R Z6295 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z7422 u16 16) u80 80),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z7747,(R u65 Z117 65)⟩,⟨Z934,(R (R Z4587 u63 63) u127 127),Z934,Z934⟩,⟨Z1821,(R (R Z5430 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6698,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z294,Z3843,Z294,Z294⟩,⟨Z1193,Z4822,Z1193,Z1193⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R Z5662 u63 63) u127 127),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u126 (R u102 Z2780 102) 126),Z6931,(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z491,(R (R Z4117 u63 63) u127 127),Z491,Z491⟩,⟨Z1407,(R (R Z5011 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2209,Z6082,Z2209,Z2209⟩,⟨(R u124 Z2988 124),(R (R Z7199 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z593,Z4321,Z593,Z593⟩,⟨(R u93 Z1534 93),Z5240,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3320,(R (R Z7453 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R (R Z7460 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z605,Z4332,Z605,Z605⟩,⟨(R u29 Z1555 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6350,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3615,Z7753,(R u65 Z128 65)⟩,⟨(R Z960 u20 20),Z4656,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1826,Z5439,Z1826,Z1826⟩,⟨Z2575,Z6730,Z2575,Z2575⟩⟩,⟨⟨(R Z323 u39 39),Z3855,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1199 u88 88),Z4834,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2048,(R (R Z5704 u63 63) u127 127),Z2048,Z2048⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R Z6945 u16 16) u80 80),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z498,Z4124,Z498,Z498⟩,⟨Z1412,(R (R Z5046 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2220,Z6102,Z2220,Z2220⟩,⟨(R (R Z3020 u60 60) u63 63),Z7264,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3388,(R (R Z7485 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4405,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5316 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6418,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z175,Z3689,Z7801,Z175⟩,⟨Z1018,Z4733,Z1018,Z1018⟩,⟨Z1848,(R (R Z5493 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2613 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3991,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),(R (R Z4893 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z2069 102),(R (R Z5773 u63 63) u127 127),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u24 Z2850 24),Z7035,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z519,(R (R Z4186 u63 63) u127 127),Z519,Z519⟩,⟨Z1447,Z5089,Z1447,Z1447⟩,⟨Z2247,Z6170,Z2247,Z2247⟩,⟨(R u124 Z3082 124),Z7314,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,Z7546,(R u1 Z43 1)⟩,⟨(R Z771 u80 80),(R (R Z4468 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1734 u38 38),(R Z5348 u20 20),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2507 113),Z6546,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z191,Z3741,Z191,Z191⟩,⟨(R u29 Z1044 29),Z4769,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,Z5545,Z1864,Z1864⟩,⟨(R u124 Z2668 124),Z6840,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z386,Z4032,Z386,Z386⟩,⟨Z1347,(R Z4947 u20 20),Z1347,Z1347⟩,⟨Z2151,(R (R Z5971 u16 16) u80 80),Z2151,Z2151⟩,⟨Z2883,Z7086,Z2883,Z2883⟩⟩,⟨⟨Z551,(R (R Z4251 u63 63) u127 127),Z551,Z551⟩,⟨(R u29 Z1476 29),(R (R Z5126 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2277,Z6250,Z2277,Z2277⟩,⟨(R u124 Z3099 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,Z7690,(R u1 Z90 1)⟩,⟨(R Z907 u20 20),Z4538,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1796 103),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2527 49),Z6622,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3811,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1143 u88 88),Z4800,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2008 103),(R (R Z5607 u63 63) u127 127),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u126 (R u102 Z2768 102) 126),Z6864,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z460,Z4074,Z460,Z460⟩,⟨Z1369,Z4986,Z1369,Z1369⟩,⟨Z2182,Z6034,Z2182,Z2182⟩,⟨(R (R Z2967 u60 60) u62 62),Z7171,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z573,(R Z4296 u20 20),Z573,Z573⟩,⟨(R u29 Z1503 29),(R Z5204 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2318 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u126 (R u124 Z3301 124) 126),(R (R Z7438 u16 16) u80 80),(R u126 (R u124 Z3301 124) 126),(R u126 (R u124 Z3301 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R (R Z7466 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z612 u80 80),Z4356,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),Z5264,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2452,Z6374,Z2452,Z2452⟩⟩,⟨⟨Z141,Z3632,Z7767,Z141⟩,⟨Z969,(R (R Z4672 u63 63) u127 127),Z969,Z969⟩,⟨Z1830,Z5448,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6750,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z329,Z3866,Z329,Z329⟩,⟨(R u24 Z1209 24),(R (R Z4848 u63 63) u127 127),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5713,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2820,Z6958,Z2820,Z2820⟩⟩,⟨⟨Z502,Z4134,Z502,Z502⟩,⟨Z1419,Z5063,Z1419,Z1419⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨(R (R Z3024 u60 60) u63 63),Z7291,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,Z7491,(R u65 Z30 65)⟩,⟨Z714,(R (R Z4418 u63 63) u127 127),Z714,Z714⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5326 u20 20) u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),Z6438,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z179,Z3710,Z7818,Z179⟩,⟨Z1025,Z4738,Z1025,Z1025⟩,⟨Z1852,(R (R Z5502 u63 63) u127 127),Z1852,Z1852⟩,⟨(R u113 Z2617 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z4002,Z354,Z354⟩,⟨(R u93 Z1293 93),(R (R Z4920 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2076,(R (R Z5785 u63 63) u127 127),Z2076,Z2076⟩,⟨(R u24 Z2856 24),Z7067,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z531,(R Z4191 u20 20),Z531,Z531⟩,⟨Z1451,Z5095,Z1451,Z1451⟩,⟨Z2255,Z6190,Z2255,Z2255⟩,⟨(R u124 Z3086 124),Z7361,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,Z7550,(R u65 Z63 65)⟩,⟨Z776,Z4474,Z776,Z776⟩,⟨(R u102 Z1749 102),(R Z5359 u20 20),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2513 113),Z6566,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),(R (R Z4783 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1868,(R (R Z5571 u63 63) u127 127),Z1868,Z1868⟩,⟨(R u124 Z2674 124),Z6847,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4045 u63 63) u127 127),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1352,Z4954,Z1352,Z1352⟩,⟨Z2158,Z5990,Z2158,Z2158⟩,⟨(R Z2890 u88 88),Z7092,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z557,(R Z4256 u20 20),Z557,Z557⟩,⟨(R u93 Z1486 93),Z5142,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2283,Z6266,Z2283,Z2283⟩,⟨(R u124 Z3103 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,Z7713,(R u1 Z100 1)⟩,⟨Z922,(R (R Z4551 u63 63) u127 127),Z922,Z922⟩,⟨(R u103 Z1808 103),(R (R (R Z5411 u20 20) u63 63) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2531 49),Z6646,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z285,Z3817,Z285,Z285⟩,⟨(R Z1147 u88 88),Z4806,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2012 103),(R (R Z5616 u63 63) u127 127),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2773,Z6880,Z2773,Z2773⟩⟩,⟨⟨Z475,Z4084,Z475,Z475⟩,⟨Z1383,Z4996,Z1383,Z1383⟩,⟨(R Z2187 u110 110),Z6050,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7191 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z580,(R (R (R Z4311 u20 20) u63 63) u127 127),Z580,Z580⟩,⟨(R u93 Z1527 93),Z5211,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 Z3306 126),(R (R Z7444 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R (R Z7472 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z616 u80 80),Z4374,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2460 u16 16),Z6383,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z163,Z3639,Z7781,Z163⟩,⟨Z979,(R (R Z4691 u63 63) u127 127),Z979,Z979⟩,⟨Z1834,Z5459,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z6758,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z334,(R Z3910 u20 20),Z334,Z334⟩,⟨(R u24 Z1216 24),(R (R Z4858 u63 63) u127 127),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 Z2061 103),Z5734,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2835 u127 127),Z7002,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z507,Z4150,Z507,Z507⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5072 u63 63) u127 127),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2237,Z6138,Z2237,Z2237⟩,⟨(R u124 Z3033 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z7515,Z35⟩,⟨(R Z722 u110 110),Z4426,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5333 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2495 49),Z6498,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z183,Z3724,Z7826,Z183⟩,⟨Z1035,(R (R Z4750 u63 63) u127 127),Z1035,Z1035⟩,⟨Z1856,(R (R Z5520 u63 63) u127 127),Z1856,Z1856⟩,⟨(R (R Z2650 u20 20) u60 60),Z6799,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z360,Z4008,Z360,Z360⟩,⟨Z1310,(R Z4937 u20 20),Z1310,Z1310⟩,⟨(R u109 Z2115 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u24 Z2860 24),(R (R Z7074 u16 16) u80 80),(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨Z542,Z4207,Z542,Z542⟩,⟨(R u124 Z1455 124),Z5104,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2267 u60 60),Z6206,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3091 124),Z7382,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,Z7596,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4510 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1756 102),(R Z5369 u20 20),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2517 113),Z6586,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3767,Z247,Z247⟩,⟨Z1095,(R Z4788 u20 20),Z1095,Z1095⟩,⟨(R u102 Z1963 102),(R (R Z5583 u63 63) u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2731 u101 101) u125 125),Z6851,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z406,Z4050,Z406,Z406⟩,⟨Z1356,Z4962,Z1356,Z1356⟩,⟨Z2162,Z6006,Z2162,Z2162⟩,⟨(R u49 Z2895 49),Z7130,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z561,(R Z4265 u20 20),Z561,Z561⟩,⟨(R u93 Z1491 93),Z5153,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2288 124),Z6286,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u126 Z3199 126),(R (R Z7416 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3581,Z7740,(R u1 Z104 1)⟩,⟨Z931,Z4568,Z931,Z931⟩,⟨Z1818,Z5421,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6666,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3824,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1158 24),Z4815,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2022 103),(R (R Z5649 u63 63) u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z6902 u16 16) u80 80),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z486,Z4104,Z486,Z486⟩,⟨Z1400,Z5006,Z1400,Z1400⟩,⟨Z2197,Z6070,Z2197,Z2197⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7195 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4316,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1531 93),Z5231,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3317,(R (R Z7450 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R (R Z7478 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4382,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1606,(R (R Z5302 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2469,Z6398,Z2469,Z2469⟩⟩,⟨⟨(R Z167 u20 20),Z3645,Z7797,(R Z167 u20 20)⟩,⟨Z985,(R (R Z4708 u63 63) u127 127),Z985,Z985⟩,⟨Z1838,Z5469,Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z6778,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3983,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 (R Z1226 u20 20) 24),Z4864,(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨(R u103 Z2065 103),(R (R Z5742 u63 63) u127 127),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u24 Z2844 24),Z7017,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z511,Z4167,Z511,Z511⟩,⟨(R u124 Z1443 124),(R Z5081 u20 20),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2242,Z6154,Z2242,Z2242⟩,⟨(R Z3051 u127 127),(R (R Z7306 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,Z7530,(R u1 Z39 1)⟩,⟨(R Z747 u16 16),Z4454,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5340 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2499 49),Z6526,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z187,Z3730,Z7847,Z187⟩,⟨Z1039,Z4761,Z1039,Z1039⟩,⟨Z1860,Z5532,Z1860,Z1860⟩,⟨(R (R Z2654 u20 20) u60 60),Z6829,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u24 Z369 24),Z4024,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1327,(R Z4941 u20 20),Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z5958,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2871,(R (R Z7081 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z546,Z4227,Z546,Z546⟩,⟨(R u124 Z1459 124),Z5117,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 Z2271 124),(R (R Z6234 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3095 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,Z7614,(R u65 Z71 65)⟩,⟨Z883,Z4526,Z883,Z883⟩,⟨(R Z1787 u39 39),(R (R (R Z5381 u20 20) u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),Z6602,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3795,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1111 24),(R Z4794 u20 20),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z5594,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R (R Z2758 u38 38) u62 62),Z6856,(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4060 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,Z4969,Z1360,Z1360⟩,⟨Z2171,Z6025,Z2171,Z2171⟩,⟨(R u113 Z2933 113),Z7153,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,(R Z4272 u20 20),Z565,Z565⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5182 u63 63) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2300 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R Z7434 u16 16) u80 80),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,Z7748,(R u65 Z118 65)⟩,⟨Z936,(R (R Z4588 u63 63) u127 127),Z936,Z936⟩,⟨Z1822,Z5432,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6706,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3845,Z300,Z300⟩,⟨(R Z1195 u88 88),(R (R Z4825 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5666,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2787,(R (R Z6932 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z492,(R (R Z4118 u63 63) u127 127),Z492,Z492⟩,⟨Z1408,Z5014,Z1408,Z1408⟩,⟨Z2210,Z6086,Z2210,Z2210⟩,⟨(R u126 Z2989 126),(R (R Z7200 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z594,Z4322,Z594,Z594⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5241,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6342 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3321,(R (R Z7454 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3333,(R (R Z7461 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z606,Z4342,Z606,Z606⟩,⟨(R u29 Z1556 29),Z5258,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6358,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z129 65),Z3618,Z7756,(R u65 Z129 65)⟩,⟨Z962,Z4659,Z962,Z962⟩,⟨Z1827,(R (R Z5442 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u49 Z2576 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3856,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u24 Z1203 24),(R (R Z4837 u63 63) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2049,Z5710,Z2049,Z2049⟩,⟨(R u103 Z2816 103),Z6949,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z499,(R Z4126 u20 20),Z499,Z499⟩,⟨Z1413,(R (R Z5053 u63 63) u127 127),Z1413,Z1413⟩,⟨Z2223,Z6106,Z2223,Z2223⟩,⟨(R (R Z3021 u60 60) u63 63),Z7271,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3408,(R (R Z7486 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z671,Z4406,Z671,Z671⟩,⟨(R Z1654 u88 88),(R Z5317 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6422,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z176,Z3690,Z7802,Z176⟩,⟨Z1019,(R Z4735 u20 20),Z1019,Z1019⟩,⟨Z1849,Z5495,Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3994,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),(R (R Z4897 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2072 102),Z5774,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2852,Z7039,Z2852,Z2852⟩⟩,⟨⟨Z522,(R (R Z4187 u63 63) u127 127),Z522,Z522⟩,⟨(R u124 Z1448 124),Z5090,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2249,(R (R Z6174 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u124 Z3083 124),Z7316,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,Z7547,(R u1 Z44 1)⟩,⟨(R Z772 u80 80),Z4470,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1735 u38 38),(R (R (R Z5351 u20 20) u63 63) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2509 113),Z6554,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z192,Z3756,Z192,Z192⟩,⟨Z1065,Z4770,Z1065,Z1065⟩,⟨Z1865,Z5547,Z1865,Z1865⟩,⟨(R u124 Z2669 124),Z6841,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z392,Z4033,Z392,Z392⟩,⟨Z1348,(R Z4948 u20 20),Z1348,Z1348⟩,⟨Z2152,Z5974,Z2152,Z2152⟩,⟨Z2887,Z7088,Z2887,Z2887⟩⟩,⟨⟨Z554,(R (R Z4252 u63 63) u127 127),Z554,Z554⟩,⟨(R u29 Z1483 29),Z5127,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2278 124),Z6254,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3100 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,Z7696,(R u1 Z91 1)⟩,⟨Z908,Z4539,Z908,Z908⟩,⟨(R u103 Z1797 103),(R Z5403 u20 20),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2528 49),Z6626,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,Z3813,Z281,Z281⟩,⟨(R Z1144 u88 88),Z4801,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2009 103),Z5610,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u126 Z2769 126),Z6865,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z465,Z4078,Z465,Z465⟩,⟨Z1370,Z4987,Z1370,Z1370⟩,⟨(R Z2183 u110 110),Z6038,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7173 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z574,(R Z4298 u20 20),Z574,Z574⟩,⟨(R u29 Z1505 29),(R (R (R Z5207 u20 20) u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R (R Z7441 u16 16) u80 80),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,(R (R Z7467 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z613 u80 80),(R (R Z4366 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2457 u16 16),Z6375,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z148,Z3633,Z7769,Z148⟩,⟨Z970,Z4676,Z970,Z970⟩,⟨Z1831,Z5450,Z1831,Z1831⟩,⟨(R u49 Z2586 49),Z6753,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3868,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1210 24),Z4849,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z5716 u63 63) u127 127),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u103 Z2823 103),Z6970,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z503,Z4138,Z503,Z503⟩,⟨Z1425,Z5066,Z1425,Z1425⟩,⟨Z2232,Z6126,Z2232,Z2232⟩,⟨(R Z3025 u63 63),(R (R Z7293 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z7494,(R u65 Z31 65)⟩,⟨(R (R Z719 u80 80) u110 110),(R (R Z4419 u63 63) u127 127),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5328 u20 20),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2492 49),Z6442,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z180,Z3715,Z7819,Z180⟩,⟨Z1029,Z4741,Z1029,Z1029⟩,⟨Z1853,(R (R Z5505 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2626,(R (R Z6792 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u24 Z356 24),Z4003,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1299 93),Z4927,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,(R (R Z5842 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2857,(R (R Z7068 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z536,Z4194,Z536,Z536⟩,⟨(R u124 Z1452 124),Z5096,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2257,Z6194,Z2257,Z2257⟩,⟨(R u124 Z3087 124),Z7369,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,Z7551,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4487,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1750 102),(R (R (R Z5362 u20 20) u63 63) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2514 113),Z6570,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R Z4784 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1869,Z5573,Z1869,Z1869⟩,⟨Z2677,Z6848,Z2677,Z2677⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4046 u63 63) u127 127),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1353,Z4955,Z1353,Z1353⟩,⟨Z2159,Z5994,Z2159,Z2159⟩,⟨(R Z2891 u88 88),Z7093,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z558,(R Z4258 u20 20),Z558,Z558⟩,⟨(R u93 Z1487 93),Z5144,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2284 124),Z6270,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3104 124),(R (R Z7410 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,Z7714,(R u1 Z101 1)⟩,⟨Z923,(R (R Z4552 u63 63) u127 127),Z923,Z923⟩,⟨(R u103 Z1809 103),(R (R (R Z5414 u20 20) u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2532 49),Z6650,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3818,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1148,Z4809,Z1148,Z1148⟩,⟨(R u103 Z2013 103),(R (R Z5637 u63 63) u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u126 (R u102 Z2774 102) 126),Z6882,(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨Z476,Z4094,Z476,Z476⟩,⟨Z1386,(R (R Z5001 u63 63) u127 127),Z1386,Z1386⟩,⟨(R Z2188 u110 110),Z6058,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7192 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z581,(R (R (R Z4312 u20 20) u63 63) u127 127),Z581,Z581⟩,⟨(R u93 Z1528 93),Z5216,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3307 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R (R Z7473 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z617 u80 80),Z4378,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1591 93),Z5294,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2461 u16 16),Z6386,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R Z164 u20 20),Z3641,Z7790,(R Z164 u20 20)⟩,⟨Z980,(R (R Z4692 u63 63) u127 127),Z980,Z980⟩,⟨Z1835,Z5460,Z1835,Z1835⟩,⟨(R u49 Z2590 49),Z6761,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3974,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1217 24),Z4861,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u103 Z2062 103),(R (R Z5737 u63 63) u127 127),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2840,Z7008,Z2840,Z2840⟩⟩,⟨⟨Z508,Z4152,Z508,Z508⟩,⟨Z1440,(R Z5073 u20 20),Z1440,Z1440⟩,⟨Z2238,Z6142,Z2238,Z2238⟩,⟨(R u124 Z3034 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,Z7516,(R u1 Z36 1)⟩,⟨Z724,Z4430,Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5334 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),Z6502,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z184,Z3725,Z7828,Z184⟩,⟨(R Z1036 u88 88),(R Z4752 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1857,Z5522,Z1857,Z1857⟩,⟨(R Z2651 u20 20),Z6805,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u24 Z363 24),Z4010,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1321,(R Z4938 u20 20),Z1321,Z1321⟩,⟨(R u109 Z2116 109),(R (R Z5865 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,(R (R Z7075 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z543,Z4211,Z543,Z543⟩,⟨Z1456,Z5105,Z1456,Z1456⟩,⟨(R Z2268 u60 60),Z6210,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3092 124),Z7396,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,Z7604,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4512 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,(R (R (R Z5372 u20 20) u63 63) u127 127),Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z6590,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z255,Z3774,Z255,Z255⟩,⟨(R u24 Z1098 24),(R Z4789 u20 20),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u102 Z1966 102),Z5588,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2734,Z6853,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z4051,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,(R (R Z4965 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2164,Z6014,Z2164,Z2164⟩,⟨(R u113 Z2921 113),Z7136,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z562,(R Z4266 u20 20),Z562,Z562⟩,⟨(R u93 Z1493 93),(R (R Z5156 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2290,Z6290,Z2290,Z2290⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z7419 u16 16) u80 80),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,Z7741,(R u65 Z115 65)⟩,⟨Z932,Z4575,Z932,Z932⟩,⟨Z1819,Z5425,Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6690,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3825,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1167,Z4816,Z1167,Z1167⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5656,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u126 Z2778 126),Z6916,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z488,Z4106,Z488,Z488⟩,⟨Z1403,Z5007,Z1403,Z1403⟩,⟨Z2198,Z6074,Z2198,Z2198⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z7196 u16 16) u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4317,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,(R (R Z7451 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R (R Z7481 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4383,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u24 Z1617 24),(R (R Z5309 u63 63) u127 127),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2478,Z6406,Z2478,Z2478⟩⟩,⟨⟨Z172,Z3647,Z7798,Z172⟩,⟨Z986,(R (R Z4718 u63 63) u127 127),Z986,Z986⟩,⟨Z1845,(R (R Z5472 u63 63) u127 127),Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z3986 u20 20),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 (R Z1227 u20 20) 24),(R (R Z4867 u63 63) u127 127),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨(R u103 Z2066 103),Z5743,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2846,Z7018,Z2846,Z2846⟩⟩,⟨⟨Z512,Z4168,Z512,Z512⟩,⟨Z1444,(R Z5084 u20 20),Z1444,Z1444⟩,⟨Z2243,Z6158,Z2243,Z2243⟩,⟨(R u124 Z3079 124),Z7307,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,Z7532,(R u1 Z40 1)⟩,⟨(R Z748 u16 16),Z4455,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5341 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2502 49),Z6534,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z188,Z3733,Z188,Z188⟩,⟨(R Z1040 u88 88),Z4764,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1861,Z5536,Z1861,Z1861⟩,⟨(R u124 Z2659 124),Z6830,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u24 Z372 24),Z4028,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1330,(R Z4942 u20 20),Z1330,Z1330⟩,⟨Z2133,Z5962,Z2133,Z2133⟩,⟨Z2872,Z7082,Z2872,Z2872⟩⟩,⟨⟨Z547,Z4238,Z547,Z547⟩,⟨(R u29 Z1471 29),Z5120,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2272,(R (R Z6235 u16 16) u80 80),Z2272,Z2272⟩,⟨(R u124 Z3096 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨Z87,Z3503,Z7615,Z87⟩,⟨(R Z904 u20 20),Z4527,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1788 u39 39),(R Z5397 u20 20),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z6606,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3797,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1114,(R Z4795 u20 20),Z1114,Z1114⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z5597 u63 63) u127 127),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R (R Z2760 u38 38) u62 62),Z6857,(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4062,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,(R (R Z4978 u63 63) u127 127),Z1362,Z1362⟩,⟨Z2176,Z6026,Z2176,Z2176⟩,⟨(R u113 Z2934 113),Z7154,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z567,(R Z4274 u20 20),Z567,Z567⟩,⟨Z1500,(R (R Z5189 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u45 Z2302 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R Z7435 u16 16) u80 80),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,Z7749,(R u65 Z125 65)⟩,⟨(R Z957 u20 20),Z4650,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1823,Z5433,Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z6710,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z3847,Z308,Z308⟩,⟨(R Z1196 u88 88),Z4827,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z5671 u63 63) u127 127),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z6938 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z495,(R (R Z4119 u63 63) u127 127),Z495,Z495⟩,⟨Z1409,Z5015,Z1409,Z1409⟩,⟨Z2211,Z6090,Z2211,Z2211⟩,⟨(R u126 Z2990 126),(R (R Z7201 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z595,Z4325,Z595,Z595⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5246 u63 63) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2412 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3323,(R (R Z7455 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34646 ok34646)
