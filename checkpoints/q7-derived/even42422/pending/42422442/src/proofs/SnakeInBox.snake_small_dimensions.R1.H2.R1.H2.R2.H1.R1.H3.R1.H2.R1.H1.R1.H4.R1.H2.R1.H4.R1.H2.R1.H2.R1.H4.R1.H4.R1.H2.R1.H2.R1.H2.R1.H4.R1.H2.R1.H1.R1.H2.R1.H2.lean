import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s22574 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15033172035) (lf 90119) (lf 90119)) (node (lf 29140078338053) (lf 15838961772) (lf 29140078338053) (lf 29140078338053)) (lf 98531217821732469624815622) (lf 16040943791)) (node (node (lf 900803497552822404) (lf 94568200896536) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90673421184014633310388236) (lf 9445480638052814864392) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1062963875027697860) (lf 3277079)) (node (node (lf 44531361898505) (lf 7084360459103108497438) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 140751448047696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 9076798002144061472918) (lf 3318163)) (node (node (lf 118209782161559) (lf 117659958689846) (lf 118209782161559) (lf 118209782161559)) (lf 12953559221) (lf 843877) (lf 1008892084880957468))) (node (node (node (lf 1335443) (lf 7526974222785304559632) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 1044926383417786406) (lf 819750800901554310) (lf 819750800901554310)) (lf 44535120453641) (lf 16577781975)) (node (node (lf 81000834017446539126980612) (lf 105563317338136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 747674507715854348) (lf 25841409253391) (lf 25841409253391)) (lf 1071978771065159822) (lf 3457321)) (node (node (lf 7674638247921714299016) (lf 8264925065921484406828) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 65424767508531) (lf 1107982273275691056) (lf 65424767508531) (lf 65424767508531)) (lf 14564270233) (lf 3178869)) (node (node (lf 48932092846103) (lf 123159664394326) (lf 48932092846103) (lf 48932092846103)) (lf 4228309023) (lf 1990819) (lf 878297596391964716))) (node (node (node (lf 11074117765) (lf 7084360451406527102992) (lf 11074117765) (lf 11074117765)) (node (lf 3288637449) (lf 1044942876092203076) (lf 3288637449) (lf 3288637449)) (lf 128106595147913) (lf 17181802684)) (node (node (lf 7526974222789667537028) (lf 7084324429206577840156) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715618958) (lf 118758262374436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1008921229187940496) (lf 3473723)) (node (node (lf 10268876947) (lf 7084369475098456277038) (lf 10268876947) (lf 10268876947)) (lf 31339772813337) (lf 6510321741) (lf 3539327)) (node (node (lf 1269907) (lf 1071941932593037320) (lf 1269907) (lf 1269907)) (lf 11806492703664705601592) (lf 16040927463) (lf 819754092724666420))) (node (node (node (lf 11208417415) (lf 7084252369413516525592) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 1062977065811017832) (lf 11745468587) (lf 11745468587)) (lf 15772262603) (lf 3227907)) (node (node (lf 96217938927759) (lf 8264961085922410414108) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751766673) (lf 13959299128) (lf 106114751766673) (lf 106114751766673)) (lf 65426915254355) (lf 3457353)) (node (node (lf 30238650343447) (lf 100067638165556) (lf 30238650343447) (lf 30238650343447)) (lf 1548459) (lf 1843297) (lf 864774695835664408)) (node (node (lf 10551960982613777399822) (lf 10403037198) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1630403) (lf 15906726059) (lf 12885426211)))) (node (node (node (node (lf 1106053) (lf 6420151563962208682000) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 747687708499165220) (lf 99517413499013) (lf 99517413499013)) (lf 127008023060679) (lf 7986913395)) (node (node (lf 9597722763) (lf 95667712540696) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 882780298319167496) (lf 130303739125925) (lf 130303739125925)) (lf 16040730823) (lf 3391773)) (node (node (lf 44533509398537) (lf 100066161770526) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412517) (lf 9445480653445977653284) (lf 64324987412517) (lf 64324987412517)) (lf 53332287348761) (lf 3490145)) (node (node (lf 100615985488007) (lf 109964048269376) (lf 100615985488007) (lf 100615985488007)) (lf 12685058221) (lf 106994141370981130044981282) (lf 774708756708950046))) (node (node (node (lf 872488965) (lf 7526983229984559317008) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 936845489918836784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 57729796874309) (lf 17249001705)) (node (node (lf 95118293049483) (lf 117657945423896) (lf 95118293049483) (lf 95118293049483)) (node (lf 91276186993368266130636814) (lf 114358739402766) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 53331750395977) (lf 3440941)) (node (node (lf 1543675923) (lf 7084369473998944649260) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 1044943972181000248) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14564270233) (lf 3309943)) (node (node (lf 10330428896601853558792) (lf 698140414741495816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 516127) (lf 7852564549) (lf 864785690951942188))) (node (node (node (lf 13221798021) (lf 7527136352371890192400) (lf 13221798021) (lf 13221798021)) (node (lf 7046733833) (lf 1153029267149291588) (lf 7046733833) (lf 7046733833)) (lf 128107668971721) (lf 1720445433782452286)) (node (node (lf 1171471) (lf 94568469331996) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 11140530214) (lf 35737416622125) (lf 35737416622125)) (lf 1728659) (lf 3408193)) (node (node (lf 10537345173) (lf 7527136368864564609070) (lf 10537345173) (lf 10537345173)) (lf 4362543157) (lf 6510338135) (lf 878307490117713936)) (node (node (lf 10478164980977407000588) (lf 698136016963354636) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 141300197744817) (lf 16577847527) (lf 12080930868))) (node (node (node (lf 1677860873) (lf 6641539518842936737816) (lf 1677860873) (lf 1677860873)) (node (lf 15772016811) (lf 7969633025762309292040) (lf 15772016811) (lf 15772016811)) (lf 1679437) (lf 3449251)) (node (node (lf 10671480971) (lf 7896071240443822080028) (lf 10671480971) (lf 10671480971)) (node (lf 105564995960976) (lf 17180917816) (lf 105564995960976) (lf 105564995960976)) (lf 65426781003799) (lf 3211601)) (node (node (lf 47830836371475) (lf 109963242962996) (lf 47830836371475) (lf 47830836371475)) (lf 1564827) (lf 12987084341976450695256) (lf 10939990040)) (node (node (lf 999903581552459918) (lf 1044920335231418382) (lf 999903581552459918) (lf 999903581552459918)) (lf 55530505150469) (lf 59930162339885) (lf 13423108168)))) (node (node (node (node (lf 1597573) (lf 7379382255796850196496) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 891802896575283236) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15503777927) (lf 204517015322676)) (node (node (lf 24740957888523) (lf 7084369463003828371480) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739076749) (lf 78074720927756) (lf 130303739076749) (lf 130303739076749)) (lf 16040681671) (lf 3522845)) (node (node (lf 97316511015049) (lf 105563719991326) (lf 97316511015049) (lf 97316511015049)) (node (lf 93091568025198314593337364) (lf 8560081975002093977638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14564384969) (lf 3195235)) (node (node (lf 6715326495144419672198) (lf 117660629778496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1548461) (lf 1876131) (lf 878307491057238046))) (node (node (node (lf 4630618117) (lf 7527046280379342618640) (lf 4630618117) (lf 4630618117)) (node (lf 7046750245) (lf 107762541953080) (lf 7046750245) (lf 7046750245)) (lf 57729259970569) (lf 17181884648)) (node (node (lf 112709673787525) (lf 7084261378811794538524) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015240155279) (lf 9932570644) (lf 105015240155279) (lf 105015240155279)) (lf 1513254010118275088) (lf 3391797)) (node (node (lf 14161207443) (lf 7896071249239915102252) (lf 14161207443) (lf 14161207443)) (lf 855784546461073558) (lf 12765570287955020955674) (lf 3219847)) (node (node (lf 118757524684948) (lf 792718755695558664) (lf 118757524684948) (lf 118757524684948)) (lf 12819292335) (lf 15638241445) (lf 918841537910636588))) (node (node (node (lf 4764852231) (lf 112159850332176) (lf 4764852231) (lf 4764852231)) (node (lf 7046897673) (lf 972891879123910736) (lf 7046897673) (lf 7046897673)) (lf 8560262142083443769540) (lf 2105569)) (node (node (lf 25840603750411) (lf 7895990175650529263644) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737416622097) (lf 140748629475366) (lf 35737416622097) (lf 35737416622097)) (lf 14161584277) (lf 3522881)) (node (node (lf 99516339626117) (lf 109962840309806) (lf 99516339626117) (lf 99516339626117)) (lf 516157) (lf 6376054815) (lf 878287699444989976)) (node (node (lf 103914386137229) (lf 792718755963994124) (lf 103914386137229) (lf 103914386137229)) (lf 1153027620231151792) (lf 15503777959) (lf 1008906378532118582))) (node (node (node (lf 110510650499207) (lf 7895918115857467949080) (lf 110510650499207) (lf 110510650499207)) (node (lf 24741897609229) (lf 9127264264) (lf 24741897609229) (lf 24741897609229)) (lf 59928820162573) (lf 3178761)) (node (node (lf 11745222791) (lf 112160655638556) (lf 11745222791) (lf 11745222791)) (node (lf 3557187603) (lf 129755526299716) (lf 3557187603) (lf 3557187603)) (lf 103367511432038389123694614) (lf 3539287)) (node (node (lf 87421443301523) (lf 123157382692916) (lf 87421443301523) (lf 87421443301523)) (lf 855787295240175770) (lf 123710025179345) (lf 878288799225069596)) (node (node (lf 417827) (lf 11141341222) (lf 417827) (lf 417827)) (lf 13758963909) (lf 15906676941) (lf 13690830915)))) (node (node (node (node (lf 1597575) (lf 5829873768000938803216) (lf 1597575) (lf 1597575)) (node (lf 3691372583) (lf 792724804284579878) (lf 3691372583) (lf 3691372583)) (lf 44535120453701) (lf 7986667575)) (node (node (lf 42334217707533) (lf 7379562404179991855128) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 96766418878476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16040845455) (lf 3473695)) (node (node (lf 114910844559501) (lf 8265105202209998159902) (lf 114910844559501) (lf 114910844559501)) (node (lf 99517749035156) (lf 1153012772662345766) (lf 99517749035156) (lf 99517749035156)) (lf 119311441666201) (lf 3162479)) (node (node (lf 1253401) (lf 117661166649416) (lf 1253401) (lf 1253401)) (lf 4362592303) (lf 1892515) (lf 10940039198))) (node (node (node (lf 10000343173) (lf 7084333429808762830864) (lf 10000343173) (lf 10000343173)) (node (lf 3825524745) (lf 130852286480440) (lf 3825524745) (lf 3825524745)) (lf 110514274869385) (lf 17248919741)) (node (node (lf 95118293049477) (lf 8264852999531353325596) (lf 95118293049477) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 91270471270436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 15101206729) (lf 3424567)) (node (node (lf 29139004497941) (lf 112161729380396) (lf 29139004497941) (lf 29139004497941)) (lf 1107989974220062870) (lf 1728715) (lf 3408255)) (node (node (lf 237595) (lf 936833943771676680) (lf 237595) (lf 237595)) (lf 1581121) (lf 1892455) (lf 11677319203))) (node (node (node (lf 13355786375) (lf 6346382606463792283672) (lf 13355786375) (lf 13355786375)) (node (lf 3154485291) (lf 1107999867945271376) (lf 3154485291) (lf 3154485291)) (lf 8560262142083443753096) (lf 3162371)) (node (node (lf 96216999387275) (lf 98966515908636) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362477585) (lf 127555160834096) (lf 4362477585) (lf 4362477585)) (lf 14497235092) (lf 3260741)) (node (node (lf 6641530511650192507012) (lf 8265105211006091182126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 417835) (lf 15101321375) (lf 878300893584719896)) (node (node (lf 846763051944411276) (lf 936833944040112140) (lf 846763051944411276) (lf 846763051944411276)) (lf 581699) (lf 128108541542600) (lf 918839888039215168))) (node (node (node (lf 110511187435657) (lf 6715389545532692463640) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 6494001586253917896712) (lf 59926672416781) (lf 59926672416781)) (lf 130305886871749) (lf 3244301)) (node (node (lf 9346855575561) (lf 7527046288075924013086) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170899) (lf 127556637229126) (lf 12148170899) (lf 12148170899)) (lf 9076798002144061571270) (lf 3391835)) (node (node (lf 100615985504407) (lf 105565330604086) (lf 100615985504407) (lf 100615985504407)) (lf 4362575901) (lf 123709958062288) (lf 878307490923020316)) (node (node (lf 1466531) (lf 13288824902) (lf 1466531) (lf 1466531)) (lf 15369543813) (lf 1957999) (lf 14362001475))))) (node (node (node (node (node (lf 548871) (lf 15033983072) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 15973179502) (lf 55528894341157) (lf 55528894341157)) (lf 14430052551) (lf 16040911023)) (node (node (lf 900803498022609030) (lf 7084333434206809341976) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90673421238059478307651596) (lf 792708304966385672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 936861435992506508) (lf 3326231)) (node (node (lf 44533509398543) (lf 7527082316872943042590) (lf 44533509398543) (lf 44533509398543)) (node (lf 1482805) (lf 14496464984) (lf 1482805) (lf 1482805)) (lf 9076798001593970114710) (lf 3375457)) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (lf 12953559213) (lf 942181) (lf 10940022812))) (node (node (node (lf 1597587) (lf 85771570872336) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 1062940781927301158) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 48933166964745) (lf 16577781943)) (node (node (lf 86321394720907) (lf 109961363914776) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049810471) (lf 7969786150348663422988) (lf 61026049810471) (lf 61026049810471)) (lf 1071978771065127054) (lf 3195179)) (node (node (lf 936845489248256140) (lf 95669054717996) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 65424767508503) (lf 7969930285327948841008) (lf 65424767508503) (lf 65424767508503)) (lf 1777817) (lf 3277173)) (node (node (lf 48929945329673) (lf 698134917183275016) (lf 48929945329673) (lf 48929945329673)) (lf 516151) (lf 8929278100447367282850) (lf 810742501865848876))) (node (node (node (lf 13221601413) (lf 98965710602256) (lf 13221601413) (lf 13221601413)) (node (lf 7046832165) (lf 1062957274601717828) (lf 7046832165) (lf 7046832165)) (lf 128107132035269) (lf 1933500)) (node (node (lf 7527046280383705464964) (lf 7527046286976412385308) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 127554355527716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1728595) (lf 3506491)) (node (node (lf 10537312403) (lf 8264961095818015064110) (lf 10537312403) (lf 10537312403)) (lf 4362543159) (lf 6510321693) (lf 684626312694005776)) (node (node (lf 1269899) (lf 85221278908424) (lf 1269899) (lf 1269899)) (lf 11806492703664705601584) (lf 16577798375) (lf 864790095440904244))) (node (node (node (lf 13355901063) (lf 7526974227183351070744) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 1071984265065775208) (lf 11611234443) (lf 11611234443)) (lf 13758980235) (lf 3260675)) (node (node (lf 10671497359) (lf 100066027552796) (lf 10671497359) (lf 10671497359)) (node (lf 105564995961004) (lf 14496235576) (lf 105564995961004) (lf 105564995961004)) (lf 65426915254343) (lf 3391821)) (node (node (lf 47830836387863) (lf 7527136372163099492404) (lf 47830836387863) (lf 47830836387863)) (lf 1548443) (lf 70925010280529) (lf 918817891968114712)) (node (node (lf 855771350710796430) (lf 792718756098211854) (lf 855771350710796430) (lf 855771350710796430)) (lf 1663171) (lf 16040943819) (lf 12886237248)))) (node (node (node (node (lf 1138821) (lf 6641512492847125954576) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 792723704772952100) (lf 125906229502117) (lf 125906229502117)) (lf 118210990497927) (lf 7986896947)) (node (node (lf 13624254603) (lf 7084360455804573614104) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 891787497708126216) (lf 130304007577765) (lf 130304007577765)) (lf 14027382927) (lf 3440925)) (node (node (lf 10035244958226898321416) (lf 7527136360068471586846) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 31339638464533) (lf 792723698129174564) (lf 31339638464533) (lf 31339638464533)) (lf 53332287234073) (lf 3514795)) (node (node (lf 118208171532423) (lf 8265060184905422045248) (lf 118208171532423) (lf 118208171532423)) (lf 12685058205) (lf 1892581) (lf 878296495940796446))) (node (node (node (lf 4630585349) (lf 86871082516496) (lf 4630585349) (lf 4630585349)) (node (lf 3288653861) (lf 1044931880975925296) (lf 3288653861) (lf 3288653861)) (lf 44535120437257) (lf 17249001689)) (node (node (lf 112710479093899) (lf 123155503644696) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957943850287122169870) (lf 130851414065166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 44535388905489) (lf 3457325)) (node (node (lf 10134659219) (lf 7896026213243641315372) (lf 10134659219) (lf 10134659219)) (lf 93696104730989123407855654) (lf 778333) (lf 3342711)) (node (node (lf 10330573028832560988180) (lf 10402988040) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12953575607) (lf 7852564517) (lf 878307491996762156))) (node (node (node (lf 1006706695) (lf 105562780467216) (lf 1006706695) (lf 1006706695)) (node (lf 3825606665) (lf 936857584546742342) (lf 3825606665) (lf 3825606665)) (lf 119311039013001) (lf 1720439936224313406)) (node (node (lf 17043571204107) (lf 6715398554930970476572) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941189365777) (lf 114360350015526) (lf 26941189365777) (lf 26941189365777)) (lf 16309215443) (lf 3440961)) (node (node (lf 99516071190661) (lf 7896071250339426730030) (lf 99516071190661) (lf 99516071190661)) (lf 35737953542169) (lf 794719) (lf 10939924496)) (node (node (lf 10478164998020038606868) (lf 10403020812) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115624304816) (lf 16040911047) (lf 12080144436))) (node (node (node (lf 4899086345) (lf 7084261376612771282968) (lf 4899086345) (lf 4899086345)) (node (lf 1417261) (lf 90169080578056) (lf 1417261) (lf 1417261)) (lf 44535388921869) (lf 3482023)) (node (node (lf 11745222795) (lf 8265006121918684200988) (lf 11745222795) (lf 11745222795)) (node (lf 105564995944592) (lf 108864805060676) (lf 105564995944592) (lf 105564995944592)) (lf 65426780905495) (lf 3244369)) (node (node (lf 30238650327047) (lf 112162266251316) (lf 30238650327047) (lf 30238650327047)) (lf 1466539) (lf 12987084341976450695248) (lf 10201096216)) (node (node (lf 8191210140077751713934) (lf 10403086356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 97926681079912863791333380) (lf 13429720636300764741676) (lf 13422362691)))) (node (node (node (node (lf 1138823) (lf 7526956208386795044880) (lf 1138823) (lf 1138823)) (node (lf 1026919682161262724) (lf 1044925283906158628) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 127008023044231) (lf 2023543)) (node (node (lf 42333143932939) (lf 7527091320773662916632) (lf 42333143932939) (lf 42333143932939)) (node (lf 6936768500368374268044) (lf 7969633027961332547596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 13624729743) (lf 3359007)) (node (node (lf 114908697059465) (lf 109961766567966) (lf 114908697059465) (lf 114908697059465)) (node (lf 846776247694688404) (lf 936839987327336486) (lf 846776247694688404) (lf 846776247694688404)) (lf 1777879) (lf 3309923)) (node (node (lf 7895918115861830975622) (lf 123158187999296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548445) (lf 1925351) (lf 918823944785068062))) (node (node (node (lf 4630683653) (lf 94567664025616) (lf 4630683653) (lf 4630683653)) (node (lf 3825606695) (lf 108862053597240) (lf 3825606695) (lf 3825606695)) (lf 48933703852041) (lf 17181884632)) (node (node (lf 95118293082253) (lf 7379409283991684235292) (lf 95118293082253) (lf 95118293082253)) (node (lf 131404458762415) (lf 10066788374) (lf 131404458762415) (lf 131404458762415)) (lf 14027432137) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 8265006130714777223212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107989974220161190) (lf 1827027) (lf 3416479)) (node (node (lf 972861642219094152) (lf 85221278416904) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819292319) (lf 15906676933) (lf 11543085091))) (node (node (node (lf 9597689991) (lf 117657408552976) (lf 9597689991) (lf 9597689991)) (node (lf 10920724719606016802824) (lf 1044949473161969744) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 7969930299079227113608) (lf 2105537)) (node (node (lf 25840603750407) (lf 8264925057125391384604) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362477613) (lf 11811618864) (lf 4362477613) (lf 4362477613)) (lf 14564237461) (lf 3547567)) (node (node (lf 10537312389) (lf 7896125293534955274286) (lf 10537312389) (lf 10537312389)) (lf 499755) (lf 778271) (lf 711652308504789016)) (node (node (lf 86321998758028) (lf 85221546852364) (lf 86321998758028) (lf 86321998758028)) (lf 140750441922736) (lf 7047258185) (lf 12215148598))) (node (node (node (lf 110511187370119) (lf 86871619387416) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 114358336749576) (lf 59926403964965) (lf 59926403964965)) (lf 59928551661581) (lf 3211529)) (node (node (lf 11745353871) (lf 8265105201110486532124) (lf 11745353871) (lf 11745353871)) (node (lf 7717953587) (lf 140750642741316) (lf 7717953587) (lf 7717953587)) (lf 135804250415303) (lf 3211609)) (node (node (lf 100615582834835) (lf 7527136373262611120182) (lf 100615582834835) (lf 100615582834835)) (lf 1548349) (lf 141302345490649) (lf 819740898585133084)) (node (node (lf 1351843) (lf 11812429872) (lf 1351843) (lf 1351843)) (lf 112713432342661) (lf 15906676909) (lf 13691805772)))) (node (node (node (node (lf 1204363) (lf 6346382602065745772560) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 91269867438118) (lf 100617059360903) (lf 100617059360903)) (lf 57729259987013) (lf 13798700558169410289718)) (node (node (lf 24740957888517) (lf 7527136356769936703512) (lf 24740957888517) (lf 24740957888517)) (node (lf 1433647) (lf 9395699724) (lf 1433647) (lf 1433647)) (lf 1071978771065159878) (lf 3490079)) (node (node (lf 114910844559497) (lf 117658348077086) (lf 114910844559497) (lf 114910844559497)) (node (lf 846776247694688404) (lf 891809487940681776) (lf 846776247694688404) (lf 846776247694688404)) (lf 14564384921) (lf 3211631)) (node (node (lf 31337759301653) (lf 8265105227498765598796) (lf 31337759301653) (lf 31337759301653)) (lf 4362592287) (lf 1990891) (lf 10603749406))) (node (node (node (lf 11074084997) (lf 7527055287578597376016) (lf 11074084997) (lf 11074084997)) (node (lf 7046897703) (lf 891820488761327684) (lf 7046897703) (lf 7046897703)) (lf 128107132035271) (lf 2097388)) (node (node (lf 112710479093893) (lf 86871887822876) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 96768029491236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027399313) (lf 3506487)) (node (node (lf 29139004465157) (lf 117659287601196) (lf 29139004465157) (lf 29139004465157)) (lf 9076653868811560468630) (lf 1728667) (lf 3441023)) (node (node (lf 253979) (lf 972862740790706184) (lf 253979) (lf 253979)) (lf 70922862534705) (lf 7986864231) (lf 11678277678))) (node (node (node (lf 10134610055) (lf 6420169582758764707864) (lf 10134610055) (lf 10134610055)) (node (lf 3020251147) (lf 1153035864219058256) (lf 3020251147) (lf 3020251147)) (lf 1663051) (lf 3187075)) (node (node (lf 9731956875) (lf 7084369465202851627036) (lf 9731956875) (lf 9731956875)) (node (lf 106114751783085) (lf 130853695766576) (lf 106114751783085) (lf 106114751783085)) (lf 14094467220) (lf 3293509)) (node (node (lf 1237015) (lf 117659421818926) (lf 1237015) (lf 1237015)) (lf 11584834534455200006170) (lf 1827031) (lf 819744752580083736)) (node (node (lf 1302559) (lf 972862741059141644) (lf 1302559) (lf 1302559)) (lf 614467) (lf 7449976939) (lf 918839882200670272))) (node (node (node (lf 684626317392527492) (lf 7084324427007554584600) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403915789) (lf 747672308692598792) (lf 59926403915789) (lf 59926403915789)) (lf 130306155323589) (lf 3162383)) (node (node (lf 26939175854093) (lf 94568603549726) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308936883) (lf 140750776959046) (lf 16308936883) (lf 16308936883)) (lf 8191327264458147414166) (lf 3473755)) (node (node (lf 118208171548823) (lf 109963377180726) (lf 118208171548823) (lf 118208171548823)) (lf 4094074925) (lf 140752589668568) (lf 900827138327379996)) (node (node (lf 1351717) (lf 13959913552) (lf 1351717) (lf 1351717)) (lf 8412634141899923931268) (lf 7449960495) (lf 14362894422))))) (node (node (node (node (node (lf 548883) (lf 5756068777307456864272) (lf 548883) (lf 548883)) (node (lf 55528894275589) (lf 16510050422) (lf 55528894275589) (lf 55528894275589)) (lf 15503794375) (lf 131407344877742)) (node (node (lf 900803498022609028) (lf 7527055291976643887128) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90673421238057828838834188) (lf 7969786148149640167432) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1062963875027697804) (lf 3424537)) (node (node (lf 26939175837705) (lf 98966650126366) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579237) (lf 140753058660456) (lf 31339638579237) (lf 31339638579237)) (lf 1777753) (lf 3408225)) (node (node (lf 118208171532435) (lf 7527172407557188288576) (lf 118208171532435) (lf 118208171532435)) (lf 12953559197) (lf 843843) (lf 10469531676))) (node (node (node (lf 7158066364012550996100) (lf 6641539514444890226704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 96760781733915) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 57729259986953) (lf 16577650871)) (node (node (lf 95117487743115) (lf 112160387203096) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810447) (lf 91268994875406) (lf 61026049810447) (lf 61026049810447)) (lf 1071978770662473870) (lf 3375405)) (node (node (lf 936845489248256136) (lf 7084360466799689891884) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424633258007) (lf 891820483057057848) (lf 65424633258007) (lf 65424633258007)) (lf 15101272265) (lf 3252619)) (node (node (lf 48932092846101) (lf 698136016694919176) (lf 48932092846101) (lf 48932092846101)) (lf 4228243487) (lf 7047258181) (lf 864785690750451747))) (node (node (node (lf 11074183301) (lf 7084369458605781860368) (lf 11074183301) (lf 11074183301)) (node (lf 3825508361) (lf 1071964473856475204) (lf 3825508361) (lf 3825508361)) (lf 114912455598217) (lf 8658018415)) (node (node (lf 7527046286980976582794) (lf 7895981168451274506268) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 140748495257636) (lf 1450033) (lf 1450033)) (lf 1761491) (lf 3350935)) (node (node (lf 86321931657349) (lf 100067235512366) (lf 86321931657349) (lf 86321931657349)) (lf 35737953558553) (lf 6241755165) (lf 878288798419763216)) (node (node (lf 1286173) (lf 1107970729612066824) (lf 1286173) (lf 1286173)) (lf 11806492703664705568816) (lf 15638257863) (lf 918833285130903604))) (node (node (node (lf 13356032135) (lf 7895909108658213191704) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 7969624018563054534664) (lf 15772000427) (lf 15772000427)) (lf 1925323) (lf 3293443)) (node (node (lf 11745239183) (lf 7379562406379015110684) (lf 11745239183) (lf 11745239183)) (node (lf 97318457409680) (lf 15570108472) (lf 97318457409680) (lf 97318457409680)) (lf 48934106488855) (lf 3457357)) (node (node (lf 47832447000599) (lf 8265006135112823734324) (lf 47832447000599) (lf 47832447000599)) (lf 1564851) (lf 106390194929471084095537232) (lf 963877532842246168)) (node (node (lf 999886538786652302) (lf 85221681070094) (lf 999886538786652302) (lf 999886538786652302)) (lf 1728707) (lf 1071986469458493610) (lf 12885450816)))) (node (node (node (node (lf 1204357) (lf 6715299469142098378768) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 90170355810340) (lf 810742502000967812) (lf 810742502000967812)) (lf 15503909063) (lf 135256239390898)) (node (node (lf 7453250302387237781643) (lf 7527082313574408159256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 936823494652919816) (lf 130304007577741) (lf 130304007577741)) (lf 16040845521) (lf 3473693)) (node (node (lf 10035389090457605750796) (lf 7896071241543333707806) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864357) (lf 1153011673150717988) (lf 64325255864357) (lf 64325255864357)) (lf 1549287205854838808) (lf 3539297)) (node (node (lf 118209782210711) (lf 112163071557696) (lf 118209782210711) (lf 118209782210711)) (lf 1548469) (lf 1925349) (lf 810734798842003486))) (node (node (node (lf 1409392645) (lf 6420241635954756255760) (lf 1409392645) (lf 1409392645)) (node (lf 3825524773) (lf 1062946279485440048) (lf 3825524773) (lf 3825524773)) (lf 57730333745221) (lf 16577798361)) (node (node (lf 86321394720901) (lf 6346391615862070296604) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318524477583) (lf 7674593210272011567118) (lf 97318524477583) (lf 97318524477583)) (lf 53331750395921) (lf 3457327)) (node (node (lf 12013707411) (lf 100067101294636) (lf 12013707411) (lf 12013707411)) (lf 93696104730989123407855638) (lf 761939) (lf 3449251)) (node (node (lf 84122774184073) (lf 738675560167014408) (lf 84122774184073) (lf 84122774184073)) (lf 12953575599) (lf 15906709733) (lf 918828887084204067))) (node (node (node (lf 4764803079) (lf 7896107262643771342864) (lf 4764803079) (lf 4764803079)) (node (lf 7046897713) (lf 972886381565771846) (lf 7046897713) (lf 7046897713)) (lf 128107132035209) (lf 2105473)) (node (node (lf 17043571204103) (lf 7084333436405832597532) (lf 17043571204103) (lf 17043571204103)) (node (lf 4362477615) (lf 127554489745446) (lf 4362477615) (lf 4362477615)) (lf 14430134419) (lf 3473729)) (node (node (lf 10268876933) (lf 8265006131814288850990) (lf 10268876933) (lf 10268876933)) (lf 3825639449) (lf 6510338079) (lf 9664225296)) (node (node (lf 10478164998020038606860) (lf 738675560435449868) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1153027620231151792) (lf 16040911015) (lf 864791194952532022))) (node (node (node (lf 79791760533807327459983364) (lf 7379409281792660979736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 91268592222216) (lf 26941055131685) (lf 26941055131685)) (lf 59928820162629) (lf 3514795)) (node (node (lf 96217938911367) (lf 105563585773596) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 114362363281476) (lf 1466419) (lf 1466419)) (lf 103366625961301253300994070) (lf 3424599)) (node (node (lf 47832447049751) (lf 8265105214304626065460) (lf 47832447049751) (lf 47832447049751)) (lf 1466523) (lf 12987084341976450662480) (lf 13087473688)) (node (node (lf 303139) (lf 85222083723284) (lf 303139) (lf 303139)) (lf 11953940559313576148996) (lf 15906726093) (lf 13423370312)))) (node (node (node (node (lf 1204359) (lf 7895891089861657165840) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1062939682415673380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8486466154191170060422) (lf 7986896983)) (node (node (lf 24740957921293) (lf 7896026202248525037592) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 90169349013516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14966907023) (lf 3408159)) (node (node (lf 114910844559503) (lf 8265060166213724373022) (lf 114910844559503) (lf 114910844559503)) (node (lf 103366241173668) (lf 1044926379994841126) (lf 103366241173668) (lf 103366241173668)) (lf 14564384921) (lf 3178861)) (node (node (lf 7896026202252887867526) (lf 112163608428616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1564735) (lf 1990887) (lf 918841536971112478))) (node (node (node (lf 78582687194285503361908741) (lf 6641611572038928285712) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 3288653833) (lf 118757658394680) (lf 3288653833) (lf 3288653833)) (lf 57730333745161) (lf 16510681304)) (node (node (lf 112710479126669) (lf 7526983236581629083676) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403519221903) (lf 792716001547780118) (lf 131403519221903) (lf 131403519221903)) (lf 15101206733) (lf 3359031)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (lf 1107989974220161174) (lf 1827019) (lf 3359103)) (node (node (lf 118757524684936) (lf 882790748243132424) (lf 118757524684936) (lf 118757524684936)) (lf 12819226783) (lf 15906676901) (lf 11544059948))) (node (node (node (lf 10134560903) (lf 123154966773776) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786848202788) (lf 1062963871671484496) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 8560226109437932765320) (lf 17248821441)) (node (node (lf 9961448974183116652550) (lf 95667980976156) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3288702993) (lf 114361021104176) (lf 3288702993) (lf 3288702993)) (lf 14497235140) (lf 3195205)) (node (node (lf 12147990677) (lf 8265060175009817395246) (lf 12147990677) (lf 12147990677)) (lf 499739) (lf 15101321431) (lf 783709901133471768)) (node (node (lf 103364630364308) (lf 882790748511567884) (lf 103364630364308) (lf 103364630364308)) (lf 140750441906352) (lf 15638257865) (lf 900825483422752832))) (node (node (node (lf 84122371432581) (lf 6420241640352802766872) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 140746616209416) (lf 26941055082509) (lf 26941055082509)) (lf 100344827939109294114947140) (lf 3178765)) (node (node (lf 6420178585566483398790) (lf 117658213859356) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 92487031301390908245950482) (lf 114362497499206) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 118211661586583) (lf 3293529)) (node (node (lf 118207768879251) (lf 7896071254737473241142) (lf 118207768879251) (lf 118207768879251)) (lf 4362575925) (lf 141302345441489) (lf 878301993364799516)) (node (node (lf 1368227) (lf 1269816) (lf 1368227) (lf 1368227)) (lf 13490495621) (lf 15906480301) (lf 14362001443)))) (node (node (node (node (lf 1335435) (lf 6715317483540607893520) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 882796796832153638) (lf 127005875364007) (lf 127005875364007)) (lf 40136939708425) (lf 16577880279)) (node (node (lf 42333143932933) (lf 7896071238244798824472) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026184060967) (lf 114358605185036) (lf 61026184060967) (lf 61026184060967)) (lf 999913480043151502) (lf 3522847)) (node (node (lf 792713258540826760) (lf 123155906297886) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103366241058964) (lf 1044931877552980016) (lf 103366241058964) (lf 103366241058964)) (lf 1843417) (lf 3285391)) (node (node (lf 48929945346069) (lf 117661435084876) (lf 48929945346069) (lf 48929945346069)) (lf 532543) (lf 1925315) (lf 13087522846))) (node (node (node (lf 13221568645) (lf 95667175669776) (lf 13221568645) (lf 13221568645)) (node (lf 7046750217) (lf 936856485035114564) (lf 7046750217) (lf 7046750217)) (lf 128107668906183) (lf 17181802684)) (node (node (lf 112711552966797) (lf 6420241642551826022428) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 11006312484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 15101206673) (lf 3359035)) (node (node (lf 86321931657363) (lf 123156845821996) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558581) (lf 1663131) (lf 3473791)) (node (node (lf 1286299) (lf 1044920334828765192) (lf 1286299) (lf 1286299)) (lf 11806208975238779568176) (lf 7449927751) (lf 13087653934))) (node (node (node (lf 11208351879) (lf 6641530511643681980440) (lf 11208351879) (lf 11208351879)) (node (lf 7181017131) (lf 1044953871208480856) (lf 7181017131) (lf 7181017131)) (lf 7181279307) (lf 3195139)) (node (node (lf 87420906365063) (lf 7527091322972686172188) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524526737) (lf 135251742343216) (lf 97318524526737) (lf 97318524526737)) (lf 14497120404) (lf 3162439)) (node (node (lf 17044108140563) (lf 123156980039726) (lf 17044108140563) (lf 17044108140563)) (lf 1564861) (lf 14967038111) (lf 878301993096364056)) (node (node (lf 10551816850382935736334) (lf 1044920335097200652) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 680003) (lf 16040960235) (lf 963875879145463872))) (node (node (node (lf 7379382255801213173892) (lf 7379472332187444281368) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90671650296583557193433100) (lf 7674593206973476683784) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 130306155323533) (lf 3244303)) (node (node (lf 44531361898509) (lf 95668115193886) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388627) (lf 127557308317776) (lf 12282388627) (lf 12282388627)) (lf 9076798002144061571222) (lf 3490139)) (node (node (lf 100615582834823) (lf 8265060179407863906358) (lf 100615582834823) (lf 100615582834823)) (lf 4094074909) (lf 140752589668560) (lf 918841536836894748)) (node (node (lf 3557138469) (lf 14496784472) (lf 3557138469) (lf 3557138469)) (lf 1630279) (lf 7449927727) (lf 15033172003))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6346364587667236257808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 17181139072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13490512007) (lf 1990771)) (node (node (lf 1006739467) (lf 7895990173451506008088) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 8560081958509419560968) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1062962225558880396) (lf 3375389)) (node (node (lf 44533509398541) (lf 7084369466302363254814) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638579221) (lf 747687701855387684) (lf 31339638579221) (lf 31339638579221)) (lf 53332287348809) (lf 3473761)) (node (node (lf 118209782145171) (lf 7896107289032050409536) (lf 118209782145171) (lf 118209782145171)) (lf 1581245) (lf 942147) (lf 13087506460))) (node (node (node (lf 1089541) (lf 7084261372214724771856) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 882802294390292528) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 48933703852101) (lf 1112522164304265398)) (node (node (lf 112709673787531) (lf 8265105198911463276568) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049777679) (lf 96766553096206) (lf 61026049777679) (lf 61026049777679)) (lf 1712209) (lf 3391789)) (node (node (lf 936845489248239752) (lf 98967589650476) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 65424633159703) (lf 1044942872669356088) (lf 65424633159703) (lf 65424633159703)) (lf 15101272217) (lf 3277175)) (node (node (lf 48932092846089) (lf 698139315229851656) (lf 48932092846089) (lf 48932092846089)) (lf 516143) (lf 7315693637) (lf 864785697394393132))) (node (node (node (lf 13221666949) (lf 100065222246416) (lf 13221666949) (lf 13221666949)) (node (lf 7046897701) (lf 1107993270875504708) (lf 7046897701) (lf 7046897701)) (lf 128106595131529) (lf 1720445434319323198)) (node (node (lf 7527046286980976582788) (lf 8264916049926136627228) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288719405) (lf 96768163708966) (lf 3288719405) (lf 3288719405)) (lf 1990867) (lf 3375425)) (node (node (lf 99516339658901) (lf 7379562416274619760686) (lf 99516339658901) (lf 99516339658901)) (lf 3825655833) (lf 1826911) (lf 864770297789153296)) (node (node (lf 10478020865789331144716) (lf 1153006725885853704) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 11806492703664571351088) (lf 15638257831) (lf 1008905279020490804))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 78074452492296) (lf 11745452171) (lf 11745452171)) (lf 1663115) (lf 3391749)) (node (node (lf 96217938911371) (lf 7527136358968959959068) (lf 96217938911371) (lf 96217938911371)) (node (lf 864788446912544912) (lf 950328) (lf 864788446912544912) (lf 864788446912544912)) (lf 65426915254295) (lf 3178833)) (node (node (lf 30238650327059) (lf 105565196386356) (lf 30238650327059) (lf 30238650327059)) (lf 1564843) (lf 12986944728738600517712) (lf 10200834072)) (node (node (lf 999903581552459926) (lf 972862741193359374) (lf 999903581552459926) (lf 999903581552459926)) (lf 1613893) (lf 1941613) (lf 13087801408)))) (node (node (node (node (lf 1335429) (lf 7084234350616960499728) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049378) (lf 882795697320525860) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 14430036103) (lf 204517015437364)) (node (node (lf 1155085) (lf 98966247473176) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 1044909887320424456) (lf 130304812884133) (lf 130304812884133)) (lf 16040730767) (lf 3490077)) (node (node (lf 10035389090457605734408) (lf 8265006123018195828766) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93089501971846011145191444) (lf 792724797640802342) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15101272279) (lf 3162467)) (node (node (lf 118209782145159) (lf 8265105220901695832128) (lf 118209782145159) (lf 118209782145159)) (lf 12684992669) (lf 1876163) (lf 864777994370547742))) (node (node (node (lf 2483134469) (lf 7084324422609508073488) (lf 2483134469) (lf 2483134469)) (node (lf 2617548809) (lf 1071953478740197424) (lf 2617548809) (lf 2617548809)) (lf 48933166948361) (lf 17248887001)) (node (node (lf 95117487743109) (lf 6715326497336932417564) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403519221927) (lf 7969786151448175050766) (lf 131403519221927) (lf 131403519221927)) (lf 53331750363153) (lf 3277107)) (node (node (lf 12013723795) (lf 7527136367765052981292) (lf 12013723795) (lf 12013723795)) (lf 135801968320663) (lf 761883) (lf 3187075)) (node (node (lf 972861642219094152) (lf 747682759421771784) (lf 972861642219094152) (lf 972861642219094152)) (lf 12953575583) (lf 15638241477) (lf 918828892922937388))) (node (node (node (lf 1543626759) (lf 109960827043856) (lf 1543626759) (lf 1543626759)) (node (lf 7046832137) (lf 1044943975603830854) (lf 7046832137) (lf 7046832137)) (lf 128107668906121) (lf 8657838145)) (node (node (lf 25840603766799) (lf 7527055294175667142684) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 129753513033766) (lf 3288719377) (lf 3288719377)) (lf 14564352149) (lf 3506497)) (node (node (lf 12147957909) (lf 105564793733166) (lf 12147957909) (lf 12147957909)) (lf 4362543129) (lf 778327) (lf 13087408144)) (node (node (lf 85837127663780156267462668) (lf 747682759690207244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 140750441922748) (lf 16577781927) (lf 864791188510081078))) (node (node (node (lf 84122371432583) (lf 7526983234382605828120) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131661) (lf 96766150443016) (lf 26941055131661) (lf 26941055131661)) (lf 44535388872717) (lf 3547567)) (node (node (lf 10671480967) (lf 109961632350236) (lf 10671480967) (lf 10671480967)) (node (lf 3691421747) (lf 127556503011396) (lf 3691421747) (lf 3691421747)) (lf 103367511432038939215151126) (lf 3490135)) (node (node (lf 84023517546404981246148614) (lf 117659824472116) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1400987) (lf 12987084341976316444752) (lf 711654507528044572)) (node (node (lf 352291) (lf 11007123492) (lf 352291) (lf 352291)) (lf 11953940561512599404548) (lf 15906726061) (lf 13691543628)))) (node (node (node (node (lf 1335431) (lf 83572547584016) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1071946881670430756) (lf 1368103) (lf 1368103)) (lf 1646665) (lf 7986896951)) (node (node (lf 42333143965709) (lf 100065759117336) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 91268860657676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16040648847) (lf 3440927)) (node (node (lf 97316510998665) (lf 112160789856286) (lf 97316510998665) (lf 97316510998665)) (node (lf 103366241173652) (lf 91267250192422) (lf 103366241173652) (lf 103366241173652)) (lf 14564384969) (lf 3309933)) (node (node (lf 7896026205551422750854) (lf 8265105225299742343240) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362592311) (lf 1892547) (lf 1008893184392585246))) (node (node (node (lf 9463472261) (lf 6715398548333900709904) (lf 9463472261) (lf 9463472261)) (node (lf 7046832167) (lf 127553751547960) (lf 7046832167) (lf 7046832167)) (lf 99135754527527676485877768) (lf 17181769944)) (node (node (lf 112711552868493) (lf 7895918118056491204636) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384938639) (lf 1107967979624529942) (lf 131403384938639) (lf 131403384938639)) (lf 14027432081) (lf 3408183)) (node (node (lf 29139004465171) (lf 109962706092076) (lf 29139004465171) (lf 29139004465171)) (lf 1107986125593821334) (lf 1826971) (lf 3383707)) (node (node (lf 118757524668552) (lf 891797947497889800) (lf 118757524668552) (lf 118757524668552)) (lf 864796144030826654) (lf 15369543845) (lf 13087637548))) (node (node (node (lf 11208302727) (lf 5829873772398985314328) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 1071971070926241872) (lf 1400875) (lf 1400875)) (lf 8560262142083443769480) (lf 17248821441)) (node (node (lf 87420906365067) (lf 8264952078723155656732) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416605713) (lf 118759067680816) (lf 35737416605713) (lf 35737416605713)) (lf 118761350267028) (lf 3227973)) (node (node (lf 12147925125) (lf 112161863598126) (lf 12147925125) (lf 12147925125)) (lf 516123) (lf 1843423) (lf 810737553325326360)) (node (node (lf 103364630364300) (lf 891797947766325260) (lf 103364630364300) (lf 103364630364300)) (lf 565315) (lf 15638241481) (lf 900827140743299136))) (node (node (node (lf 110510650499205) (lf 6641602569237720039448) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416805) (lf 9445471630853560107016) (lf 59926672416805) (lf 59926672416805)) (lf 100344237589254090412032012) (lf 3195149)) (node (node (lf 1187857) (lf 123155772080156) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 118760544075846) (lf 12282405043) (lf 12282405043)) (lf 135804116164759) (lf 3359067)) (node (node (lf 87421443301511) (lf 8265006136212335362102) (lf 87421443301511) (lf 87421443301511)) (lf 4362575917) (lf 1153045214564909264) (lf 864780749122306076)) (node (node (lf 1400995) (lf 13154607172) (lf 1400995) (lf 1400995)) (lf 13758931077) (lf 1067481769849749676) (lf 14362632278)))) (node (node (node (node (lf 1597579) (lf 7084252365015470014480) (lf 1597579) (lf 1597579)) (node (lf 127005338427527) (lf 936839992360697894) (lf 127005338427527) (lf 127005338427527)) (lf 57729796874311) (lf 16577880247)) (node (node (lf 42334217805837) (lf 8265006119719660945432) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060943) (lf 129751768203276) (lf 61026184060943) (lf 61026184060943)) (lf 1071971074081079438) (lf 3260709)) (node (node (lf 936828446616682632) (lf 7084333445201925619756) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1499191) (lf 96764808331312) (lf 1499191) (lf 1499191)) (lf 1777865) (lf 3482023)) (node (node (lf 31337759301641) (lf 123158993305676) (lf 31337759301641) (lf 31337759301641)) (lf 4228309039) (lf 1925283) (lf 783720904101576748))) (node (node (node (lf 10000375941) (lf 6715425569931664982032) (lf 10000375941) (lf 10000375941)) (node (lf 3825606693) (lf 972885282054144068) (lf 3825606693) (lf 3825606693)) (lf 119310502125705) (lf 2097340)) (node (node (lf 6346382602072256233604) (lf 6641602571436743295004) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651726) (lf 114360215797796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 114912724066449) (lf 3391803)) (node (node (lf 99516071190675) (lf 98967723868206) (lf 99516071190675) (lf 99516071190675)) (lf 3825655861) (lf 122059885199514) (lf 3506559)) (node (node (lf 1302683) (lf 1062934733338279944) (lf 1302683) (lf 1302683)) (lf 96718788228421268288241712) (lf 7986798663) (lf 819754099167117364))) (node (node (node (lf 13355835527) (lf 6715317487938654404632) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 1108004265991782488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1679563) (lf 3219847)) (node (node (lf 9731956871) (lf 7896026204447548293148) (lf 9731956871) (lf 9731956871)) (node (lf 106114751783057) (lf 140749300564016) (lf 106114751783057) (lf 106114751783057)) (lf 1761367) (lf 3227975)) (node (node (lf 17044108140551) (lf 8264961099116549947444) (lf 17044108140551) (lf 17044108140551)) (lf 1548467) (lf 1826975) (lf 864780748853870616)) (node (node (lf 10551960982613777399830) (lf 1062934733606715404) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1614019) (lf 15906726091) (lf 1008911876090257472))) (node (node (node (lf 900799099506311300) (lf 7895981166252251250712) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651620) (lf 8560036922513145774088) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 130305886822541) (lf 3457297)) (node (node (lf 26939175854089) (lf 6715425577628246376478) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308953267) (lf 129756331606096) (lf 16308953267) (lf 16308953267)) (lf 9076770979996205891734) (lf 3539291)) (node (node (lf 118207768879239) (lf 112162400469046) (lf 118207768879239) (lf 118207768879239)) (lf 4094009373) (lf 140752589619408) (lf 963877533110681628)) (node (node (lf 6778429477) (lf 15570526312) (lf 6778429477) (lf 6778429477)) (lf 12027736542807803314182) (lf 1648378493627318318) (lf 15033720928))))))
set_option maxRecDepth 524288 in
private def p22574 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1052369c5c5082910b61ef8b64840f17042ec41cb8372072a0eec1bb03b907860dd81e083db07b410341cd837207320e7c1b9039d071e0dc81c6839306e40e443ef87ae0fba0efc1bb03bd10061ec8400806710b4019469d8da61a72348c6d30d211abe38586ae8def1c2c38446658e021992372c71f0dc91b8638f86e08d431c7c350467f8e3e19fa359c72d0d651a8e39986a28cc71ccc33140358e6600d2371c7330dc51afe39b86be8d6b1cdc35a42f58e3a0bd2375c71d0e4d1b0e39286ea84bf1cc412f46778e6219da32cc72f0cb1162638985888a631bfc29846c18df614c235fc6f70a611abe37e85308d471be4298435b8d860d6a333c6c106b5198e35f835a85eb1abc17a425f8d46097a01ac6670069001e33180068cc3198400346598cb2001a332c665000d1cae028872a978f07cc5e34b5d875a2d725c4c5c7171104ce0e08132844b07d4112422383ea088a0e9c1bd03a507660de81d8842b07cc10a421383e6084a107c1f3041d08460f98210844307d4110441587c21052180c1f9060108360f9820c83cb06fc0f241eb837e07aa0f1c1bf03c50fee1ef83fa865f01841974be580ba2f925b5c06516d52dfe1ef8b7e98030dac1b3833287db05c4012403380660fb25ffc0e50245010e2d9804296930ec45a44b79825e0652362c45f09091a0e3628682865f07d41978b7897fb14e42814bfb8ab613f25fcc29b01a916962af845f09350fb61eb85a507d92fde5a783bc97eb0a34175422980c207d4197822897e703ac0124be7811614fa5c7c129033a05ba267c4cf0a7d125624a853e96cb011c25183fa8e53152c5c744a388be14fa24fc49f0a6a128a33dc72f0cf51bd613c85a708e62f9a041c0e501051af639b86bd06b516062d68bde87ff16041ff450d87ae1432379c1f516c91b5631283368a1b00cc28686f30dea1cc438086d50e520fb42c1861a97e3189427f4bef87fe2fb606a867d0dbd2fae29c853509f1170e191861a80870f7c02185c297d3117c2504be78bb617aa5f2c2ad170d2f8e2cb85990049170e23f83fa89e70f842e1843d09e52f862de85fe8e5716f41ff46c58d8a1caa388c7310e221622113c1f5044d19ce339806c97bf17742fb4bdd8d121a52339c6730da916a61578b868b37166c302450187ae16a41f644ff89fe14cc2804bdb8a2a0ce626284fc866f0cdc1b283388cfb1c9433e4bd9801a00240c846818e3a1a0218ec4bd0af10c6618e835f06312f5e0dd854b0752191c59b81de97ab156c20184f896cb01945b24bd382f6157427e4bd1829213625e7c5570af92f360f9804104192f2e1cd854d17252f2622f849c825704ac0ac46ab8e3e1aaa5e3c5b704291346268853e978b17743024bc3811202fa5e0c0e900492efe1d88330977b04ac0c9458d8b1616343024bbb82aa0c5a5dcc08901e92ede2ad853e976b02240614b4d837e2d3429f4bb382860f1a5d8c1f50453173c114465f875a197a39dc32d0e761ae639686b883d30ed40f441d7837a075a5d7c1c3037a03025d6c4c70c192eae0fb826300490f2e1d683ca87ff0f641ff42b385661812391c71d0e452ea617b8370974f07d42e685a28ce71cc433946dd8dba1cbc3384ba586b61b1c39b86bc97470e641df4ba186f20f021f5c3d707d52b3639786dc95872e845d18acd04562b0a5d1c243046e2ae25d0cabb15b208c45634b9f8a7a120a5cec3d70b4a10a41f54b9b88be120a2bcc5570af1031e063810701f62aa2063ca9102062a72062c0c50016031a5a1c3b316852e4e5c9856897330fc42414b9783760e840b081de972b15ac5c9c3c317231c2438586ce83cf06fc0f3465f84c20b6c15f43d589de0f4e3348696810b0f541ae83d28107021400480828cbb001c32f865c971f15ac5c6c64917171cd43814b5d85b62d72342c72d0d092e262d885d889e713cc20a4b8783ea171c1124b8585fe0dc25c1c3e10876171420a4b8187be07cc02480248e331cbc38c4b7f8b6e01241fd46db8e021b6a046c1c301192dc62458489057d19be34e856b0cde1c32349cb710d252df62fc82be96f716d42fb4b798b9e089a5bbc1f504512dd6097819096e704ac0c84b718e6e1c0a5b7c153028600925b6c141029a00920f4c55f037e03cc0f44b6b83ea17441144b69870a0f4233cc6d70e4a19e25b1c1bd16c52d9e39886d496cb174411346ef8d121c12353c7330d4d1bb638586ee8cd319a437646bb8dde1c2c35d4b61837a2d825b1c38503ad2d861c981d696bf098415d415782ae0fdc26e4b5d87060f2a5adc33b16b30dac1614b578176075a5aac1f703f20dc25a9c261052d2d461c885f50c8519ae335867f02192d3e36486898e661a225a6c13103cd1ac639986b096970f8c1f2853e96930bdc130838906e12d1e1c58147078d2d160a781b6968706fc0bc81e68e1f1d041df86d18cde1b4232dc65b0e1e162239ec73d0d5b1c7c3564b418256009259fc1bf03d12cf626284d896771b1c59cc7370d252cde39f869b8e161a6a39ac7370e692cd61c083ca96671cd439b86c6966306f405e838f03ad1a3e1cc837903720b241e180950d9e0734336c66d0d1d07560de814903a90f1e0de81d4878b0f1c1a883c48adf06e42a18379039515b60dd854d0736077a295c56f0a5615b2597c345072e0f12596c5e506de14fa595c4650935) (ReplayFast.packedGroup 6 0xda422282770076110c29e803d090e176c14d802706c60a5c29b853b07de273437a84730e2a20c438c81070bfe2afc2de8b710e490fbe11f83ef08e6274a1f7c5a70bb617ac38b86db07dd273e1b78369134626dc0838b71137126fe4df8049007a26b24dfc9b50076283a3d0ca3b0916288a222c4450f4227ba3d7c54d19151e863d08445137e090412182250b8e26f23d0c7a11395044e0e181bf02251e8629e8277007a121c1b1836f052e1114221803d0f421e7c50747a1807a090c115893908e629045c38a1c888b14f40e181c11702121c13b803b06c60dbc14b8445134608d44e782250b8e093c4ee444584f211143cfc473127111164da8235143a08942e3824f148109de1b1836f052e290c1b1836f052e09dc22181c1038632fa221c443197a277a221c27504f2285213bc27706c60dbc14b853d03820da40e181bf145a27445178a0b088a09ec242848707be00940fa82bb14321e7c15389e3096e03d213bc36306de0a5c29e81c1038609dc51689d10f42282c2228485090e0f7c01281f5143216642c88231088628aa222ca0b04f607040e187af08e211cc5148a2707be00940fa859114320fec222822f13611e861b1836f052e290a13bc36306de0a5c3d082770382070c5308279197f1edc52a4a438382070c5214a61939e08ac11b89cd0df6277252ac7b50049290e10881f30b1e00923d8c39b07811ebe0e081c30f5e1ec40124a23944611c423689d4944727642398a3c937f26fc1158241135d26fe504823513591e861b1836f052e09dc0e081c314461e8401281f3137d1e861b1836f052e09dc51187a1137f08ac50a47a18b1e0842089c11301e909de29e81c1038607d401283df0b1e121c13b89df0f42084450a47a187be290c2c785cd04ea1ec42378a550486298412085d9089a26fa13bc7a104ee1eda3d0c58f0f4209e43db47a1842227323cfc1c103861e843cf8024997b09dc4e64cbb871a18fa65cc09f039932de2d984d4996b1574312818d09f932ce0fb81f5057132c62a18c1a995f2d8401f8c74995b06140c580249957152c0dc85430d4532a613382be994f0f7c1f18480994b0b54034810e99470ecc2ae818d03cd32861d9817903c5327e2ae817b03c932762ae817b03cd326e1d9818903c532662a18c84992f150c64286ef0ad132562a18c850dde15aa649c6930a55324616a806b80d6043a647c0bb03b1323629c853509f9322e0f082878d2615a2140c28706a60a02644c73516720ea463281e10bf203242524bfd8ab62ff42524c87898a156c201851117aa13ec5ebc61302b62f5a642c37f012a0732641c65119030e4c31f4c7f8bce315263ec14706310b061bb82c918f90af61608367057931f612c828298f7052426b4c7998020aea63bc0b516c131d61c983c698e7173c1114c718bce31a2099c4cd026531be04282e5875a0b92636c653079d31ae2078bc898d30e1c3204c678de6127a632c3a90aa61922631c467011931862da82108b3716542cd4b7d81922df262fc6bd0d4a09fa354c37b05de0cfc0fe830f0d520a1a62ec5b5041d316e1c28bbc96c702d45b14c59870e315e3298c1298ab0e4c3204c5388be1202354c6b30d5131461c981d4989f023c5b04c4d8822127a625c5e70c8531162338c44977f086c5df4c49873a191a376c2e1186913be37684ee8707194c1c18c370109311e05780a50049311606d808c88b7116c35f4c4385ee0c5a620c61302b60cda35dc6bb065930fe1c88c3d8ca218fa61dc5271857194461546b98d721a5a61cc4c90265084e2da8212986f2d841468640986b194c04243d187060b6c1e84c33898a13ea618c0b316c10cae10c832a985f053c18b4c2d80ba009232bc6570a4e30ae2ab857a9853155c25e857c984f02dc14b4c258756308e1c383ce98430e1c6094c1f8752191c60ecb3703c1306e09c81ca983305541e346af8d5e1cfa609c2df07a30eb41e845558c32191a287c5550a1d11de6098476982f14742bd450f8a1e15ea60ac0e1057d304e372868c8ddb1bb439f4c1189b2303e26a80470e112cd61d58b34841b01141064c0d82b6184c19a4c0b8b62083a5dec3ab079d2d060d68bbc8da71104369472b80b62d0215bc05d056d1796156872a892b124c24a444388861762230c4610bc92fee17b83348e570454172411982320baa2e8c5d104491b76025872b0dba01b233ac67501412fbe17b83b106692ede0a78b3c8df716c410846eb898a2eda36cc4c517f516de2db82108c37156c5f446098abe079a03fc03d088e01fa15bc2b70df5140630485010c361bac36c45bf810e16fc5f74c09806211bc3734c078d56199a5f6c5690d461c12373c4b10dd21b9c5b38acd07fd0146028872b053e2fb2602c2f70625300e17f8bac973b09a42d14b658a6614e42504b5b8a6e14f424e4a11853e17fa39bc653109519e62d38087006209e4050867907d51b0e3618b9c8e671a242b746d786c2075a361c6d70cc31b0c258412d825a0cea2f1c53f0bc6181206ac66101a916be01e85af07f51cc61d781e28cfb0ecc0f146618cfa1982397c0570df91cb62d986c48da70164369472788c60232392ca110a7d1c7e1d88b5a8e3b157c0f243ff87fe0faa389c5ad0bb11c2e2e584148e1316cc1fd47018a6614e424e46ff8146009237ec2af0df7173411246f98ba2)) (q (ReplayFast.packedGroup 6 0x1742041c6c90779019e35586cc806317741b4836d0b5a2e9c30f8334800316c40004029884627da000c9ff00520004033853d06de14dc1b485ad089a17642e085c70b8a0aec08984a4805300c400081f500520adc0e081c316b60f841f580248053020c000803103ea27cc0e081c30052294c2ff83e1004a00ec1218abe8053000401881f50a7a070429b81c3005200ec13c402993e600040188083005214f40fa805109060dbc1b18369052617fc2e882bf08420ffc072827687ff29041218a0e84f3009413ac3e1093500a6135804d00520ffa026c03b148500a60fa8051009a00a421489dd04ea284a014c1f500a201340e081c3005209e41f08025004e1084083827508de1b0c5094421939a090c4ee40838a7a0004018836f0a6e0da42e38225044e0afc041849a87ff276413a8abe809b01344ea408386d20db436984410106060427243bb93de08fc4fa42798a7a14dc29d89d704ea1c92120c5dd0143170430240518382070c1ef803d0049013613a8a0e806327cc4f8823313e900ae1b78369038606fc07a8497057500a61fe85fe8003014400089b9077627cc29e85370936127411a82b7143d000603389f30db601441dd84270a7a0dbc0e083630a6e070c00084690052126c24e858105262e0415b85bf08de08d450e4029800211a44f986db00a20eec21380670a7a0dbc0e083630a6e070c4d1846f136a2e0414984328003019c4f986db00a20eec213853d0382070c01489a3136e041c01589ad1702120c4da85ff0b0209ac20c80310962302437480010cee0282015c0290776014429e853709360d8c1b781fb0526268c4f9827500ce1b6c02884270b5a07040e185c10b022e7c1ef85d907e62952014c9f30db601441dd8427005209e4210402993e6014432d83bb0382070c01489d7009a09044e68b8100561b9c4ea402993e6181c4f983bb085601444f9865b0052198436f402980a227cc32d824b009a070c0e08b81005228c41ff86e909610ffe5b383fe8867160424d442b849628ca213c20713790eee36d89ff0886019c1dd85ad07c217745d3836d0a761bcc30f860c8777111402885bd077618bc21989bb1372109c4da43bb888a16f402883bb137227044da89c7084e26ec279848e87770eec21984f30bd610ac52d864514b117ae5248645148d10ce2198a3f08562942219c42f086628f22dfc24b13a516f62de843d088a14ec26a45bd8a7a014422284830f3e268c4dc86791369140630389f289cb189419a44458386070422189f306de0d8c5c082930c0e070c0e083e103ea00940238b8107ce268c4df82750889123e32289c4888b269c1b1836d13660c4c185892688870f344d789f3046626ca1e6c44513e50eee52b842b1489081e1258a3680a31b6c4ff820713e6019c1b783630b5a16fc149879f1346110c3d089b7138216f40e181c1170226d4018836f06c60da42ec8417089201444dd89a50bd60aec113831f091e271419786290c4a26a44e383cd136613941dd8990891f176420b84e30a02270a221c9c1038607045c0836f06d2171c22189af0576011414e87ad0c5e123a3d6c53b09ad1e8621d85d8805700a401589d48f3f27cc12589f48e3327dc20e89f88e2f20f44258715859220ca2dfc5bf13e61224303c241049628322f5c1c3037e12ec07a45bf93e612241f7448f93660d8c1b489c7079a0eec4a7448986c60db46058a43008a0c5a1f7c5eb1359081e0338207091216b45ef85c107dd122636d89fe840f1b6c4ff89ab0db6019c1b1836f052616d410387190e2a122403385dd13e617043028717091e0a6c5c486070892276c5268a5f13ce01342df47198a7614140e181c106c60dbc1498b8109a91c5e1b783690c0a123c15c471586c61bd6314863e840f070c0e08b81082e122437a820713791bd620b86f5083a081c52746f5882e081c52046db93e6093c4d5467988de265232dc109020a2762303c0ff020a27222ffc53d0a6e126a028c08701f601422edc24f13e504ae023812a8b6316c44f94401809a10022d8c24d13e9169e2ee8ba6824f12ec093448784120a4a221c1c103862f8a1f7c4b30bb109e61b1862f0c7d019e03389f284ef041c237883080cf28041b1836f052e09dc03389ab07de00f44fb853d007a121c13c879e884727e420d89fe87df268c1f5c03d007214ec26d406793960fac13b842300ce110c1f7824f091e27a21f7c24f07de2904024824114250fbe082841d07dd110e244824f149d019e29e84850846041413c806706c60dbc14b8443024e20c2221c471049e294a211c241088510862108a4b08662932210c42108462942221c443088b092c11a8a1a8887092c1f581050382070c15b8a0d17022e2420b89e514620fbe239867887d70fbc12589d3147214f413b85370a762cb41b78369088a0aec1f78241049e092c2218487057e009c007801106c60a5c08283eb0b4e11cc3d045a784f2039441843eb8b6229042d386f508e6107438b86db07d516c62de83d904f2176c2e38a0d146216c42d386f508e6168c38a87ad0c0e196a221c04914190fbe13b83ef08860f9c4df85eb847e26ca221c3ef134609e41b1836f052e0da422282bf1406176c14d853d090e26d437a84730e2a1c64072883117c2273a1f7c36f06d2111415f80e504ee00f450183ef137e08fc51843ef86de) (q (ReplayFast.packedGroup 6 0x69a4edc5e704fe07ec18a45e58d4e0e3436d893d11ee02540a785e493b30de44c1899f072e2fdc0d349d7871a248404a81c7026a179632183190bce17924eac379034d19e633c874093a7100c24f49d18de613fa205c17f081613fa4e7cb3703bd27362218c0d03bd272634482d7138926fe0a782f9137d271e0fd8318938b1b241e149c398ca2df415b49c1837e0ecc0bc83350bb60996132837084170e2410583148e27154c38943ed82ee0fb2335c66b0d3126fe0b88c38937b03bc5e049bb874a0782076c0f117e5039e07680e6937308240a5831882a3054464749b7858226d6355868c92ab23840d3897c91a7234c0d389549367086446949b1969e0f0a4d7c179086926b659d83c293532cec0f045b78a2e16da4d3c2d112b9039e0738024934b0bec3064211862a0c5c02282109347260c1a288aa8f5b1ffc40185a28c470fc431184d48f432d545ce83708f3f0b4416b89208e4b0e64392472f83ae0f1c01f8bb48e5b08641678ac6818f031c54c8ad501fa2a9a392c39712851c5617d83708e27033c0f0427587c609d237ec277172d1be659d83bc8deb075c23e8ad48dd329bc56386e780ae088236fc2e715bd1b761f884808db70b5c49e46d387e2148426e46c382aa076233dc4c709a917fe28f85fe8cf31b441e046778a4231ea339c689034d19862598b988cb70ecc1b8464587163062316c16d0aa2077a311c5390901181e0a784dc8bff0fc426e45eb869e0f122f2c1fb0501176e30f86230b45174617683168b7f156c25045bd813232922dbc40309fd10ae22f842a8b630b4438a45af870e31b22d4c553183d15561c88c368a7b0df460d42f583e20bd212fc1ef04bd12c61bf84b08887154c221444187461102211c557084514ee1c6863c8a1b06f45ab4501870a075221ac55f0869064e2da8192809301242db44fd888e16ba279c0650df113960248bc689c70ea459c87350aa6110c0ef861302b613f2258c5451971125e2a28bf71971123e2a283c1169e32e2244cb7f00860a4a23cc1d7195e030a227c3c703ae02245b7444982a60762222c2f71775110e1d486468883153c2aa443d86ee0b5c1de443b8aa62ce439a81df0646191a0d3c545034d10d61da80f303d510ce327842f8a9615a2215c72d0905109e2a485430ad106360c6867c884712d42bb43d587aa077a210c55102c6077a1f7c0e3023d0fae284852a879b03240f043bb8abe0db60718b3e866315a4197cb8b0c8d0abe5c8856a855b05e41d9833084f30e1c1d78c6c84930aec15f80891859091e02e8bb08347068c25042438c9a081e2fa8640834f025c0e641a39772017c24d419380820a4410a411588f214fa028c45f0dd5012e2598bc88057017c01540338b922f12018c47b16fd009e5008027084e00c42ed8207145500c61b186f50096013401880331356000403083cc8097012c02689ab0b8e0f32025c5ad006200cc0008019009a26ac0f9836f06d20db429d8335079a017411182bf0bba18342d1403380820142018c04d0a020fbc4d8402794020134013804b006200cc08a819308420a2c00484888063171c37e82af003201840188222806714dc2fc82ad006614f40d1843b0941068e019853d0a6e17e42524193942e091451c4115822a0ab40268033041e14ec0c989a900c20cbc5ea85a907d614f429b8b830941064e08a85c7006614f429b81930de6088c15784a48327056c1b1836906da1bd419a4115809a083c29d81930866045426b4193809a064a025c04b032710cc0228420822b0124210404b809a0d8c1b68433062e0a2c6054027804e2802019c27900ba04540c94027809a009c01983bb085500ce4d982471379009e0268423041e108414580450082002401380490dfa09242f289ab009a108c21e8441009600cc52e8a3713ba290421781a7010e03e403686dd0ce2293c33d8bf9022500ce025824304a227b44e98a31146a068c01980f90ce5092621180090dfa10d2107c36306da09242da84210516011418b820e8847108c4de89af047626ca220ca3904a2298a21ec9e904a22792124c249009a14f429b843304f211044d98247087a26f2220c249009a10cc13c853d0a6e110421e842a88830924026843304f214f429b83bb087b0ab421e849c886710cc4d689af045a26ca21ac5370a7a09e42504427809a26aa124c04d135609242da842105160114107836306da0c5a211c423084d09261248449055a10ce219824504722822219ca1b045e2832124c9ef049227fa215ca37049228321ddc2510775109e51b823d1435108e12882391441091e123825113590eee4de824514250ab62e387128327070c0df82ad01e901462da829104210136026842b077601540e081bf084e07d419785c70e5e014450282270e26280c4fb85bb063e105c2278441084627f44fc81931682138c0cc850d13d50eee21583bb084f109c4f843bb86d20db429d81f500ae171c0288227066a18b426a404d884e27c402b89f3000201341dd442793ea08cc1168426885727d44ff8247049a109e4f7842713e50136148804c884f00ec21044238a6e14ec220844f09f110861458c6087ff0dbc1b181bd03860304062804105290fae29e853717ca16a42524279855a017437e8278856f154c0f042798a7a14dc089849a84ef2cec1e04243886210d451f411380ca) (ReplayFast.packedGroup 6 0xd2c2d5853c96fb05945be4bb185fa0cd25d3c51306712e7659c8735056e31940648b9c822b045426a4b9d8bf20b0a5c4c0c515312e0e2f8863a9703179c31d430b86160c1c603827c860b0dec1824943874e0e8c4a143058d0e1a3435e86ab06b20c1413e4b7d8746186439d844096e309b41ad4b6785fa0dc25afcb390e6a27341b589c296af18940c086d5022628b25a0c181167b156c5ed4b37872e0f024e1c3a913852cb601c81588c5b0e843164b19898a2f4a572c5230c6529ae39a86131891293634481ca8d731a2c359830e865b05b42a8832d0d72077a524c6b30d2d28fe006801500f5277e00e800f01810c4e1898ae485070f941ef84d48217042c141893385ee2c22080c10114dd184651f86c6850703dc0858283163229ac4ef460f875a17961c68c6c85070a0c58c810b0bca24cc5a388eb012a03dc53582eb1531160e30885830c1d0a0e58c8b4701ee042c1418a4d16120bac1b28a4896330a0c1d685ae962b0ddc13f4455894a100c260405380a61152584c38d0422190a573c317008a0c5256dc0130012030a56cc2110c792ace00f8011017d2a162a983a903bd2a061d4843a856f0ea415b49df913e277a4d1c3c11676281244fc9a312ee0d1c44f4a6d84ce02ac3934a038ab6280a535c2d905aa24ca531c5f901920af2530cc670579297e1f884d68cf319e43244a5d84ce318a15dc1f703ea0aea52dc6b90651296630c864a8c03180430185a294af13142888a5587e21352529c5f918c929460c481830049293e51b806105710c961d1855308860c940ef4a4d807e010418c4a4b85aa24f251bca37057d29265e180bf0026099c51b8ca893c7278c521415187160542523c921093d2916266853e9383157c5a589c094870ddc1e142838c8a0a0a520c6970d0a06aa51dcb33088128ce1e48aa6939b154c1d48b390e6a2732500c6130a05271e2af8a009243018c0ca465b85ee196a3cfc31506e207ec12b827e8ccf055451e4211862a16d410841a98d2e1a140d4428391ee0e3408581b913ae1e7c4908a4106fe025412c89c714760bb432185e705061aac51983990ccd2906085893c92430b4416589328f3f275c085894d06f21e7c65d864d12421b241ce83c293af194c65d4921821624841bf86890d4e275a51fc735088526d64da82828323016c0c849c786fe1a1c35281c7138e09f251dc37f062a0c5c0fd8135147528f62898b3c94771cb40e349c7826a271a51cc55d03d528ce17682f70d7a0e7c4bb49f98abe2d0a396c9b504f91c8e2aa8ade8d3f07a448e45ab969e0f02243c4c116010f562a883d483db05dc38e410b9466042c243872d13f20e243218ae704d60c0c145828d157a2a6c017c5ab005e07b434f87230c2128c65b0828d0c8527e651889a313f128c61c482f7062a2866145864293f3227c51889f3871227e2243c10b146603dc174431384622b22085c389021627e407b810b06261cb42438a3313e6227c50c8976890f0984243805300ae0ae251bc603044e0ae2189c10b06ca0ed41d8872d062627ce4d182d915a50c4e51980f7113e25dc189890e8e5b28cc2f289928dd305f45df410b94660e2451b810b15a627cc37482f70c860e241b882890629042e5198a3715a6042c4c9834f1155042e5198a3715a61ba41d983950bca2d1c4a6890f11d6033c38986950d321a2433f86ad02162d444c5410b834e025c1a9810a8dd31ba42f289a28dd328dc4a689770dd21cb251bc2d9059e253251ac3af079d28ce3298c3507120f3c1b283890a760a2c18a41c9812e0722189c06902c20d1c559831314e1093e29a80a9011908d6125824f046a2c52518c34712ed28be202849e934b132c30e89a4939f0ea42a989cf18c9121e1c48a23090d28b628d84fe94170ea45054487890e01ea515c1e700b62cfa514c7350881289e5638aa7054e2b6a511c03700f528864de81e2943f117c2524a1d80d22a0a24dc4030ab6126a374c21704461ba42e3825115b1286e01b807c943301a41a38a70942f1ce42204a158aa20ea4220816d139d284e509824504722ae2509ca6d045a29aa189c38900aa0c4c03d422582f208941564a0f96322a041228b0893d7157c0f389eb167d089619a85cf044a01740f1431384120c4a506c6130c95282e13082b916be03242fc8a0b056d03e65518a8501f22aba505cb3718c928260ad81e6940b154c5cb4a038e0213ea3ffc397068a0f0236dcad10dce29d2189c039062517965a385e48217042c11c82a88bcb1ffc36d85e493bf0bac56945e58ffe17944aac38d118f193431f45e5918e0e741e185e50d91234e3098442918f0de41bb88c68fff0b641c6839d16a2234c326853b11ee267c2f98379034e1a1c3448b390d920ef43ff891d0e2625744ef8a028fff200c3ff895514070d0c4c14a0186ca0be44e0c9bd167d255617b89c091a7234c5a8838d12aa27e65a48c4b004d234e5a8895513b20e3417b831516a20e741e186c70d922ce434488d30e2627fc2f38289004e0dc41d989f893ff0e34321495592aa27661bc88f692ab0e741e186c90d1225541a189d893f324540d388b893e32fdc0e3495591c20de44aa49d993b223da4f7c55b09e527b60a7831893d705c44de49e98bce0a0a4f3c603004a03b462649e5895632424f1c0670581277e1c68b490c82179c01349dd9362)))) (q (q (ReplayFast.packedGroup 6 0x2bb457a841b15f93226571877c95e7150c1bc8c4c883f0f7c20f8af298ff1d3c25787ec88630d3c1894023804600441ef83e5086131f61698a4293572e441e047198e3226aa63dc5670dde2972605c3a518150d1e1a381fd05de1ae23bec5430a821df2638c3b302f22fea303c5230c0d2a3e2af8ae2886332ec0ac84da883b10c420e8a8e956f008c00c831f068a18640b28195156d2d3e17b8a88964b0ebc2f24b03816a0762544c38d062d10c6544842508622c9257dc4b709012b8e0de8b4a95832d3c0e5441f87c22bec20f841b160929d653a822f15a10c365818ae3061a2b025d7ca13186d2be6256856a95df152c62e4579896a15e24fdcc650e89164e2ab859d0b2e0f841f184bd093a164c13a4001803200445d780008743193c3f341058a9a0e840824429876a2cfa13ac55704e9107e20b85970b1e176220cc3e107be1064575841f15dd106620c842915f115ce0f781f10cc515c62b889fb0ae62c0223bc09708ed15ce2b98b4a95e30e741e0447188e22bc22c9c0e50c0915c62ba8a070ae22d2a2c5c58b0b2617da636c5590af5319e1c2844e98c3148c26e4c5f8c4213e232ac3870ca931763278c4898b720cc169884a83bb0e6c1ba82ef077a07743634c4d873615345ca4c3d871a30f253bc161172e0d045204a0f8d0e072a11cca0f047208b453b4c37957a2b241178a70985b26c42b745ad8b5a18a431d4a7f94fe31225f0cbe112e129f61168a7c984b14e426a4c1f983e213c2548850983f12bc256899498372294440809f10cd0cbe2a5832e983318943794c138dde159a606c1610742094232ac6550c7d302e29e8bdd084130261778b7c980f12e42bc4bf985ee30ba1dfc33d077d2e863298bd2971b31945c5852a970f150c4114b698a3e175422844618bda118259ec5f10c852ca61be81ca80bb01745c34b27874e08da518c391146107262a281c89553053c36944458716111252ec37d19610dbe0758a5c85770dbc01385e706c60a5a124c2bb04912a4e2a98c88892f0dfc24b45ab86f216aa545c62509f129a62a58b8d0ad1299e1bf81cc94cb1a2453749bb8882241a494c4b1125116ae2d581cc9287033c4a1494987361082426c39b1741204606789ba894b156c27d43cb8a661292082c2870ad5040e2a686870d122ce438281e1020615aa07cc0f914ca29a40828a9282130f2c408850910990406080894914ce04245544a899512106c545441d964e10745944b118d920efa55dc54b17292a1e1bc8b9494cb03ec07f8a6494ff2cf439f432f865e15aa53dc3771729006e00d800d018511ce2398a9c918307cc4604815873a1ca21e5c50b10290e061c083ca8d870e2c361465b837e196a247c37f091d08ee1488c7c846b08d411d4a798a9615aa537c379039923060fb8294917b2b4c5378239158d205628388149093212446082d11179212616b82cb11991ade35b884886630dfc1698496846f152c1984235846a29e411b824d14f529e611a8a7f04662a3a539c3fb001e168a058c0b10049252608080ff020629ca349c949119a069c41c431386262af2005c00b001203d2143c69303bd0406553810115a909462a6828703bd08f60a5813f137908ee11d8b0f1622094453c423b847a2a1c11d8a82847b08f411c8b1c906308b455d46b790760b2441842c78d6e0b1a59ec6f70ad50b1e163891f05aa20e235bc2d90d6d296e2a6839b149315ac34981e0938709dc0f04943874a1eba417c54d0736322a252c53909491c3e37b852a8d6f0b34169882c858f0b3c163882e86db1cd459c826105ba0ec44e1433f81c6327a195c0e3194107761d281bb03b90b7e2588b4f1485084e1d983ba83530e94210404592e206a41c28a4b10aa0ca448e8c1303760ea44ae8c5b13060bbc16f80b305c207645b4836705260a5c022821285bf2f8449e837b058e096463f8c5e835325c4042836d0652309417082df12861c3c47b891d127a25744c18553067e0bbc0d48b4d11561a5435b862d03be0cac4d0815b0c262cf20dbc52316da06da150cc71004d06a617781390d6a0a8411781a88d6b0bbc1be8139140a292418742a187520584150436d94962152194c55f075e0db2150ca5b1409077659c86b50d7a0774150832897ef0bbc5a64b7782fa086c19b420d979a08340ec44e58292076210ac06116ed064627282150b6a120200ac01503212fce05c8be5828a0762504c03b00f5005600d801501e90cb61d0832c8e1f06e40dd88b886171c3c22043058abe28220e7c1b9060a0c2c0e74449871e02e42244a4b978a292a389c3a70e252f8e2ae83389497042c525897097b7320447b4b5f87622d7a525cbdb06ea0e74525893d03fa0d241de86c90d4e320449e88f7012a2e0414042e585ca0f3a5f0c1fd127918f662e863c83530e8c2a981610352077a5efc1fd15752f6e4c98bd3870e18fa5e3c55b09c50dae1b58b9c8997187426584f883db26f40f68024969b09641bd8662946b11942fb44558ab611542df4309872628d213fc6a70cc60c2413f49c18abe06f45aa850d08be2d344e042078722081a5e2c3910c7d2f0e1c883709783007400b80f4977f2f7429e46b986fa04e435c853c94b319341e849a38752268a33cc39d0cf11cee1d18a590c32059439d4bbb96721cd44e142438722090a52cc54f14b127761bc89dc9773) (q (ReplayFast.packedGroup 6 0x56c125824d09b610da032c2c50efa193c1ce854b057a0194030849f094e12ec2b5897b0e061c1c3868b390e6a1b84368856d08860f04309824b049a2ff421bc98109ce13ac21b477d86ee0dd41bc892d12c2238c05986c28cbf251432f82d912f11d3e262864d0a0a0d3c328898309b21354285854b073a04d44bd83f112fe150438988e30cce25842c9877d14d61b1a389c37915821672095c4d902561352148cb61195e0b441ce838f0fa6260c2a5864f0a8212b45ca856b06ea1c0c4b08b3913fe1c4c14889090e9e0c523bfcb390ad91df6285897b098a2f523bdc1e912891de61cd8a4103bd0a3e1ce823685130a24147837081131c045ea403f8c4a06045164001811200fc0004775967e0d740eb45dd871a2b622e5c5dd0b9610e2395c3f30176120a143c54d050e159a000c0010e551dc60008c668ecb0004539423d800208f20dbc001036d1d760008a5083db00040f643ed80020fb2300c0010c011d660008a208ea300044f5474f8002271a076c00101d91d2600089bc8e6700044f340e78002039a38cc0010f41113e000844e8493000412445a78002169a2edc0010bb51bfe0008cac8df300045b6464180022dba2dac001188d168e0008baa887300042d140258002009202cc03d00b210e420a805107f515f619e8b36835b0d144d1407d807201540d6807c82070e6c1bc8543039a1a2408189c48ae30d2c57a44d189a22e6a26dc40d17f90a060fe82808163000405380b0885f000405686fe87cb0b4c49c43a1800216d42d3435186920b4c1e24283826a15ba13ac2d90789000600085230505008e16b8a428023038465040019742000400883a1100500462ab8283000219341a88b4b0afa004438c84b90fd900060118803050615c40118803000209d2011c0230a0a0a0a05ec6c70f61008e37c802306a21d3a011c39d06a2008c3db82d714861b3c37b852b0c8231fa011c2d9073a152c011835107ca1ef405e87030e1a1cd43688c5d07860dd421781bd15c617ac3ac855b16921d9430c875c885f0f141a78750817b14ac25780bd0c821dea05ec4a7017a1fca1f2c02306a22d443f9852b0e062ce43898787151e1e721efc54308662e442ce40238046150c1ef83e50506141426d842f026a106e3998704804715845d08351038a1d242a580230506190431785050fae106c64b84c116a21eaa3b6c0e1076a1d1613082dd057d164e1ba8592855f0f042a082ae8ce70b1415f459386960f02236c3b51829107e4178bcb053e29a220cc55d07c50d461a8864d190211b21a8c2830a2610645b080b506a110663a28593100619cc141850517421de43bf8751083e18ac3178ab708321dd429587031672252410987708e8b164c40182830a0a0f7c1f281c50a86152c23685690e0a1a2437c856f026a136a37ccba10fcd19ce3f686418a3e0a0a13ac4a704e916761bc8af08b2f0ea421085091925163e2a58af88aeb1a243828a788933194c29d444b8752108200cca751589004600c8011089601f2172c2e5010912362d7865318dd11ce070818c88df193c40a446d8c9a008a214c6f912910f8e070842887c30e7416b89e2848711bc2368a9e841f0e641e1402995da11cc57f40018bf216742cb86050052322c000857507c202f412188030aae329c2f3820e84871e1c3ce83a90a86090c39443e18aea165c2ce86050052322c3ce855300020a0c28285f907c20f8c1ef87b7093212742418557011e200c246858f171912363c3837f0a8612322bac5970b3a18140148c8b0f3a0ea400082830a0a17e41f083e30aea126424e8557100619043c386730a8629a43268c21074119062ce859700520f8c1f08575093212742ab88030ab61fec00083df09061814645879d075217e41f280b518fe163c632873f0d361db22c7c59d00520f8c2cb83e1093212742ab8803177a181224cc0010052165c2ce86050932039457186728aeb00a400083e307be1d12246cc130399083e0138b4a803f01e409240018b3a165c00085570506007c3028029191617e440183510efa083c282842f0e061cd43ca43518b3a163c1c98c31056b17dc321401f8b2e167430280010aae200c10780290506007c3f98351072611e4580862f15fa28c4570824d15a9083e2ce858f0c9a0e841e885f718d100062cb859d0c0a00a41f083e3093a0ad40728001169500a6141848d0f2200a42ba84b516960d8c000820f0c811c661f083df0e3100a601485970b3a1814246878b0505272e1d689ca8f170eb4253878b13971934611478b90061414295870303d20f841f18a930f3900a62cb859d0c0a07a44018791091a129c14185050bf20f841ef83a10a561c0c39a89fb191e12cc644862f15c62d2c5a8802915661e2c3bd80951395323e1d08791091a2b8c1a847918b3a165c24684a70c0a0a0c2fc84bd100612dc0f48c8f0f2132261d0841f0fd91e461d08505191214ac38183e107c61ca4549839d0f21323e2cb859d18b218123c5c3e107c62a4c3c540bd87c60f7c05e848299170f841f1855f01e612725dec3930c9a193c3f383ad079d2cee3298bbc8f2b31943ce476d884219dc3b647458bea1202339c3e307be2acc24143518fe616742cb860503d217e43be854b0e5215ac1a883a90e0a1d143b886730f291fce3a784ad0fe52bd64a48b3b0f61106e20c83e107be) (ReplayFast.packedGroup 6 0x194c15044918efa167c2cc85910b421eb43c387990f0e16bc3dd859f0b32181407b8bc103ea1e740678695154a2aac3448783053a326451987571522025c3f782070f6910fe04b802088770de461643c58a9a15ac38686d10e062e541e2837508761efa1d7c539092213e2149c64d1496075632787e282ab0e740aa41a786fa069a0aac64f1575022620180888183003c00e82c502aa1d6c3c880c082ab07dc0f982c5186a1d6c1c882928233030c1d783b301ee167c2cc829b0c0a19342d081190fc60b443e9854b02aa129c04084af0fd2169420186270fee2cc430c82e715b9055606183b30fa60e545ca856b06ea1c343e486d1168e2cbc3b4411981860ebc3f180c3075e0e4c0ea83b302aa04642a0852f072a193416883c50fa61fbc3e486c916a20bbc5a687b4882b0ed43dd42998bea0a621e4c37505210da61b4855b0fed0da62538be9010312b43f740218f3a033c335401786ba07dc0f980170532045c3c540178fce008414687d705ba167c2cc82b3079216641b48591093e047c02c8017076e020403c8b570829020608f8b65093e003c00b8081087e13523f6c3790a8a072a010c3b3051a1f5c2cf8599056600843f3c11b0f15008638e8599002e008408f849f0fce065403c84148fcf003c00b817b080602023ebc1110f151f3628384268f870b141e147bd8a9a2e5a3dbc2b714c631923d5cc650f251e8e2a68543078216ac36386cf011e2ce437b81e10ad60324253812086370784064812082ab07e40f9815506351e862a586488eb71f8c3af874a823304643df87cd06961d6a3cec54d10211e462fa839111811e2e0fa81f3175d1e1e0df83af0f211d7e16b87b4865b18641964757801e007405f820713bd17de2cf85910c7e18ec1c885f68aef194428744b98aae12e42bb40838cc6020a189c37d1771046608c8341067a1d7a08cc757068a1f0a061c1f903ee06f41c9837080ff03dc3c5879d03ea003c00b81f3003a1e5405f80c30f420c4c61b822b0f0e046403f8bf518a51e86007801d017e07d400b81f314261e1c51187a7168e0d243d14787837a1e1a3cec78b01ee003c00e82d50f2a02fc0de85a70f0e0baa2d3c5a704551e560fa81f3152a2a5c1168a9a8f230e1c5aa478b8f6a313c04a87828f0f0eac1c28b54845707d40f98abd159208ac56945a783ea07cc4188ac6857f0afc2d382b88027004c00480c08097156c201804a84ef09dc0ef477b8c0e2dfc4f646e18a8a025c2d546ad87320b2416f446187360b444d6881084d309a42304699896e1b1232fc00b16c112d628383e1895e14aa148c541095a313211cc1630a120942087c0e30e3904361da80e103c5002e00589090ef608e44bc810d05a20b2442380b3125904363be8983021a25fc2a0823912f20e640058909021e211c05980a3125a0ddc327854b14862e5436384a709521cd44bd864918ea12d4071819f8bf2127a087c10d12fe1df44c1823912f2193c3be8983095a150411c897907320a442a58a7b12590436047877d130608e44bc80b51662211c496864f07c201962f380538726190a005c08f0efa260c11c89790a9a014c032884705a2033c40886990cfe1ab4086800b095a1b844964065847225e43be89830c9e08e44bc80b3125a014c16483930736023c62589e280a70e4c4a2877d130608e44bc808f021e193c0298847125a1df44c180b512fe150405183c70a9a067c25384a912f6039403285690a0a12d43bc89810a12075444b44b58fa6101c320406581ca1df44c1854d047225e41cd87030e1a1cd43688649148617e4032419f8efa260c05a897f0a8208e44bc837705a63132029c23912f224b41bb877d130615341cd82d70c9e0f0c36786f700a625fc25685410ad5014e3be8983047225e4327877d1306153402981d512f6225c25784b4821f1df44c18b3112fe15046188847095a153411c89790736193c40a856b14b617e438187070e1a2ce433f86d103be197c626810f078a0dd40cf8961168e225a32fc0c90cbd1df628e8c2a8ef3280c24f815b0bf2273a3a7c2c9174508e63298238879f14242b44239810a155465d838505ca2d8c49683cf075a02142a38961041a07f45868c5516c2162c08b82230471151e3268c808613194c18444db8abe2cfc515844e896b14ac26d856a887b142421342ab8a8610ca005c259074a0aac2fc82a903b609ac07b829b12f20b9c21e81e10a8e15344c18aa71532002c5da845f096a068a21ec3770d2a2ce435386c704fa08b421e4745812a26d464c46e1966225fa33bc379012a272453345c1967a06fc2af84a3098e117c2508bc90b96190a286c3930a19014e22f8393167a06f43e984b307e21cac24085ed00a6157c25184c709921d12029c45f09660fc424085ed173202ac05a872b037a01444c0854907262cf43e9890900a614cc33b88970a122e84370405388be12cc5cc83f10946131c2648439004a1ccc20281a300961704029474588721d24202804a8dc325e40b18c750c8a04d44b0834b0ef1173e1d789c089b7150c47183930a1226045d0863f0e9e25e221bc64f0b250a3e327828e8743100c252424d84c21d1416e82b916a60e84149424b84c202a40758c6280cb0194162877d0c9e0e742a582bd14c2089c25384bb0b9e15ac4bd87030e0e1c3459c87350dc21b442b684430782))) (q (ReplayFast.packedGroup 6 0x1fc0e944f1826a054c0a181ab02b6090a1e9c47709e21e5c1e98ba10fbd13c623b86450f8e13c43e8864187260ecc21c44f18a9e0e8c30c816509e20d0417786ba8b5f11dc400457f8c9e0f0223bc4770b5d15662ac8c1688ef19540dc857708ee0f741ed87dd0a9e15e43ed85450d821b9428e83d707b6194431d857f0bce129c23a460185c22cd226bc45f0dd613140e181c109ae05fc2078c3289af044401283f709ad17de1fb80248af314742bc45df8b9e12f6273844288ef147423b85790fe111de3288bcf097a1d5c3f5874d08ee16be641878488ef12ac23b43d38aa216bc1e989488bb704f40f645d987ba0f6c2a786af088111de1eb83db13aa151423b44f187ba0f6430c84f08b9f06ec1ee83db0a621a740ef449b88062fac24d45c38bce1b722c3c2d113b916161cd85870b0a1ce434a86c90886077c2e187b08b9701e408f45c180f206ca2dac4030ef116be1ee83d902c613b22d3c55d1865020e1ce825906ee020a040cb390e6a02022d0c45f07262cf428681bd0a7e16bc1598269099201340768a6d143e1044012404380a617fc02141a788fe1bbc0d3400b837a002a2cfc55b037a144c26284f90017103c37584670015120661284d50902131c2f6804c8b330dcc36b808c8b2326c40e6458f870a173a26dc2d1172911fe2a0858e88e30e4c3974117822e099c046444f86ca2d62223c5df0099002e00586588873002c26d4431801611fa139c00b04e500060058000885f002c2e043ed8016172a1b9c00b085d02c600580b086c7002c3b8423d801608f20dbc00b036d0b0e005875c83db002c0f642b580160fb2159c00b0c01090e00587588463002c3a840ed801603b20fcc00b0e91039e00580e683ef002c22741f58016176a0f9c00b0dfd044600586f880ff002c3204059801616d2026c00b08710096012800b80fe002c2d3402986ea0552010c3750359003e1a483308017003c005401d813e26dc2584019816a157c0718774802f12dc05a86c4801700843c5800b06c60134321400b801600643c5801703f216642c885a105c6016438c81170c721a641b981f703ea044416185f916c2007408d82c50b3e07cc3ca8777073a0f0c36387350f5600a427e8765086201e43b440298052090c23840598016045c08880170236167c2cc859106ba0acc24f805917360ad200bc00b03ee07e400b8bc2803b002c0f483bb002e0b8a00cc00b0b32164400c811b022e00742ec8447173617da00ec01d03e62b1200cc1f303ea006200ec23100391dde3d38777013e1f62118c23116091d7e09a84d88eb7153423047238e6a2ce42a9872303bd1d5e2928c068e97056c500473396721cd454287239882110a37ac3b5178513ee26285130672306427d46b5898a144c2ad840d18bd19663208a3c81ab04a40278658810f013c04380d48cd7014427946378c3e0bfc19a45af898e128a2d6c5ad0c6d15c60948323033605ba126c3b105ba32cc126452f94ba1bbc21e447f8eba10d2126c3b104c20ae410d8391049a16d40e08b66849b0e441d8826105762e14126441586f22e4a1e2c62516810ede1bc86c70d922ce4344856d033a072a158c2c905610ebe29a83ae875b14545db43ab86ea15c21b8c34118110da61c68bf8864f197c471427f86f609fa0e7c37f039d0ac61cc89e285430d0435a42998b321cca149c09913c90466291811884e712dc0288b5b0386070420780b1004a0fdc5cf423f88be12dc2df42338a26190c23f84d48457131428883a080470e6c01141d58dea190a08cc3930292190c369804389ba010c0e9404993da012430340c3935615a2060c3910bea309a03fc2c500fd020615b829f18c901fe0fa81f30456169c11f8233157100863298387001e07dc0fc8021140e0dc2010c00b18420eac3dd87d30432003c00ec1f515a1003e00581f503e6193400787e318421eec00e83ab0fa6086455c808503f20b843da85dd03fa1f2200ec00f0fc60e1c32681f703f20a841b8400f8c9a002c2cf85990b2216840078c290f59003e1dc81d480171d2c3be83ad05260eb43f1852f001e030c1ca81f500160b14168875f0f762cc41da80810fde1e642a08a5b14c61ca2005c0c10f32003c00e80c3166202045b0808f0042002c1d887ba8017003c5b0800b001e00740618b3101020e543f78541078a04145a381610ed100763da800f01860e5452186c7167201fc1c9801d01ee11e40608b610b3e166408c829905620acc3cc827306d218b43e9427394861b1c59c87990ada1cd436483770cbe110c0dd81f503e60c94193866315962ae4139847d159d0a663638735167207d43db8798823301fc060800f01860eb41db40c1801e030c1d680f7076a030456f872305cd030600780c302321052007c00f03d20eb43be82930f0616bc29780c102061e62060c5af0a5e03dc1d680c103ee07cc0478097012a189c14c87928c4f0de41cd854d15e60f0c07e89a88b5f0eb43f142998f120e4414c400f8f06003c3c1852f01ee0eb406080810fc602fe2a1837902a9003e1d680f70182003c00e8b5105ce02fc54c80950f6914be3be852e8b4b1504248c37702a90eb624880c3075a1eec3c38491018603dc1d68bc10b3e1664302838703ea1e640678aa515560a745138a330aaa0b92297c59f0b3216442d087ac892312441c383ad16aa) (q (ReplayFast.packedGroup 6 0x214a2d7c99110a6040c2d785bf094e12bc4cc855f08be1cac1ee45bf90a6040c4c885af0726193c30488a912760e7452186cf0dee14ac282850b080a26622d7c6090b4b16fc49d85a513390f761c981bd07b904c609889208207214c1e388530cce16bc08188a7131e292c085896d11e62464326834b07361b8435741038b5e199c42989910c9e040a2d7c1e90b5e2682357cb51133516be42985af0d47129c25785bf1332117c2fa86dc8b5f199c35182070bea19344ff88a911ea150c2d746a39322199c429864f12b623d40e8899c8793246c4ce83c912dd1a46125844908611a0e2f985ef0099199e4d088530c8a2644330c64f073a19844b7854b06ea2e542a08b311339040e47a8103123510fe4ad88f5133a10fc48d4661966216fa304c66712750f1e16c8990859f0b3c4ad424f876a09841c78661078e182407382b5049e2cfa1e3c13d078d199e16b89908ccb256c16889908c4f0df40e6443f895a10fa081c627020519861c78bf28cbb17642c4423d8712328411e8c428c1b20445ee8c988bbf0d1437040d5811e179c158400380060352043c003010d001e00180068b13000c2c445db80061c422ecc0030cc9173e001865c8a4b0d144c044b98a4a12e221cc38f087117064ad82d102a9124616b84908b7f12b44ce45af8a9615ac382868912de297447a4599868a1bf2083c1030c4e03ec0838a5a8ab30b545ef45318e6a234a23ac0a90bb50f7635d842e82af0e340ab81f9085d06563288558825f04bc030819487b70ea40dd8b390e6a0c9435e43818e7e032434d82b685b70b6c1c043578722190a1aac5210b810196282847480072e842d7854b0b3201942a183dd07b632ac382856b094e06e45f685050e720d5400183570ec210f428587dd0faa131465a87cf07460c121abc5af0a961664032854307ba0f6c65581b917da14c434886c906f20e741e0856f034a1daa001c3550a621a441ee83db0b5e019465586c90a8616640dc854b17da173c1bc839d078215bc0d280030ea50d560cc85bf0b9e1e6c001c5af07ba0f6c0328cab0e722bbc2a185990372152c5f6837906ae000c34183548b9f16bc2a5859900ca150c1ee83db19561c142b584a703722fb428286950e721e3c6328357056e2a1422185f90fba03240ad861308e916fe2df82130fca16bc2a5859900ca150c1ee83db19561c142b585310d221b242ec45bf8b7e16bc2a5859900ca150c1ee83db19561c142b585310d221b242e785d986f20e7453783c3020e1d322e7c5af0a961664032854307ba0f6c65587050ad6129c0dc8bed0a0a1ce43e787470746176425787dd060a1f522dfc5af0a961664032854307ba0f6c65587050ad6129c29886910e72157c08780e307760e5432485f90942119c15a807507de023c0578a6f14ce1ea2298c0650b5e150c0dc83dd07b6152c2984599974216642d742ff85fe18322d3c6210c3a01322c3c08f0bce1a622c2c55f01c612dc5f444fb826a28f20c0c4c5178d00fe0c086d5007e27bc27d40458ca6011223bc45f0cc107962f9864283b3145426b41d18732161a032c47700ca200202fc38f01660762000c1d102a6079400081f700be169a2b2c55d03e607aa24dc4b30db90196032878488eb32342df40bb815602ec012444786e62d821fdc40f0949019603283fb088d10161f88b3d096612042028b68888f31443b543fb8a1214143fc83d78726190c0de84c50b3e1ad43758cb70c3a111a191c4d5196e0fea0b7c3f1097e309424140058b3e002c5eb84a48007001400183dd07b606ec1cd86bf0b9e1b1c0b7832307810d5e1ee83db03761abc1d485de86ab0f741ed81bb0d461612182c6470c92184c2fc849a83cb157426281bd03ca1dd45f381f280cb0c143fc8ba10df216bc3c286ff0fca01940de805080cb0e74327854b07ae0f6c1aa83570a82159438286e300ca11d21abc7630a561c3433386d10b261f121aac39d026a06f41aa8763098a199c3e2834b086e1b1c36587350d0a2bbc0d5861302b6156c375850308ce103c03f43558c9e152c2a084ad06ae0d543a186f10ea50d562a5864f069e0d5237fcc750f091be662887848de3157405146e58bea2d4a051c0e303ca1dd465780a303e5045626286430a2604522fbc05104e6070c0e089f701be17da36bc0e504e50c1618287848d8305cc0be83728cfb31d45b080a3195e176a06ec0dd0cf91a7665083630cfb035c0124609876a039c0f145998c9e1f921ecc2eb16bd0f4e63a8b61195e0f4a182cc5106090f4e05585da860b0c143b5438586c60ecc0f18b3f030614d41b985990cb10d8e06e8c9a86af0f741ed81bb17d90c1634e816306c61dbc0b2877307660c121aac3dd07b615a41ab870306aa1afa1b1c3d30d3a058c0b283630c12151c0b1879b0a92058c0b283d9070a150436043d98c8a056c3c687c107b219f2304c15b0f1e1f3c1d9860887b30e4c63a83d903ed1b060b281bd02b61fc428683270766157c0f186bb8d82128a1c2c37506960d5e1ee83db01860d5c5f64363870a0f1c0ad816306c61cc43cd436386c60f6602f83d707b22bac2698af68d3b1a742a387848d3b0f4c3c2869d0d761e6c18487e48d8313240fc46bb87a615241ec83dd09da1e1437886d1073a164c32287ca8d3b0f641ee854909da1bc434e8a8487a711dc1e987808cb3) (ReplayFast.packedGroup 6 0x23c201ec3790ade066c3d84005800a00f42a5856b02271c3436880ee800b002c08985430a82242c00288e6822700f4051854b0ad61c0c59c8a8502b62e5c1d3859501920cbc30987290bf225e4074cbfd02261b52051c00b122100f600588a1007a150c2a083d710c500f6439854d0ad61c3436880c51102156c1cc854d0ad61c0c59c81df02b6296c0648081095600a4579840d111e219c4d2859080170854327800b042a028c1ce854b19460c8c01e8837105a20ec404834506ee0aba051c0e90aba028c46a40e98a96150c2b587050d1213ec2b7400b842a193c65180e90646085400585b10dbd03a610a855d014608d412380e90a8223c2074c0e91191091e2ae80a3081215f211ac24701c6063411a83790a86152c0aa856b05921c3449686d1053b0d142ce42478aba028c433854306f208d40aa82418592220211ac3790a86038c0c682350976185a11ac46f02aa17e414e829f093e2dac5564215929e0f5c10a8323194619344c688ed12f224d40dc839f04b212c41bf86870d7a0bbc65d8966845309043184215842a328c01e884a842b157405188ed0646150c49a898d0aea12c20f9cca30015079e258853d1249040649488da81df0b342f540c587320312074c37705920552062c2c9148502661bb874e80ab0e843108088807b0c8c01e803705ce002c4c68935013232045c4403d8c9e0c8c005802b0dbd00de4a78033859624d2015c5b105ae248a009c0370b49002e015803d002600ac2018517001600cc01585170806040401e800b05760c8c5ec838d00aa085422686fb175d015631a8229012e015411a409796e62dd418b403d8056145c005855b037e025c01e81e706ca0d745738494807b002c015809701de03a428b82bb064607cc01e80c5042a113416388bc818b18d412384a4807b100c28b89a50ab600f42df8b2b0b0227fa04bc1bf0056145c005855b0646158404b8b3f06ca0d74573831503e61bec233863508aa188427b85e2812f100c28b80338b6e15e401989fe8057158415d83230982307c1638ad4802b16341f64013802a08aa005c00b0456002c28b84c507ae04aa005c00b05760c8c2b084c1183e00ac0de8471002500ae0628ad5153a1c5c4248095012e24e2009c55b093e1c04029858b0bc5002e15d8b6b0016124c01586ea8017100c2b084c108060aec191800b183e004c38b8ad485770c8c1734027804e0ffc15d44a5894a08d21d0c40316b60e82244cb7f09120a521d0c4030ab6274c38085e282eb05d41d04227801a089a1ffc5e707fd12965048ac288cb078c0c2856508ce1292117c7090c8507662ad81d88203156c24f849d17d611942e48604818f2afc0638a8d045e2c4a063c24514f9004e08080c70026286a28cc4ad12ad08565b5862f0c52171c10a84fe874314641d046af8c9e212a351c64d178911464a7879d122100f6228803d08ad13e61cb8399106d018e26284f900c60ce2191c3230d03156c204466f8aba102628989a5098a27fc30b86830812317a333c4ad11e119962e086348cc33074182420f85a2083a30ec2c51725041e2a181068c2f144c2628391147a190c5a88c0e8c13152c53f45d784c21bd226bc4ad059d121e2b084868997119c08884d886af300c34143238d6a144c2ad83230806132c1ab43238ab61ad43048513098a0f5c2eb84d7147a0e44321814d0645182628983390c3a0d5e34183568baf144c262812a8afb144c2eb817b0af9175e28984c5025615f61c8857c890f307c24345d5838229120f2c39103c917061c885d50d06190a2d1c38f004a02e45f245958a9a29220c7c2d11111061e0c7818700490c06256898c844f0c042ca8226899b0e74381870d15021b442bf4437873a10da252c18b03e6168c046449583f2133424a84a48b7f17542eb804c8afb2f8c32185f30bde169a255c57d079612ac38045a58072074a2c8c68300a515f625285030a0a184c14745798796129226dc37509b515561ba857c82ff131400584a482eb05fc0ba44ab8bf2129c23740b9815202e223ac2fd178510fe2ad84a517ae13e21c0c5b507020c12002c513098a0012205c5b513090f5e28983d687a31464205417582ea0092167c54d0cde1e72103c47500d60f4442982e508ea081c25582cf087d12ae13c806a85cb01ac23a8c350aaa0e1c17244758ca601aa1e9c63b15ca0f262f681f4878f0d2c09c89f082070a64026406b80d615e4081406b9322040c429899d0ca212e44cc84ab190623d404b89d50d1a19fc1e3806a86d70d941b5423b86f21642081c103134102e605c80248207214c08c8103132223d42df86a30722150c1bc854b02aa17042b582c50e0a1a244ea8a6f133a023c37241198c9e2642081c85313220e7411d86091276290c36786f708fe267408c8102864b0dec39a8c650b762ce430b8a81064a059c18782038402080c32e423b87a6040c429824f16a2051c4c883c70791051e0a389ff0476074a1e9c10310a619944c884750cce0f4c2d2447590a626443328103168e19820a2cc75028a11d45b046679276246c4ad83770eb516be3408006820726844298103132216bc2dfc64f127623d41ce85430ced16be4c8864f10a6040c30485af0a960e7463a8b610cce02ac2df84a7095e24ec48d899914861b1c59c873503c2319406485f9093e101c03f46678b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x15341cd80370ad2030c0cd8250820b006c08288f0844f06043634105820a001400d83ff122e150c2a5801b006e089c21943ff922e0de42a1803708662f2c0c5c2c507fd0416002801b174204144858125876a03840c68a3903161024092410591ce150c072855b08aa09344b98161181a0414282850b094e102a22ac8e70a8624bc1bf84c50a2628f42718135141d102616e8408889b14f44b1440984c228da1ffcb5f0e050ede1bb837911850ebe1bb8598844f1c0c59c8b9712fd01962538064830b193c450401b800a07a400d41258aba06fc26285130a7e04ac26a89ff0b6628d2045ca39030a062c02c818d037e2f0c11384648037022c00d8872820301c4092408b8116006c32780e997422282045c54d003615041d7810106460c5c2b580e9064615841d4872907262d8423885f9011611e2080c01b02020ebc1db83fe880b2d7c43c43ff8e1a1b441d4888118fa22821dbc01b02021c0c39a8c650bf22ce415b80c9000a0b741b683b705790ebe00d84ab062e12ac1d742d58c4e2ca409d8137010d04062a68541000a15ac2b484a70952141445180e50b6903a638686d10e0a1a2407484b1100a008c43040e9900e2164083887a807b0b54140401b81d2006c01e81a481d3006c3268323000a2e8464081008113193c49a403d8036272c002401b8112006c01e84ad105500f600d8089064620ac2a0854b0ad61c1c33f85bd11f5006e044801b190e307a00dc5410a9a15ac381873518ca17e459c82b70192022419180050ac20ffc01e8b61195e2b6c00d808b004900f601e80e887ff02241d7c5410a9a15ac381865307fe121a045c08b08a90a1e39a8b39150a1edc0ad89d0850b0ec45d4408987ae0222114cc7d124d0686312859e811312ac04481a1034b193c48841a1800a1a8c080c64f0c9a15342a0893511da0dfc04f84b10d0e1a3459c86ab172e2a144bc815b0c4a2fbc4b3834d03fa1ae41ac8b810509022625580050112040448883af0a9615042b4856b0a0a142c25383a112260e7414341018a821534074803d0ad2142c01b8404807b153438187050e1a2ce434486d10ada056c01e8517094a18945f740e98a9a150407485690a160682074c54d0e061c1459c8689172e04041d888ed0e06140c17b89cc811312ac044891111760e742ad8541062610244824089895600142a682dd04c215042b185690ad6142c2538089034210141cd850b0a9a0de40d285990d0e03a44bd41a184522622044c50b0a0a0ec43128089089a00de1bc81a5006e1ec434381a10efd02264c480e50111158e2a682dd0e062ce439a856307360784064824d0f6e0ede37983b68ac715343818b39172e25e41b68702834b15bc1bc8037034a1ec228bc39b0b262362281c70d0da21c143448703167215040f3803d0ad913de1bb88ac8957316400244a58e061c1459c8689172e0f7a249c0e5049911362a6854117761c0c2b4850b080910b6256883c883712c404f89b4881b0e9c5fb4287850e1a1a202cc8711dd0ffe20183b687f3156c5d343ed86ca08421efc327096224b2002cba100090ede39a8b390ab62a4c54284430a721d2a1d7c7050d120e8647d84b111750c5e25688168337066c20d422f808e08ba113c009044d0bfe327860882ff144c0bf42af8a3e1012151c39d0afd00de2a183b6805700ac01b403385a200ca015c0f7005500562cd801484ef06f437542078c9e0f7a0f9c323040d077630f82fe812f0cf40ee405b873609da02ac37f0e89002e2a18566800b002c32782a30016001402a83d712ae22941ce805b132a142c48b831711e1016e60f855b037e038c2628513147a1bac26a8467085a0fe42b2835d045d01561eb8005094e145c02a81f3098a08ac5ea812b00b618941c6809683e70a8c00580e306460b9c15781f315bd0c5e2a18379083d0abe01586b68547002c327800b055e001415185410952129c48980650d1228f41eb81350ade23ba157c2a30a820014254800b1146307c071818d12f60d1437888ef09f61c4a151c00500160a8c1ce8517094e015406483170a2e0154064839d055e0e7428b855b11fa152c18287410da2164c0628905081223ea18bc873055f153433042a38a2e12b4253805501c60c8c41e8833073a03142a586c7050f1cd418242478a860de406140658a9a1ce434a87050886319454282b70ad2184c2fc815b01920192114cc87122103a61d484030ab62ce439a81e103be03240ad89d30e0217e450685028017263400288a10016152c25489891222156c20180e90a2e32ec1eb82290ac6321a114c967122223b409c8a7712f2131454540e98c9a321a005c301131a157425384a91312212c07184030742274c24e85c90a2e0eba002c0050c9e253c002864f0015028e1518662801726341eb80051142028c32680e90a161414005898881d315342a083a5050e159c0ad81610e062ce415b80c911da25e463d862512ce14ec11480e88017131465d812b045500161eb824700160e6c2a6800509be0aec2b58a5b0e061c1438680c916721a2436881df02b60abc2378609140a00f42fc861301d2232a15dc5430a82233a157c39b0a9a22143aa885b0a8218242b58a5b0e061c143868b390d121b440ef856f14de1674094804f0ae200b404985ae8017001400588fc848f253c002c00507ae08d62a082158a86) (ReplayFast.packedGroup 6 0xeec087836702e205dc15a8059188901be1ce813d00de024c47b41cf873a0c2a049c93d05a60b7c326809280df24f4169837716c231d45a3808f026a25c45f0806f0692260c35482ef0bce0c3c62a86b10c9a2c4209ec01d127a0b8c1698b61168e2f344b88be106922c2a037cc75027a111c0378b6116ee073c3158c80839f1b040da411d821e038c0b8817700b2047205ec545047502764ae893d12e2020c4c14093927a0cc4007834312e2260c17b85dc809f0de41ce806d127a0b740498983142a0d0c59b804f1341024e4f980bd069225c2036c2d305bd013e363851b0a620a1a003c2cd06f2154c1ce83c301021b1c36486cd053a1fb459c87350d42024c04e8a8503c231942218129009e000c2fe85fb054a0a9c2ec80070ce2198c1ed860b0b120bd40ff834904aa094c2e9806c8297151404f8a670d161acc336833d05de0c3c5b88496803b0e741d0864d127a23dc4ae8259059200740e785e702950e8649e83a111ed066e00883b503350f5e3bd852300f22d12051c0a3161d040625d8100829714ec4b8413f827e052c01243cf8976172a131c263188907c60f781f10d790e864ae86ad13250826104802484830904450438b8692217205ec36d01790e161cc82cd06860ef2040c39d0d0e1a2404089c486e712c45af8686865b0bbc1964363813e1cb4258419f8192067a0e7c545013e073c24b408385920cf4177808286b322ac32a8c3f110222844528c8310ce30f4447839d001d0b0e19e885e853b151453742898a8a1c4a142c67b0d050a0e13083b108e9099622c85c508a508de1ed86c68357146441d40d781ae2e8413281ab01ae00144ce897f02cb14242a583a30c32059429682368357035c5d0826503560e4c1448283050a044c1fc42859742035c13281ab05120a0c14283b30a120e4c4b5843706961b2436586a70d0a190c2f3840b09e224e40e983e5011e0a02142c0d713190a0e06b898d088a035c48b83ab12d50996327898c83570a245d080d7050606fc1d981ab042b0e3417b82850cb506ae06b821504ca1c1438686890da206ac21b896a8513035c002899c850b27fc2f0831505122dea141c91711e207de2a1810482cb11040b2840883d71b4421b41e784ce00920d5c44d11cd03be1a583750779035e077864f01de193464082831742035c0778541000a23b44c889350a921424258868b0d121a143828567095a212c2af80e30a12231c1ae838d03d6259c0ad8139069a06aa06bc0d70a8e03ba06bc00501de0a0c0fb80d70c9a150422586950d122e8465d81e711d90a0e35180ee83ef2e8408c40d797420692056c363070a035c0fb865900fe0d7c0568373058630e213ac3ed093109962a483ce84930b4c47d404180820922114c2b900c22de45e1420b84ce0a120e4c38b07f106761ce859282270bdc1d981bf1786098c1c48265041503be0e48229039209d4077819d02260a0c2a08509051e186432f4283833a03bc49941138a82142421987050d120a3c30c83df0a821424219870d0da20e7463e85410a1210cc38286890226232213ac0ef033a072400282830c8a09d414e83770a4a0a8a14ec92b053a2312141c933033909d6364868911ea12c449d41138ade04d45a740ef83920014077854104ea14241478619108e1504284828f0c320e7453485f9020a044c484876d1289044e2a08509022610ca13ac85318620e742a585410506141413a86c70d921b3c59c87350d121bdc324856b0bf2129c4c088f5172e15bc48d813501c62d9426c428388661c34368827593020a7447a40ef833a07242a0800504ea1424219870d0da20a0c0de8b49186203bc41e42838a8209d428484330e1a1b44077834f040e27cc46a427590a630c413a86c90d122d3c14188f484eb0d3c2ce88f4833b07240ce822988fe1c34368834f04e906760e48005033a0d64421850907421504219870d0da20e7411443a198620e841bc88d88743152c2a08509073a0d3c061435992de06761ce854b0a820d2c1ba8313086e19e406186c70d921b3c2fc85090a162ce435386b10dee214c2b584a7133223d41c9805306b2179c48d81ad00b60adc193819d01922d9451781dd03fa1a0c49d43598426038c38e8bb3148d07f61ba82d303fa2c541ac830e839300141d08ba100d6212c23f87030e6a11044bc8ba1000a072432083d688170ecc21c41c98a8200141d08ba100d614242a585690e061c1439a86890882212c47681c9026a102c5a78978881723b40d389668813186427743ff870e2cea1fcc2f70cb627fc18a85e116f50e861d0800517420fe432f899106e219144b343f99742001410983d78a82244408289908417082c57381f505862fea1d0c3d707420ca428485490a8215a438187350882084c4bc43d7800a264419483a1800a152c2a083b7020a24442a081050a1215a43818735088224242a085090ad21c14344810511760e8429e82e1166a24121dbcba11321066e0708a4f0219049606f80710241040606f8100820b0ea411c401b874a08e2002c01b114a0f5c092864f024a041400d819b10420c8c46183b7000a0fe40f488b487f315341cd8599004623743638625167215b40ad83f883370494327801b020a0494002803703d2150c191882911f20e7433b4105820a193c092cba100362632082c105024a001201bc3790a86)) (q (ReplayFast.packedGroup 6 0x1bdc038817f855e25a2097c3b9037e1bac035408b85ee2d4458440858a86105203bc07712c2193c1dc81bf01ae0594028806a80ef25541c683b9037e035c5a882c700ee25140b2808500d501de03b86cf0dee0ee4045806b087a0594193408b837e02162ae811480ef2cbc062892c80e3142c1f04061873610a2027c553074a09641bd84b10d0e2ce439a86bd150a0adc17682f305e2056c19a86130c9617f42fd829f040101160b98bb0801b148c0d94009801a00240cb402f80ee01c4012401d803a09ec00e8391008a02140df802f04c20b7423680e1076a1c5415c85cd0d0627fa017c0850652011465d804f003a01140428113011630c4326866f005e260c0cc889f060605fc58f8b0f0b062dac1118c730b8e088437380610e422c6c2dc8b21163a2a0c55a8acd09d61094200402f803a01144ff828b063200740278199008a0214089866f0c9a227c6188135005e04ba0bfc219136625344ac8379039d00be4ff828b051a0c0c1c8826b062a0bb417d868302fe00bc5b58c730b8e1b9c31a851f09a610745be899682ff08645be8958805f2c5c550802f160d04be4bb88e1051225f2042c01d025e0b840428653025f011465d812f04ea193448e801d008a013c0bf8977142a1a044c7417f930627640d6412f808a00744f98601003a0114045839105ee0c54027812f069e264a097c12f15a5022e0458992825f0e4450c408b859a2572022c045009e00740bf826105ba04bc4b2898b04ea23ac2a2827f049a25dc1a082ef054211b41da85f905721cec045898e854323ac4878bbf140909fe47580c901c2243c5df82b6825f25c40278275003a05fc13f82dd04c2066415081bf01c20ed42eb82b9011604bc08642a18d460dd44c1839d035a0a8213fc493003905fe4c9801d04ea05fc351872504fe013a150c91504fa22e20bfc17f0542013c00e839d04ea0b8a0bfc9930752013c00e817f05c71a8c13f417f803a013c4b886a306960dd42a9817e8543084c487427f933e25c447b827d8a8a0c4a027c01d04f60074376804e824f01e40934003800619d213dc0b70bea1a6213acc31003909b603a82b484bb0e344ed425b85fa050461c420184b20dec20d8363056e17a410080d301a2197211fc515030108ee308859c803b08ec00e81ff132508ee00e8045132508de22f8afa83ff0e1c13a85e4823f129c08f412385c6048a0e3c3b501c206fc2af843508be12dc13f813082d7147c0b7414b897e1484311409d82962c0a00ec09d003a1a7a077c26f0d7900760e38983068600744cf893d038e260c07788ab02d625c44aa8a15134227fc1c68553013a0ddc59b805b0d8e056c39a84430c2628b4379827a82d70cf419689a10a3605ac3268b830c7618cc2f685a682d70cf419689a10aa60ddc3fe8b3700b61b1c364816b0e6a0f6c358844304ba096c27d832481df154c0dd839d06ee06b45cb864d12aa1a5459c89710d8e0bbc077866304da0a845ed41c7813a00744cf818d1266247400e899f038e027449e8971069231dc47b837705ea154c1d8839d109a19e402d86c70bf2056c4e6872304d218dc1af821d167a01320e3c91d013a00744cf893d03fe24cc47b891d11560ec44b882d302720d2c0dd839d06ee0ef436386c91672071c542844b05da056c4d08a570c4a144c19d8bf113de0ce20ffc93311560e7449e837712e20d2c0ff82d3077907fe455834b003a267c1c98b03026a24f436486a70d6208ec326823f18a9027600e899f03fe08dc48e8c7711ee06e4153809c846f07fc4c1893d12ba09641bb81bb013a255411b80c483ff00744cf81ff053a247211fc5e703f907fe49e895d03fe0e6400e899f047e22ac13e8a4305eb1934138427d803a267c45586c906d224f41bb81ff04b21a9c5f0827c847f25741cc845f05ea1b1c59c82b70896032411f89a085eb03bc521895512e10a9e4ff82a581c6157c25b8be9002a2f220c6c0e1031a157c21a845f096e12840c48183179202c4385836f17360fcc218429d8766038c2af81e308be12dc250818903062f2405880150d310a1e1fb848284fb2c542c3827c842b117c10a427f8a7e13d45e441318abe06fc22f80e303c612dc29f81310e0109ee1b58210847f156c10ac5d50ab612dc11f8bc9002a103c10a427197060f4a12ac6c508560f220e3c6b10d12071c187831104f609c413f421581621b120a5c55b016a06f422f84b709a100761dc8469009e24f41bb825511ee12c434486c9073a00744c187ff0c9a052c65d8970829706e41bb81390295007649e825511ee0ee4234804f003a0e740df83b3001e08544b8401d927a23dc258868716720ee448e839b0842268400e8a05150a260c0ad862517de003c4b842558a8e0a1c4c18255123a0ee4234804f0de226841b8864512e10a1e12a82131239095649e8377077211a402782551306151c0d64255877211a40278547047724cc11d425384b203140338b14847724f44b8855306ee0d2c0bfc05b02b60eac0bf89a0841b0e4c10641ff859224f208ec09300ea0472027c04f133d066e16e8261033501be06f8024809f264c1ac806f009e07fc1a1834913060da44b8404f80de30c447b81e9123a1a8c02741ff986223dc1bc80f712ba0b340ff891d0d46084c19f8983039e26820ffc1b90ffa1a8c003401f8976007a09ec9b90127) (q (ReplayFast.packedGroup 6 0x236a160c2c1142a23a2160c7bd16721c0c2a1843d181a142c1578986857307fc49989d704ce23b44bc854314ae3034158c50b1311099e2a6803707360c9c1d788c883ff24cc14e826703fe246a133c54b1266275c14e8911117624241ce8345048e142c52b891281b30dfc4da8a66811b099c06c8463014e0232156c45f093503f64fe8050801703f400542a98a86150443142a7949a1c120f3c0d7000a22a203dc1e7146d015e02b807a85430dfc2a181ca825f0c5c0978812838f06340e3429d860607a4084c9d702110a1e22f80df01b602c4143802483ff059448441fb942a2242084c1fb030a00c40ab810903f61914450887303761d9c433810716a2001c4524125897604920fdc10916a2035a084c1ab02ae00c41c6864503fe0e94084818504820a7417b8b4f062a04d40fd88a113fe10ec2f3825310b10a761208185074a219c450837907861b1c12ecb390c5a225a084c3a5071a14240b1842112aa190c128869b0a861cfc08484df02fd07fe1c68211034a21cc0ff81090c8507fe2a4850903fe0e640428165115d07fe0b28906835709740d581ff04b90a2e1d2841e84ff2e4c04284f684bb25540ab803104fe01ac4c8891b04ba2674144819903761fd407b8b47000e23d2144c0d7115109760dd8399071a2d44321893b059209641bb80c50d8e1b2435e86a705da097213fc275075a001213ac9a5071a190c2f885ed0d6a0132136c54b1929090e2a6884b0c1a23b211ec0d7113905d6262855b080612ec03c845307ea05d423380db093908562ad82148447156c25b8c6a8423244416488fa83571bb40f94157826224fa0aac1810d0d04c64eb8130829f10b40d54131826200c40aa815707122d4410888fd029e148c617877b05f617041aa8bd70c69085e273895a82cf04d421d41558062059c47e81550423193c4a7416782ae051c0984157809204c20aac94f11aa041c41e413d8a9a2ce4540856d03c216ac3898167027904c6098893e813b0e4c04e413193ae2554098413d805a021a098c131111100be0178120826300c432280d711fa23542a1803702621424285894b14ae251a098c38d13fe2d44606894502130bdc10840558652253a018c055006209e44a740fd8dde326207cc4ad12d5015602a803104f2259a03ec867192e2202033caa3155e03e407e807d09662c8a02ac06700aa04f4024408b888225e202ac27900ce00c44aa8055064601ac11e810910960e9c2a189790c322c9c197850706022aa44c4405582120b1c045864d011214ec02a884a81170b1c084884b074e152c49a82591932325c64a808b0d0e141425384af12f21cd44c48441060a01aa084c279168e23b2045c3a705ee328463882ad0192184c10b86470e7a0aa2033c03101162c9445080d700ce23b2045c08b0062042459288a082130a9c06b40bd88822242045c955017a035c1d3854b000a150c4528817115212b464a808b065d02f601881c90179015612c85e700a902f605e8b51174224d205ec54b197602f464b8736817b157c0df84a3099214140ab84a7096632540844031817a24fc0188131017a193c0aa867d11b10556195833f06f225bc0aa896084430eec1b3810f07de31141364131817a04c410cc0d7111d074625084e108b504c60e8803101c612dc217829d06ba04c20e8c0310aba038c10a40bd817a00c40e883d70403035c44441d1854e00c20e4c1bf00a1044e16488c8817b00c41dc80bd16a2044c09e819781ae0612089c0bd027a30c40898b51031f035c433411386f22d4408980d7000a225c0aa88a8817b012405e417f864e110447a40bd8c9e02f41c6817f01ae001443381c900a62d842f3808f11020b04454832714521a920bfc2a50c8502f615381c507320ee406b8c1b048202f44524151867e038c2af810f02e205dc25b8bc901622fa41e7870a825f12b4452406782a2157c4ff86c308fa0f72018c067006207cc097817f106a051c5a88113170e20ec27c88370c9e10b403b417f80ce00c40978843028e044c0bf8379104505fe32781f3108e055622087410da20e12097c03103e6019c097893f028e2d44089851905760e744a286190c9e0cba097c12f02aa051446c415587220de42a182d10c9e05540e884af02fe25aa097c39903e6051c5a88113025e23c433383270c9e150403b412f86f2193c0e8820f147625fa018c031107a00c40338843168e208c1c6839907720b1c419825906f206e43278a4308761b1c09a85d10d7901de30c832e8063019c0188077127d00ee2a1803a80ef2d1c46a8543124600ee1ce864f0ced00c603380310c9e00ec62888d88077150c34789268063193c01d8b4700ee15044ff88f10c0e27b44df8aa90a4600c40ab4077919212442578667155223ba01dc2d107320ee42a181d106f210ec347820f026a1b3c54486f705f200ec0358549084e2e5428284a702ae24e201dca8905f20d9418c817b0a3606cc01d824280cf0ee4033888f102e22240c7818507320ee403b88a5000a0c5c2a0806b0a922e541bb82ff0117220430c8113112d01de1c6881716a2190c44085e704b20ac402a808f0d86219a033c3b9037e01dc1d9808b108620f417b838d0226193c32182c71066179c1bb80c500ce1e7a045c64f00ee035c045893f07320b442a5845f025e142404288d907262cc449380c50d9e) (ReplayFast.packedGroup 6 0x12a44c48175012226420aac13d04e6264209ec50702962622091c9350962263204dc0550a8600fc2a685690e0a1a243818b390536001c07b8049150a0adc04d87a505aa249204dc70316722a1438286890a860dfc1508a67013604a409141338a461362091cb390376029e1d481f1041502360be81b280ab001c476403f80222444003c133032200fc02a808d12461ecc1bc8543037603dc0cc808114de023c0918007127102360998191007e01540248505011a029c4ab84b10d0e2ce439a81810ada085c57740a78d5a020c4b5408d811a09cc4ad808312dd02362828507046a12dc046807907e211dc1568453014e00545b282e0811b020c4a8405591aa232406286c7167215b439a850503022bbc27388f4807f0644099850500aa023401f813d127601244938349044e213209ec049124e0de41cd854d0a0a141c49b80790692016c3d1815b058a059c0d9403f839a14140f7829b027a0554112803f02ea08ea01fc417007d08961cd8225133905564bf898102aa0f7a0f7c5430a9a01244b5829d12de15ac254817512d1073602481cd0a9a0d241bc81ee84770e6c4ca897b044b0b7c1628372839b0e6c4b5827f05bd023602a81910a9a04cc282804911922364478826f0a8215ac25488ef02ea23d41bb839b0a9a31f436383490e6a073402d4055844a06440998255011a08ec2a1829b096e1b5c09e80551301095611d8507011a141425b825500f20fc4156826508a617c42f682e305c109562a1829b027a01544bd423b809208d40ec896e846b141c0a58968844b04cc11281d911e90896283814b11dd07be02d84e7047507b636386c9027604dc59c86890ada07845378573010d015602a80250c260954577808f14ca1ce20e6c4e715dd05fe0bf8a3d1235064609980110092241447d88bb0322245c25886890d920d420c8c19102ff141c0e6413382fe08d40f7854d0ad21c1438686890da204cc426834900920892099c1ed026507be008824911f607bc48b42f18a86150445a42c18a2a05d20c8c1d9123505fe024817f0582150c46488d904de064429542e3898e01320c8c4a70a86012446c845f0a4601540c8830c85c3297c2038110858315342b481ed00920a7449341cd8296244a0bfc0111176150c0bf40d396721cd4048c4bd1509020e04183790a860e6c2a681bb018a0b2404086c70876073459c873503e204ec09b80910ada078432384e701a616bc5c740838376020c09ec3790aaa04f4363413f867a04fa155c3490f610a761cd80490e1a1b44521827f85a6249a137c70d0da20d42124c0111175084610888fc848f09bc1ad4225844a249a118c0c511f9048e25b812283db0e6c2a683750692030a0bfc24904fd04ce02488d88133023c313402596ee0ec40228024802309e40df8099002201ac28a84c502f60fec262851509961baa04ccc510266157c04c81e9168600c40bf81b9034e24e44ab829d12fd05fe0f480310abe2d0c19382b504f223b2099c55f002207a45a18031104606e4419883d053a211a08fc64308f610ba04cc45f0abe06fc29f805509921aec11881ed01320d742174099967e0d741b3864308fa1c9a03dcba1119901560a683f718c10046291801100aa24b40a8805500f6148c008809901bb2e844bc40998a4600440f489450d5a25fa008c011026501ee29181e902660c9a02ac05500f602645d0833f1261026604c8289067a037449d40998cfa0cfc462407b82a201542a582890746148c04c81b900f607a408f840d0e72191c3098b19076d047e19f80ef9742252a03dc54303720e8c2a5833d01ba020c2d5848f01de023c4a9856b01c201ec08f409980aa19f404c8ba1067e23a204cc05505120c7c33e833d03d2091c04c86c70e6a0cfc0bf42478cfa0cfc468405580aa0a6c01884410e821b441238555065224d2123c67d00aa0e7c14d803105de110439c8b4d03720dec155832911d9015622087410da20a242aa81e900a90896258896a839f0dd40e7414b8a4601e40a583f1097e09942f8848080a709641648375067a026436486a713d2014a077c39d06f206e438187050e1a1cd434486d115de07342ce8a43064203ba0d7c44111b504ce1d9822481bb152c64e839506ca05ec64f85430e26091c09a8505026603740d742b588822ccc2aa40dd80ea0372155c2c9039f0cf40e7422582f206d4112807505fa1a7214ec40d142d044e08988d4851307a40184049860601240fb418b86ee15342b48bcb03160ddc2a68569099a0c9a0f7c4b10d121c14155413d8a86041c1cd813d03de0f6a13fc54b073a09fa105ca85010e0ada0b8c81f073631f209fc16d00b5045e17b86e9027e04360e1820a80f704340bb817107c614d400880e1076a01d415a811700f507de08481f705720a2416d8184851307dc181810913e607dc181810904ba0b7413080c105720a740f3826710e5097612e82b903ee0c0c0848a59030909760fb8303021227cc15c8289053a07dc0f98645025e152415488730ad6097438142b981ae0a265a881f684eb21c4283886c801712bc00541f792aa0a740fb800501ae09d449982890cbe2854439427583ee035c1818109053a183c43988a511422204433839b00d907de0fb8933053a21cc13a88a904cf285444b41ff8b7e18d20fbc645071a24cc4eb81ff0572099c160897503ee)))) (q (q (ReplayFast.packedGroup 6 0x1760048c3100ea02b406b805d111101d606b88a080bb09040e78896803f09841268228802b042401888688013000c376800300ba124c00a8009003e037450a8122802b000c02e80b700290176001827b002a0174001406f942a25ca02ec4bb014a14a403c83910c8617bc05f814d028204440378407093e028422b40158012007c00a80c0805b0ea459c87350e66078463284f3033d005629180030722185c09385330a7226244c887cd142a1c0c4bc8a9309e61cca004c0030012007c05b800305ba039405280c10a86005403c84bb0242023c537868716721cd42b6815b06aa04442038a53093d005600182dd02390026001827b003e000c01684a707220e6c06083790a9a148c3218009058a10ec1e181350d8e136459c83cd00290026001802d094e024c2918009017e0504080400980060e443218523094e076c09384c9002a01bc0648075029a16a40d981550c26002431a805d180100b606080f70a9a150c2b587050d1215bc537802d0e062ce42b6812914b60de401f87b9010d024e1cd854d0182000c1c88643147a185c2f985ef026a050403c85a70ade10ec1e88687058a016459c831a803f024c488801f058a030400182dd01260e7421d813504f602bc25381ed0a5202fe1c8864309ba13641fa84c900de0052057c0c1003e0b1405f4093803e000c0878093023605dc05281b6803f000c05780b7015e039400f8003015e047607280a50a4609841c881550c8612240888127050a104430183ca815f000c13d80af0006047448840af81820de4001811d073a02bc0f786890d920f0c16688fc83df12ec03c85230a8629bc2b7808f026a048463084d907ea132403740af800604741ce80c10a861dec057854b038e15ac0f6c9170952244a0e3c00306f206e438187050e1a1a24368856f078204d4183815504ae1af20aac39109123182091c2c1132102be09189048127024c0578220824f136411784d480df029403740c180061bb40018c3111da071c45d8127000603042a0827b11e10306001839b0a9a0dd406088d5007e0a2c13d84a70a0a23c425488ef027e0e0447a413f86ea0a2c1cd80d30d8e0b341e140c18a9a0dd416e8261018223c40aa85690ad6141425384a901ca124c47783270b6a04fc47a41558e0605541b68326838f049c109833f064e0ad447a4127824e23640e38173142a0da419341c7800627cc1938a15075a23d205bc0b7096e071a093c003024622ea080c127020201620e3c2dd17fd05460a881c6839b0b2412941ab800a08f20cdc3b118f1003e1cd800e82cf157c0b3413d8abe04f204dc375013504be09783588323035c15440df81be088a0c0c1c1050505fe135800282fb066415c4109860604220bac30303ed05ce18181aa82630c0c09840a5814a098a06bc19901ad05c60df849482cf14341ee41558c9e133209ec1bf0d75048e0cd803081d722ec41584af04d9000e075848d000503ae0018049070e194c59d8c570c7a2ba4562822d048a1b6a06dc54d054e15a2025c54b0095030e17582bc81370e5c1df400398a2000a02ac39b06ee031420f80d30d8d012e1ce80c28007015402580030192004406d809b01ca24442a6894f074a078434a86890245036e02a804b0006004449a89110a9a076406d89911096090c64b894f0a0e03c4075898902221b4a089c4b7050d036e06f80db096e044408941338a82135a02ac8ed009704cc02a804b0a9a000c064839b03c22ce436383790786041c62d4133802223ec02a804b0a8600441ce86771055015602580030192015409980e50a9a0e6c0f0869516721b1c09e854314b620bc344856f026a150c537850509b2130c49c846b195504f634484b1018a255a099c54d01920e6c0f086950d12150c52d856f026a129c089c287099204ca02ac01111f60044001804b00aa039411886c90d1212c448b408382e6096a02ac04b00060044072821111f6150c008839d148610ec36781350dee152c0bf85688097000c0648049009609242a6839b03c22ce43638055103622fc1ba82d9078501560118170809709242a6800301920e6c0f08b390d8e012446c83750786039408940038022000c02a80830096026e49a89110a9a212c1808c9481231ce434a8705012215a2025c055126a117c041854300aa000c09e854d1096321464a8687094e12bc59c8989009601ac31689790dba026c138413d80aa0044488408391da015602a8083002200ec08388fa810704f402a80031066012442182d3073615341bc854303722f2c21d83c3010607b209ec011000620aa02ac011027a015445d88c906ee0b5c14888f0827b232402a824900461b1c59c856d0d9e1bdc39a8aef18ca17e409e852b0a46129c2578b6514aa23ba09ec00309ce0764035409b8c720aba02ac003104500fe52d8c4d053e11ba003c2f30405000e003803f0a9a026c00188ed126a253c4c68543074a12c4343868916721cd438281df0ad215ac28284a9131205d425e89908007001c001813d03b22642001c469013600fc00380f700aa05542a685430ad21c1434480490f4a249448f862716520e9401687af04a203440014155807e01542a685430ad21c1434482a1026a299c047809b096e1a64099801596ca0054380409b807e153400380550a86026c282893502aa263425886870d122ce439a87050ad6) (q (ReplayFast.packedGroup 6 0x392017c00b0142246c01e800d012623f41d389170a820cbc30c890908fe1c343688703167200bc1b480cb120a069c04040cb807a000c47e814707062414228806386ea083a006c82b0017002c098817300c605d401e8133142a0034024838917f225fa031c00b007a05cc50a8847006b0bdc0ba8049071230ba006cb510091002e01e800d0196018c01a81f30006248c444854d12b6117c52b80fb12a22354285800a806b055c01e80350a862354052888907562e844a74035875200f411c8035111103961c982e703a9033e01e859680c7039400680cb0f3a1a6c39f803d01ea150c06785a90c2631942fc8b390e06040428280ff098a00f42d4861300c6014421f848b13c1040601e852b094e12bc22f80fb11ea23bc288806281cb0034065879d0d361cfc01e8c650bf2033459c8703096a03945a8810081cb142407284b311450406065879d007a2ce438184b50d8e2e8416382e715ae147c4c48023126d03d6065879d0d361cfc01e8c650bf2033c2d48613001a250c16784a7095e033407284a70a0a03fc031c55b00a2186c03181c301e903fe5d0806a81f709dc17240e58a0a1424451845f07e22e6426a85330345033601e80348197210c00680cb007a07cc00188531066117c1bd80cd04ee2e1a066c03d08be205c6438277109e208c285813901b5032e006803d01962e1c052881707560402065c03d020a205c01acb5100050036072810712ae055c050803d034e003417288d0801b00f423f870316722a140a783a90a821654394832f0b76184c06b861509d222240dd803d0a82153423f870301a62fb422e8b39150a05a40ab817f006a2e8400640358196033401e847f0e0a15041d4854d03760dd45c9804b0ae603ec07f8a110e36173c2ed825f07d2081433183070069003601e847f0e062ce4542815b0e0a1a240ab80af0292148c31a8c6109fa0032083c0a10f3a2ce438180cf007a04cc06b85a9133a22943098619096a000c4bf89950a46300c33240e5907a0394080cba110950396428803d0142214c2a0813f1085038e06b881681c30c9c423897913aa25fa06fc03d064e2424423810712f103761c4810d022e0bdc60286e90411030601e83ab117502fe01e80b3828a000a052c03d014902c646a89d512ad02be466837d0d2502b640b82d71101014e01e8052814b2cc400140a1807a00141918002811300f4001887b192e2182040c03d11e2208c46a8133117501fe01e8b63002900f63278ba1007a01fa027c25d101500f63268ba1007a2f14044403d974200f4181826b041a028402782eb0ab100f65d080810142326434686ab012a193431d85e7007902865d0804f0d5d027e3448626812712b448b408586ea0d2416c83bc809f013c3268bd2809f013c0428197010f12dc22f80df0ab617540588b9b07ce17da042c04f03b2013c28d864d0c7613141608c10809f0464326804f1842151c040808502ea021c0c28a5d0d0e2ce40cb804f012625240a881a48127151c04281750102021c0c28a5d0d0e2ce40cb804f0896054448840858c9a021465d80878c9e259a042c5470102013c326852303d20694042814b04e2193c2a1898912f20ea4283862d02da186434a83d50d12130c3af8b28810b193c326804f178a18ec31f835d06c207a40d285e70112148c2a380810a9226341d484b1013e1a1c3468b390d56039431681df12f2056c57286370b5a0afc16282808103193c476404f9742193c02781090a8e1934450896711da253c06b854318162444152863a809f193c2a388ed129e02044bc832b122201fc0dc87e10c9a2f1431f8271126a0d74027898c8103151c47681b9129e19341cf8081122218b434a8cbb178a259c5fb8934810319341dd835d0c7d01fe4aa896680f331dc06b406d82a2005202fc01501c607a41dd82a5046e0d7408f40598a1215242b4870d0da214bc0828437116101561a5804a80a731dc00a403f8032005600a80d70012079c13383ff0012035c450800901ae229401f800902ea035c4478009000a035c45483750a8200541d4854d01ae002402981c518620164069861d00a901661ba80150d8e0aaa02aca1501a6062c20240538012035c029805910cd014e00a8a1501ae00242498896807f01b400a83a90012035c45088a50012079c0ba801501ae15040298055043222041ba80b300be029401f828b0952034c03f88a30d8e1f0c092406d8012064400a80d703ce2284036820100aa2202036c00901ae219c0c888a500a60de4004801501ae00fc1458081094e12a428281cb114604d405f40538012080200fc17502ae015443b40158012035c43983290012035c43981e90012035c00a80530012035c00f8872805f035c439401f805e002406b88a10012007c0c780d7114a016600480d711020e74036401f85ba0ed407081bf0012001400f8434805f035c00480151142002406b802f00b20904444402f8012035c450802f058a016600480d706ea219c0dc81910a96079c014839d01c6157c25383c3010a1b1c39a8aef00b21922017c0d70012079c45080090322152406b8009056a01e445284a7014a038c2548897005e228a03cc37500eb15ac38686d106920a8a02cc5f903a100be1d981e30312060c02c802e80bb0ad442f4053801230c403a80ad000a035c5b0808f00ba221c43f80531129) (ReplayFast.packedGroup 6 0xce0fd886a803f1a4400340178032007c052801700ca00cc1ce8007007a000c127809300ce15045a3890280cf001c01e8003049e002c1978619028e23fa032c0330772002c003803d0006093c07b82b5002e037a031c03d121626ec02acb8b08fd00ce0528007007a000c12780550126005c01940558a821404485403380161524003803d0006093c2b587030e6a2d744dd401f814a006400b800b007a285400f854112fd00c601e86c70d9e034c387401f801600f450a865f01ee0ea400f402f800e00f42378a5b005217e40648672802f001c01e800303ca005a016c44f175900660298018805700f400a80090a0a141c0b788a2804b0dd443b4019902e001c01e80030032093c00581e5028e209450a8017107d007e01e8003071e139405484490a4605240528007010600942d18613011a0cbc0398c1e80330c0c003803d00060e3c0f28b510292139429184490c8631840548bd10bde064c14687090992131c02685bf0b46087c5614017849609841c781bd076206045c28bc30b460acc10d80f1089d004628f81fe801b0dd402a400b807a000c00481f2800f2e84006801101ae002c0038031037e00f402880170a5e235200bc03d129623441ce801e801b0044003802f01ae163c0df800d00d61424018803d06e2005c0058b3102ce00ac17384a70a561c34368843712820ecc0314017800e004406b858f005e002c01881bf007a20e421b86cf0dee003400b88528023004413c8006802300640058007005a00cc5a8803d002221d442d803b110500ce00582bb01ee152c0058007006200f40a7856b0e0a1a2405880ae805b002c003803d00be20f200cc00b000e02fc444400b9742001c00c80f70016035c01881bf007a00cc028806b0a5e035c01e802d00e223b44778b51055a11dc06a88c8805b1c1438686890da229740164033800e002c06b803d0066006407b81bf00a2005c03540338016035c003801901ee00c40df87030e1a1cd4368843700a201ac284803d01ee06fc028806b01160ecc205803305ce018e22f855f01ee06fc1c981670a1a190c23e813d03a6078c267806680b3295c47240198016035c0038031037e00642c7832900b201444294059807a14bc41140198016035c1d38007006206fc01e80190a8614bc18980511321006600c80070016035c1d38031007a208c2c285f90f421d04368802d886e23b200cc00b01ae001c0df801900f6001c00580d7003200c4284803d02ce129c295870d03d6212a005c00704f2016403280910016117c01e80070062018c364868905a2152c01683a710ce150c33b8a870c4e129c257808f08ee12142fa887c80170164032800a81232284032c059005a019203fc179066d019606680f7007a000c0f983a70a96001c018806500c60ad436386cf0e6a1bdc323847f096a184c01e800312fe26541d981790c6e148c3324065800e00c401e88ed034e263202cc059000e00f402f881680b300f4004800303e6001c018884b056a27e4423402d800e0c2402c8007005a03dc0df806500f70144172406580b2001c05f802d006200f40328375041e1b3c37b84b511460e4c1574065817e228202cc007005a02fc005c0f70a96001c01888a1025e002c01fc541114900b6003802d005f00f401f402d800e00b40528816805b00f405980e2803f150c189401787d6129c0b3400b807a0e6426d4007800e00f400580090212241400b801f000e00f4016819d0d921a2452e88ba805b002c01e8015000e005c043802d0a862e84458402d802e007c0038ba1007a01644864017801600f40048109000e241400f8007007a002c016819d0d921ac4353802d069600f400a80170bce02d40e9827b026a07f447d402d80fe244200fc007001600f40048872800f001c0ab854d007a007c0168543006e14bc52e86890e0a15ac03280ee805b002c003801f02ae00f400a8087005a23441d5807a805b00f40058015010e007c003807f12b6055c01e83ab129d007e003800b007a0024444401b810e2192003c00b000e007c00d803d002a024401e8037076d007e00d803d002a002404888a88037150c01e801b0012042400a827b005a007c5d0888a805b00f400a84b70a8600bc344801b0012189c0478477005a141c451402d8a8600f400d8a1509be15342138703005a225a003c0070016032c005803d002a021c47a40cb807a0024084809d11b22e84062c3ab11d9027601e800910cd024602882150382044a003c00b013a00f400481090122031400a80b5037a1a6402885e712de2cc41d2854d037600f41ba819d06961b2402d867913861fd449d815f02ba17f42fd80d1039a001c5a640c5807a00240848015075606a459c86c7018a2cc44934091807a005405a807f0012024425b8a150a9a00f423b81bd00a22cc4120888f074a0dd41e1865f005a1b1a04ec03d037a005404e805100fe264204ec09d007a005405a854d020a06a40b180cf0a1214b434b89cf094e19a42fc84ed07fa074c24f81430225027601e807f00122282048c03d002a002404e88a8810300f4435852f120101de01e88b5115e12b403b402f8a9a00f4048400d80a20282005c00b001a00f447e802f08be152c04088bb0a862d4447d82cb04b23254075809501b2129c2e189128103002c00688fd005e0e4c59888fb05960abc5d08913095e))) (q (ReplayFast.packedGroup 6 0x540048543001a017c28380811132034c0b5802f8d0e026200fc08711390046002837d0a86003401e8011003e0e74189802f015a00c421d84fb00d500c626f839d0a86152c003803d015a10ec1e18a87026a1b1c09780d30bfe07a413a402f800a004400f8543007a0e74189837d0a962d440978074805302b421d401f8022001c1d8800d0a0a005c00f806b006206aa00fc509114100460028543000e0ec4006803d0006002c1c882610a0e007c5a8864303ca17bc0fa8c0300221a0c60f821d005e01fc489401f807a000c00585070722190c0f285ef03ea300c0088988800b003400b8007007a00140048015003e00941ba801b0a1610dc1a586c7008a00a42398a57116500a601e8017002a001c0c688b6804b00a4474401f801a142400f4005800e0ec40068505002e0094005806b000a00c631284c5147a295c26a812b008e0ce45f881590a6e19ac0964029800a21842858058804b003400b850910ce00342838017007a000c1c8864303ca17bc0fa8c03002223ba006cba1004a150c2a5803d0ad21c143448b29026a297438686d10e061cd4018800d001200a42208555147a2272014c03d0012225a012c0290062003401f803d008205940128043807a0054003801702a222da020c03d002a005c0038151115d00a600680f7005215340dd8007053600f42a1837d01b615a409d81370e061c14021809e805300340038c59001a00c4025803d002a0ea42a68009002e0134010804106ea00a44e180c904e5008602688df004223a2026c3710756236a025c03d0012005c42f803d0012005c50a802510c900c601e80070536003407b854b006206e42a1837d0ad21c0c38286890c4e2ca409d81370086297401e800900be21ca021cb39014d00fe01e8009002e017c42b4031974200f40068015000e063401e800d002a00fc018801700820dd421b834b0d8e010c022c73515de184c6018007007a00542a586790bf209a41ce83b11386016c064815b0e3e08740268b3d06be2732021c087116d010601e8015002e021c474403f807a003400a8007031a00fc00b88ba807f00f40188017018900c600f800c804b00f40438014803f005c04e4019802e00a4151400d974200642a58017007a007c00685430ad21c0c382870d0e6a1a243688a5d004a325c0d380310112155443c4031807a07cc2208b511125009640785551019003600c801f001a0094193803100d6001428980fc806300f41b8854b002e00f442f82b50111003600b803d170e2014006881e804b07cc0128b51002e00f406b805d00a9009600b880516a2035a00fc03d0006002c00f8025084e069c381873508822d444bf4025803e002c01e8003002e2d44333852b0e061c1439a86890882038200fc03d00060e44005854b002e2e1c2b487030e0a1c3439a86890da2110440e884506fa2ca41ce828f078604d43098b510a46190c16284d90c6a17bc0e384c70b7d00665d080190a96005c01e8025003e150c2b487050d12297403e85430a9600f42b487050d122ca43138a5d0e1a1b4437b837d0372201c407839d040e290c1838246803f006401880170a9600f401f806b1946007c1ba839d00820d2c2c988bb00b61b3c0ad86f7045601c44774041802e219a01fc007003e07a400b80c110cd009600c803d16a2035c01280e3034e2292012c01701ae064401288608063005c5c38025103d006600c803d0006150c00584270e0a1a245a88b29026a0e442b086430a46079463085ef09b207d426386350d0600442e384fd183e13045bf80c68033001c01e800316ba00f40018b51003200f400b801f073a199c295870d0da20212016c613043a0d5c3214019807a000c2a58017000e2e1c40f8b5106ea0e741478a691726184c2fc82c5003100a61a582c2804f00f415a8326804b0dd400b803d00960d2c1c5401f802e23b200cc19b043a0ec401e8003008a0e441308027170a1a0c14b80410529005e00b8079002e035c5b080ab07262ecc59e850d003205f4003803d08be168407d853302ca190c2f6847d053201340ee89608033005c06b8c77002e035c0de8051000e00f400c82e50a92005c1a583750cf217e406b826907262cf428684370d9e1bdc1f584a70d8e1cd4624861303ae2ecc05580ed05320abc24f804d09e600b200ccba10032007c07b8017007a009417283710cbd00961c984c5002e035c1198b60803f0e4c00b80d7167a14340038bb316c202ac32185ed08fa07d460181028033014c4254017804a007c032801702ea006407b803d111e225c22f82b501f5009600c80f7003e2d44032839d0726005c0ba803d015a009401484af055e228a012ca43004a0f0a014c007003e0e4c32185ed167a07d4601804d043a143400c80f716a201941ce83b90a9600f436386cf0e6a1bdc324852b0bf214140218143006200a45b082e5015602ec0c3841309fd00c607380c2805300c426f803d0d9e1bdc2958393002e007c1578274803f006407b80a105ca019400b8175007a04bc00f80290a82223415a889280530e7401e832f0c32225a00fc017003203dc097806502ea007c056888f007e00a200fc01f002e006407b812f01420b94032839d02ea001c01e8067015a223c1ba802907861504018886e80cf2d841d881810172086c5188a0b10e5019600b80e880ab00f405e80551135) (q (ReplayFast.packedGroup 6 0x2c00480290006007c007800700020034002801b06e210640184005805e002c0028375001200a4001801f003606b2000c00b000a0dd4001801f001200a401b864d000206b40174001801200a4001801f001600dc3268000801f002c0028003003e00240148011001e00ba008c00b0006007c0048029007e0b44021400f803600061b880010061002e01c800a8013000c00f80090062005c00680370c9a11043a086d1002a00dc3268003003e001400c85550015002600b800d006e156c0048023001a006400580370c9a000c00f83a3000a314416b833d0042009c37089f5072204540074009800200bc00680370c9a000c00f83a300120d4c0098005078608fc3634009805e003401b8041037600dc3268003003e0e8c00c800b05de0dd45d2809a8007005c0068015000a000c017801b0072002c1ba802500620024003801d18a200841cd801106921b845a8800e804b0f1400ec0390016006c00a8005000600bc1cd8029002e0eac035834b13ea00740d08020803b09f4028801c802b005c009c03b0019000e00189f90051000e009821300060032009c213001a0ecc00d803900160c240028c5106ea0e74014834b0b261b1c364873503d2001c00a800105ca153c33c8c490c26004c19982ed05d22894051401384260c2400280390016314401481e906960034002801500520ba40098a1c80470ee4020400380420064005813901ee06641a68069007900060008c750005000600185130aba054c0a181f900021dd2001c0450076000c0e4801d0059000e02280370c9a008c2348003004a328c01580f30066001401a827d004100ce01d8044805700840228037004a1574011864d08d2000c59f839504fa0102012cca3008a00dc3268653007200cc012802308d2000c02281e9005600d42ef4045802e0112021c0170019006e00b801a8073005c00c800c804705ec28d8c9f036a06c401c8170803b00744788c8300450076021839d001e000c023800d004630f40058bc51272025416b801c808f011c28e8022808f0c7401140438ca2008a00ec379078d003e61d8022801b0034328801d001a003c636882a803b1474006400f801e00340238657102d003e0068651001a010c007884710960cf4196801c801f0124411884b008e205c0218bc504e220cc00788508093011c6288816808f010c5d0884b06960dd4022885300c2011c1c88c5a808f2e844258043118e0eaa022c5770019010e0058c3d001901063288653000900fe0b08096807b2ac45388a3f165900ee3298036803b143c429401b8c9a00dc00640138026015a005c00b00360654482401b80161944005801b0aee25ba00dc01d10862e844b3801b11b2002c01e8949111e00ec211896b13aa1a3433f803f124e12e41498968807f30fc005403d9742259c00e88430036236434a868913aa25ac00584230a3a002a01dc5270015000e0018358806f000c525403580061c92019c00312bd00c600189a0805f000c48e402d8006262a015c00312c900a600188aa804f000c49e40258006235a011c003133d008600188f6803f000c4c1401b8036320200ec003185225c200dc0030ca225c200cc0030215005e001801c802b000c4d340118006292c32683d90d8e008c49e400d80062152005c00312e100262a88460800f000c4ae40059326000e00381e9000a000c024801116a200f4001804902ea001c16d8009001a150c0058015002e024c06f861905fd005e01e800302ea00244154015800605d4005803d0012012400382db00c6209a008c03d000605d40048049000e0b6c0058a15001a037a002c00302ea002c01e80090092001c16d8017002222c440c800516a20e7417880768023000c01e817500162854193800d806a000a002c18101b9000e0018007000a00f40364005974200140088905001a00f4002803712cd0046002803d000600244474003974200340028003002a086400c803b12cd000e006801b0016152401e80030a8600145a880f90ad61c0c39a80110882258200dc005108500665a88926802b001401e804f108200dc1448824802300f40018007002a26bc00840158722001c1d8873504c200f4221802d173900460028904801b001400b88d8800b2e84006803d000a004400a8019003e00c400680050022006400f803d002a002400b801b010e005c01e80210085007e01e8009002e142415a802b10bd0066003803d0022005405b8009000a003400b801f0032021c2a1803d001222744ba83471261006601e80090a12017c0194011800a003401e8011073a009401381f300d600642a18313147a04d4014401980220014006802506ea0064363873515de184c00b802700d61414262812b0db1009e012803d0a120ad444b4025807a000c00582b5004e2d4401281a712fd009601e82b5108d0046002800d0022009403581ab14ae0ac44504025800e00f428481e90065004600680050022001c01e800300162d440f4803d004a069c0378062804b211450a88268023005c40f8011003f218428480248023005c01e8003001606bc39f8b510dee11fc4734005801a00f40028011002a007c018802b8a8600f41ce83130012017c4398543007a0e7418980d3005e00aa018c0870a8600f41ce8313001222a200fc03d00220054002801f0a5e021c4c8401f807a0054004801f007a) (ReplayFast.packedGroup 1 0xa000400380028003147400040078aae0002002c6510001000e2bd8001802a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22574 : (runProg 6 (evenMask 217) (s22574,get4 s22574 0) p22574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  intro h16 h20 h56 h63 h80 h92 h103 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u126 (R u124 (R u106 Z2984 106) 124) 126)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s22574 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4695 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z900,(R (R Z6330 u16 16) u80 80),Z900,Z900⟩,Z1789,(R u103 Z2829 103)⟩,⟨⟨(R Z191 u84 84),(R (R Z4962 u56 56) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1118,Z6817,Z1118,Z1118⟩,(R Z1971 u110 110),Z3427⟩,⟨⟨Z360,Z5236,Z360,Z360⟩,⟨Z1304,(R (R Z7467 u16 16) u80 80),Z1304,Z1304⟩,Z2240,Z3756⟩,⟨⟨Z548,(R (R Z5694 u56 56) u120 120),Z548,Z548⟩,(R u93 Z1527 93),(R u49 Z2490 49),Z4171⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z983 u84 84),Z6426,(R Z983 u84 84),(R Z983 u84 84)⟩,Z1825,(R u124 Z3033 124)⟩,⟨⟨Z270,(R (R Z5008 u56 56) u120 120),Z270,Z270⟩,⟨Z1160,(R Z6960 u92 92),Z1160,Z1160⟩,(R u103 Z2027 103),Z3512⟩,⟨⟨Z402,Z5426,Z402,Z402⟩,⟨Z1364,(R Z7641 u92 92),Z1364,Z1364⟩,(R u106 Z2283 106),Z3842⟩,⟨⟨Z575,(R (R Z5853 u56 56) u120 120),Z575,Z575⟩,(R u29 Z1565 29),(R u113 Z2519 113),Z4316⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1001 20),Z6546,(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1854,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨Z295,Z5091,Z295,Z295⟩,⟨Z1199,(R (R Z7404 u16 16) u80 80),Z1199,Z1199⟩,(R Z2082 u120 120),Z3594⟩,⟨⟨(R u106 Z489 106),Z5521,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1416,(R u45 Z2331 45),Z3886⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6014,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R Z1629 u16 16),(R u113 Z2602 113),Z4423⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4910,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z6654,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z1905 109),Z3321⟩,⟨⟨Z334,Z5133,Z334,Z334⟩,⟨Z1241,(R (R (R Z7436 u16 16) u80 80) u92 92),Z1241,Z1241⟩,Z2192,Z3656⟩,⟨⟨Z518,(R (R Z5594 u56 56) u120 120),Z518,Z518⟩,(R u93 Z1486 93),Z2435,Z4079⟩,⟨⟨(R Z748 u16 16),(R (R Z6110 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2714 113),(R (R Z4537 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z6350,Z926,Z926⟩,Z1799,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z221 65),(R (R Z4975 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1128,(R Z6829 u92 92),Z1128,Z1128⟩,(R u103 Z2009 103),Z3452⟩,⟨⟨Z372,(R (R Z5254 u56 56) u120 120),Z372,Z372⟩,⟨Z1316,Z7500,Z1316,Z1316⟩,Z2249,Z3762⟩,⟨⟨Z555,(R (R Z5713 u56 56) u120 120),Z555,Z555⟩,(R u93 Z1531 93),(R u49 Z2505 49),Z4194⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z988,Z6462,Z988,Z988⟩,Z1830,(R u124 Z3083 124)⟩,⟨⟨Z281,(R (R Z5043 u56 56) u120 120),Z281,Z281⟩,⟨Z1169,(R (R Z7074 u16 16) u80 80),Z1169,Z1169⟩,Z2041,Z3530⟩,⟨⟨(R u1 Z408 1),Z5443,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,(R Z7699 u92 92),Z1381,Z1381⟩,(R u124 Z2288 124),Z3856⟩,⟨⟨(R Z586 u16 16),Z5966,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u63 (R u29 Z1569 29) 63),(R u49 Z2530 49),Z4327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4850,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1005 20),Z6566,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1861,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z300,(R (R Z5098 u56 56) u120 120),Z300,Z300⟩,⟨Z1203,(R (R (R Z7412 u16 16) u80 80) u92 92),Z1203,Z1203⟩,(R u109 (R u106 Z2116 106) 109),Z3615⟩,⟨⟨(R u106 Z498 106),Z5533,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u20 Z1424 20),(R u45 Z2383 45),Z4008⟩,⟨⟨(R Z693 u16 16),Z6030,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1641,(R u113 Z2612 113),(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4924,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1083 93),Z6741,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1924,Z3333⟩,⟨⟨(R u103 Z341 103),Z5142,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R (R Z7443 u16 16) u80 80) u92 92),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,Z2205,Z3690⟩,⟨⟨Z525,(R (R Z5613 u56 56) u120 120),Z525,Z525⟩,(R u93 Z1491 93),(R Z2458 u16 16),(R (R Z4106 u56 56) u120 120)⟩,⟨⟨(R Z774 u80 80),Z6146,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1731,Z2753,(R (R Z4574 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z932 u84 84),Z6366,(R Z932 u84 84),(R Z932 u84 84)⟩,(R u103 Z1810 103),(R (R (R Z2972 u42 42) u60 60) u62 62)⟩,⟨⟨Z255,Z4991,Z255,Z255⟩,⟨Z1140,(R (R Z6886 u16 16) u80 80),Z1140,Z1140⟩,(R u103 Z2015 103),Z3458⟩,⟨⟨Z385,(R (R Z5264 u56 56) u120 120),Z385,Z385⟩,⟨Z1330,Z7572,Z1330,Z1330⟩,(R u106 Z2270 106),Z3767⟩,⟨⟨Z559,(R (R Z5739 u56 56) u120 120),Z559,Z559⟩,(R u126 (R u93 Z1535 93) 126),(R u113 Z2510 113),Z4212⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4804,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z993 20),(R Z6494 u92 92),(R u20 Z993 20),(R u20 Z993 20)⟩,Z1834,(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩,⟨⟨Z286,Z5062,Z286,Z286⟩,⟨Z1182,(R (R (R Z7191 u16 16) u80 80) u92 92),Z1182,Z1182⟩,(R (R Z2053 u39 39) u56 56),Z3564⟩,⟨⟨(R u65 Z447 65),Z5458,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1407 u92 92),(R (R u45 Z2312 45) u61 61),Z3868⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5982,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R u93 Z1590 93),(R u113 Z2552 113),Z4336⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4872 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1009 20),Z6602,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1865,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨Z314,Z5109,Z314,Z314⟩,⟨Z1209,(R (R Z7422 u16 16) u80 80),Z1209,Z1209⟩,(R u106 Z2171 106),Z3619⟩,⟨⟨Z502,(R (R Z5547 u56 56) u120 120),Z502,Z502⟩,(R u29 Z1468 29),(R u45 Z2395 45),Z4052⟩,⟨⟨Z714,Z6054,Z714,Z714⟩,(R Z1656 u80 80),(R u113 Z2617 113),Z4495⟩⟩,⟨⟨⟨Z174,Z4931,Z174,Z174⟩,⟨Z1101,(R (R (R Z6782 u16 16) u80 80) u92 92),Z1101,Z1101⟩,Z1940,Z3351⟩,⟨⟨(R u103 Z345 103),(R (R Z5161 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1260 29),(R (R Z7448 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2215,Z3724⟩,⟨⟨Z539,(R (R Z5643 u56 56) u120 120),Z539,Z539⟩,(R (R u93 Z1499 93) u125 125),Z2466,Z4124⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6298 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u106 Z1749 106),(R u126 Z2777 126),(R (R Z4607 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4751,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z941 20),Z6402,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1819,(R u63 Z3018 63)⟩,⟨⟨Z263,Z5002,Z263,Z263⟩,⟨Z1146,(R (R Z6934 u16 16) u80 80),Z1146,Z1146⟩,(R u103 Z2023 103),Z3464⟩,⟨⟨Z395,Z5298,Z395,Z395⟩,⟨(R (R Z1357 u92 92) u122 122),(R Z7587 u92 92),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,Z2277,Z3818⟩,⟨⟨Z565,(R (R Z5775 u56 56) u120 120),Z565,Z565⟩,(R u29 Z1555 29),(R u113 Z2514 113),(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4815,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z997 20),(R Z6518 u92 92),(R u20 Z997 20),(R u20 Z997 20)⟩,Z1848,(R u126 Z3199 126)⟩,⟨⟨Z290,Z5068,Z290,Z290⟩,⟨Z1195,(R (R Z7398 u16 16) u80 80),Z1195,Z1195⟩,(R u103 Z2061 103),Z3575⟩,⟨⟨Z471,(R (R Z5477 u56 56) u120 120),Z471,Z471⟩,(R Z1411 u92 92),(R u109 Z2322 109),Z3882⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5998,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1606,Z2575,(R (R Z4405 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4906,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),Z6622,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1870,Z3317⟩,⟨⟨Z329,(R (R Z5123 u56 56) u120 120),Z329,Z329⟩,⟨(R u20 Z1218 20),(R (R Z7428 u16 16) u80 80),(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3637⟩,⟨⟨Z506,Z5572,Z506,Z506⟩,(R u29 Z1477 29),(R u109 Z2412 109),Z4072⟩,⟨⟨(R Z722 u110 110),Z6070,(R Z722 u110 110),(R Z722 u110 110)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2677 u84 84) u120 120),Z4518⟩⟩,⟨⟨⟨Z185,Z4954,Z185,Z185⟩,⟨Z1111,Z6806,Z1111,Z1111⟩,Z1956,Z3375⟩,⟨⟨Z354,Z5213,Z354,Z354⟩,⟨(R u93 Z1286 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2236,Z3735⟩,⟨⟨Z544,(R (R Z5659 u56 56) u120 120),Z544,Z544⟩,(R u29 Z1503 29),(R (R Z2483 u80 80) u110 110),Z4148⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6314 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u106 Z1758 106),Z2787,(R (R Z4679 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4696 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z901,(R (R Z6334 u16 16) u80 80),Z901,Z901⟩,(R u103 Z1796 103),(R u103 Z2832 103)⟩,⟨⟨(R Z192 u84 84),Z4968,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1119,(R Z6818 u92 92),Z1119,Z1119⟩,(R Z1972 u110 110),Z3430⟩,⟨⟨Z363,Z5238,Z363,Z363⟩,⟨Z1307,(R (R (R Z7471 u16 16) u80 80) u122 122),Z1307,Z1307⟩,Z2241,Z3758⟩,⟨⟨Z550,(R (R Z5698 u56 56) u120 120),Z550,Z550⟩,(R u93 Z1528 93),(R u49 Z2492 49),(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4764 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z984 u84 84),Z6430,(R Z984 u84 84),(R Z984 u84 84)⟩,Z1827,(R u124 Z3034 124)⟩,⟨⟨Z275,(R (R Z5017 u56 56) u120 120),Z275,Z275⟩,⟨Z1161,Z6975,Z1161,Z1161⟩,(R u103 Z2028 103),Z3519⟩,⟨⟨(R Z403 u80 80),(R (R Z5427 u56 56) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1370,Z7660,Z1370,Z1370⟩,(R u124 (R u106 Z2284 106) 124),Z3847⟩,⟨⟨Z580,Z5954,Z580,Z580⟩,(R u63 (R u29 Z1566 29) 63),(R u113 Z2521 113),Z4318⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4834 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1002 20),Z6550,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1856,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z296,Z5093,Z296,Z296⟩,⟨Z1200,(R (R Z7405 u16 16) u80 80),Z1200,Z1200⟩,Z2083,Z3595⟩,⟨⟨(R u106 Z492 106),Z5527,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u20 Z1418 20),(R u45 Z2333 45),Z3975⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6018 u122 122),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R Z1630 u16 16),(R u113 Z2603 113),Z4426⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4912,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z6658,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z1906 109),Z3323⟩,⟨⟨(R u103 Z335 103),(R (R Z5134 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z7437 u16 16) u80 80) u92 92),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,Z2197,Z3672⟩,⟨⟨Z519,Z5599,Z519,Z519⟩,(R u93 Z1487 93),Z2452,Z4087⟩,⟨⟨(R Z771 u80 80),Z6122,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2719 113),(R (R Z4538 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,Z6354,Z927,Z927⟩,Z1800,(R u49 Z2908 49)⟩,⟨⟨(R u65 Z227 65),Z4980,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1134,(R Z6830 u92 92),Z1134,Z1134⟩,(R u103 Z2010 103),Z3454⟩,⟨⟨(R Z374 u16 16),Z5259,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1321,(R Z7501 u92 92),Z1321,Z1321⟩,Z2260,Z3763⟩,⟨⟨Z556,Z5720,Z556,Z556⟩,(R u93 Z1532 93),(R u113 Z2506 113),Z4196⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4780 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z990 20),Z6470,(R u20 Z990 20),(R u20 Z990 20)⟩,Z1831,(R u124 Z3084 124)⟩,⟨⟨Z282,(R (R Z5047 u56 56) u120 120),Z282,Z282⟩,⟨Z1172,(R (R Z7078 u16 16) u80 80),Z1172,Z1172⟩,Z2043,Z3531⟩,⟨⟨(R u65 Z434 65),Z5448,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1382,(R u45 Z2297 45),Z3857⟩,⟨⟨(R Z588 u16 16),(R (R Z5970 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u93 Z1580 93),(R u49 Z2531 49),Z4328⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4855 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1006 20),Z6570,(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z1862,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z302,Z5103,Z302,Z302⟩,⟨Z1204,(R (R Z7415 u16 16) u80 80),Z1204,Z1204⟩,(R u109 Z2121 109),Z3616⟩,⟨⟨Z499,Z5536,Z499,Z499⟩,Z1425,(R u63 (R u45 Z2385 45) 63),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨(R Z694 u16 16),(R (R Z6042 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1653 u80 80) u92 92),(R u113 Z2613 113),(R (R Z4455 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4926,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1095,(R (R Z6779 u16 16) u80 80),Z1095,Z1095⟩,Z1928,Z3335⟩,⟨⟨(R u103 Z342 103),Z5143,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z7444 u16 16) u80 80),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,Z2209,Z3691⟩,⟨⟨Z529,(R (R Z5621 u56 56) u120 120),Z529,Z529⟩,(R u93 Z1493 93),(R Z2459 u16 16),(R (R Z4107 u56 56) u120 120)⟩,⟨⟨Z776,(R (R Z6174 u16 16) u80 80),Z776,Z776⟩,Z1735,(R Z2757 u56 56),(R (R Z4575 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4742,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z933 u84 84),Z6378,(R Z933 u84 84),(R Z933 u84 84)⟩,Z1811,Z2999⟩,⟨⟨Z256,Z4993,Z256,Z256⟩,⟨Z1142,Z6894,Z1142,Z1142⟩,(R u103 Z2016 103),Z3460⟩,⟨⟨Z386,(R (R Z5273 u56 56) u120 120),Z386,Z386⟩,⟨(R Z1354 u92 92),(R Z7580 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u124 (R u106 Z2271 106) 124),Z3773⟩,⟨⟨Z560,(R (R Z5743 u56 56) u120 120),Z560,Z560⟩,(R u126 (R u93 Z1536 93) 126),(R u113 Z2511 113),Z4218⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4809 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z994 20),(R Z6498 u92 92),(R u20 Z994 20),(R u20 Z994 20)⟩,Z1836,(R u124 (R (R Z3101 u92 92) u122 122) 124)⟩,⟨⟨Z287,Z5063,Z287,Z287⟩,⟨Z1183,(R (R (R Z7296 u16 16) u80 80) u92 92),Z1183,Z1183⟩,(R u103 Z2057 103),Z3566⟩,⟨⟨Z455,Z5459,Z455,Z455⟩,(R Z1408 u92 92),(R u109 Z2318 109),Z3875⟩,⟨⟨(R Z615 u92 92),(R Z5986 u92 92),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u93 Z1591 93),(R u113 Z2554 113),(R (R Z4353 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4890 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1010 20),Z6606,(R u20 Z1010 20),(R u20 Z1010 20)⟩,Z1866,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨Z317,Z5110,Z317,Z317⟩,⟨(R u20 Z1212 20),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u106 Z2177 106),Z3620⟩,⟨⟨(R u106 Z503 106),Z5553,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u29 Z1470 29),(R u63 (R u45 Z2398 45) 63),Z4055⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z6058 u92 92),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,(R (R Z1657 u80 80) u92 92),(R u20 Z2644 20),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨Z176,(R (R Z4933 u56 56) u120 120),Z176,Z176⟩,⟨Z1102,(R (R Z6785 u16 16) u80 80),Z1102,Z1102⟩,Z1943,Z3352⟩,⟨⟨(R u103 Z346 103),Z5178,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1261 29),(R (R Z7452 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2223,Z3726⟩,⟨⟨Z541,Z5654,Z541,Z541⟩,Z1500,Z2467,Z4143⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6302 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1751,(R u126 Z2778 126),(R (R Z4608 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4753,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,(R Z6406 u92 92),Z979,Z979⟩,Z1821,(R Z3023 u60 60)⟩,⟨⟨Z264,Z5003,Z264,Z264⟩,⟨Z1148,(R (R (R Z6935 u16 16) u80 80) u92 92),Z1148,Z1148⟩,(R u103 Z2024 103),Z3465⟩,⟨⟨Z398,(R (R Z5299 u56 56) u120 120),Z398,Z398⟩,⟨(R Z1358 u122 122),(R Z7634 u92 92),(R Z1358 u122 122),(R Z1358 u122 122)⟩,(R u124 Z2278 124),Z3820⟩,⟨⟨Z568,Z5802,Z568,Z568⟩,(R u29 Z1556 29),(R u113 Z2515 113),(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z998 20),Z6534,(R u20 Z998 20),(R u20 Z998 20)⟩,Z1850,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z291,(R (R Z5069 u56 56) u120 120),Z291,Z291⟩,⟨Z1196,(R (R Z7399 u16 16) u80 80),Z1196,Z1196⟩,(R u103 Z2063 103),Z3578⟩,⟨⟨Z476,(R (R Z5495 u56 56) u120 120),Z476,Z476⟩,Z1412,(R u109 Z2324 109),Z3883⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6002,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1624,(R u49 Z2586 49),(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4907,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1050 29),Z6626,(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z1871,Z3318⟩,⟨⟨(R u103 Z330 103),Z5127,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1229,(R (R Z7430 u16 16) u80 80),Z1229,Z1229⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3639⟩,⟨⟨Z512,(R (R Z5573 u56 56) u120 120),Z512,Z512⟩,(R (R u29 Z1483 29) u61 61),(R u109 (R u103 Z2419 103) 109),Z4074⟩,⟨⟨Z724,Z6074,Z724,Z724⟩,(R u49 (R u1 Z1678 1) 49),(R u49 Z2682 49),Z4519⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4955,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1114,(R Z6807 u92 92),Z1114,Z1114⟩,Z1962,Z3382⟩,⟨⟨Z356,(R (R Z5218 u56 56) u120 120),Z356,Z356⟩,⟨(R u93 Z1287 93),(R (R Z7460 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2237,Z3738⟩,⟨⟨Z545,(R (R Z5668 u56 56) u120 120),Z545,Z545⟩,(R u29 Z1505 29),(R (R Z2484 u80 80) u110 110),Z4152⟩,⟨⟨Z883,(R (R Z6318 u16 16) u80 80),Z883,Z883⟩,Z1761,(R u63 Z2802 63),(R (R Z4680 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4733,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,(R (R Z6342 u16 16) u80 80),Z903,Z903⟩,(R u103 Z1797 103),(R (R Z2835 u120 120) u127 127)⟩,⟨⟨(R Z193 u84 84),Z4970,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1120,Z6822,Z1120,Z1120⟩,(R Z1974 u110 110),Z3434⟩,⟨⟨Z365,(R (R Z5243 u56 56) u120 120),Z365,Z365⟩,⟨Z1309,(R (R Z7478 u16 16) u80 80),Z1309,Z1309⟩,Z2242,Z3759⟩,⟨⟨Z551,Z5708,Z551,Z551⟩,(R u93 Z1529 93),(R u49 Z2497 49),(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4771,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z985 u84 84),(R Z6449 u92 92),(R Z985 u84 84),(R Z985 u84 84)⟩,Z1828,(R u124 Z3035 124)⟩,⟨⟨Z276,(R (R Z5025 u56 56) u120 120),Z276,Z276⟩,⟨Z1164,(R (R Z7069 u16 16) u80 80),Z1164,Z1164⟩,(R u103 Z2029 103),Z3527⟩,⟨⟨(R Z404 u80 80),Z5432,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1376,(R Z7688 u92 92),Z1376,Z1376⟩,(R u124 Z2285 124),Z3854⟩,⟨⟨Z581,Z5958,Z581,Z581⟩,(R u29 Z1567 29),(R u49 Z2525 49),Z4325⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4838,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1003 20),Z6554,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1857,(R u63 Z3216 63)⟩,⟨⟨Z297,Z5096,Z297,Z297⟩,⟨Z1201,(R (R Z7410 u16 16) u80 80),Z1201,Z1201⟩,(R u109 (R u106 Z2110 106) 109),Z3613⟩,⟨⟨Z496,(R (R Z5528 u56 56) u120 120),Z496,Z496⟩,Z1419,(R u45 Z2338 45),Z3984⟩,⟨⟨Z671,Z6022,Z671,Z671⟩,(R Z1631 u16 16),(R u113 Z2604 113),Z4435⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4915,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z6724,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 (R u103 Z1911 103) 109),Z3325⟩,⟨⟨(R u103 Z336 103),Z5138,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R (R Z7438 u16 16) u80 80) u92 92),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,Z2198,Z3675⟩,⟨⟨Z522,Z5603,Z522,Z522⟩,(R u93 Z1489 93),Z2456,Z4100⟩,⟨⟨(R Z772 u80 80),(R Z6126 u92 92),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u113 (R u65 Z1705 65) 113),(R Z2731 u125 125),(R (R Z4539 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z930 u84 84),(R Z6358 u92 92),(R Z930 u84 84),(R Z930 u84 84)⟩,(R u103 Z1808 103),(R (R Z2942 u122 122) u125 125)⟩,⟨⟨Z244,Z4982,Z244,Z244⟩,⟨Z1137,(R Z6831 u92 92),Z1137,Z1137⟩,(R u103 Z2011 103),Z3455⟩,⟨⟨(R Z377 u16 16),Z5262,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1322,(R Z7521 u92 92),Z1322,Z1322⟩,(R (R Z2266 u42 42) u60 60),Z3764⟩,⟨⟨Z557,(R (R Z5721 u56 56) u120 120),Z557,Z557⟩,(R u126 (R u93 Z1533 93) 126),(R u113 Z2507 113),Z4203⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4799,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z991 20),Z6474,(R u20 Z991 20),(R u20 Z991 20)⟩,Z1832,(R u124 Z3086 124)⟩,⟨⟨Z284,Z5058,Z284,Z284⟩,⟨Z1180,Z7099,Z1180,Z1180⟩,Z2045,Z3540⟩,⟨⟨(R u65 Z440 65),(R (R Z5450 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1383,(R u45 Z2298 45),Z3861⟩,⟨⟨Z593,Z5974,Z593,Z593⟩,(R u93 Z1581 93),(R u113 Z2549 113),Z4333⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4862,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1007 20),Z6574,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z1863,Z3264⟩,⟨⟨Z305,Z5104,Z305,Z305⟩,⟨(R u20 Z1206 20),(R (R Z7417 u16 16) u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u109 Z2122 109),Z3617⟩,⟨⟨(R u106 Z500 106),Z5537,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u20 Z1427 20),(R u45 Z2386 45),(R (R Z4035 u56 56) u120 120)⟩,⟨⟨(R Z695 u16 16),Z6046,(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1654 u92 92),(R u113 Z2614 113),Z4470⟩⟩,⟨⟨⟨Z163,Z4927,Z163,Z163⟩,⟨Z1096,(R (R Z6780 u16 16) u80 80),Z1096,Z1096⟩,Z1936,Z3337⟩,⟨⟨Z343,(R (R Z5144 u56 56) u120 120),Z343,Z343⟩,⟨Z1254,(R (R Z7445 u16 16) u80 80),Z1254,Z1254⟩,Z2211,Z3719⟩,⟨⟨Z531,Z5638,Z531,Z531⟩,(R u93 Z1494 93),(R Z2460 u16 16),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6190 u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1736 u42 42),(R u126 Z2768 126),(R (R Z4576 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4745,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,Z6382,Z934,Z934⟩,Z1815,(R u63 Z3011 63)⟩,⟨⟨Z261,Z4996,Z261,Z261⟩,⟨Z1143,(R (R Z6932 u16 16) u80 80),Z1143,Z1143⟩,(R u103 Z2021 103),Z3462⟩,⟨⟨Z389,Z5280,Z389,Z389⟩,⟨(R (R Z1355 u92 92) u122 122),(R Z7582 u92 92),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,(R u106 Z2272 106),Z3810⟩,⟨⟨Z562,(R (R Z5757 u56 56) u120 120),Z562,Z562⟩,Z1553,(R u113 Z2512 113),Z4220⟩⟩,⟨⟨⟨Z61,Z4813,Z61,Z61⟩,⟨(R u20 Z995 20),(R Z6506 u92 92),(R u20 Z995 20),(R u20 Z995 20)⟩,Z1838,(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨Z288,Z5064,Z288,Z288⟩,⟨Z1184,(R Z7332 u92 92),Z1184,Z1184⟩,(R u103 Z2058 103),Z3572⟩,⟨⟨Z459,(R (R Z5460 u56 56) u120 120),Z459,Z459⟩,(R Z1409 u92 92),(R u109 Z2319 109),Z3880⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5990,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R u93 Z1593 93),(R u113 Z2555 113),(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4894 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1011 20),Z6610,(R u20 Z1011 20),(R u20 Z1011 20)⟩,Z1867,(R u126 Z3306 126)⟩,⟨⟨(R Z323 u39 39),(R (R Z5111 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u20 Z1213 20),(R (R Z7426 u16 16) u80 80),(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3633⟩,⟨⟨(R u106 Z504 106),Z5554,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u29 Z1471 29),(R u109 Z2409 109),Z4065⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z6062,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,(R (R Z1658 u80 80) u92 92),(R u124 Z2662 124),Z4515⟩⟩,⟨⟨⟨Z178,Z4952,Z178,Z178⟩,⟨Z1107,(R (R Z6792 u16 16) u80 80),Z1107,Z1107⟩,Z1945,Z3372⟩,⟨⟨Z347,(R (R Z5179 u56 56) u120 120),Z347,Z347⟩,⟨Z1278,(R (R Z7453 u16 16) u80 80),Z1278,Z1278⟩,Z2230,Z3730⟩,⟨⟨Z542,Z5657,Z542,Z542⟩,(R u29 Z1501 29),Z2478,Z4144⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u106 Z1753 106),(R u126 Z2780 126),(R (R Z4677 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,Z6410,Z980,Z980⟩,Z1822,(R u124 Z3028 124)⟩,⟨⟨Z265,Z5006,Z265,Z265⟩,⟨Z1155,(R (R Z6938 u16 16) u80 80),Z1155,Z1155⟩,(R u103 Z2025 103),Z3467⟩,⟨⟨(R Z400 u80 80),(R (R Z5303 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z7637 u92 92),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,(R u124 (R u106 Z2280 106) 124),Z3823⟩,⟨⟨Z569,(R (R Z5803 u56 56) u120 120),Z569,Z569⟩,(R u63 (R u29 Z1557 29) 63),(R u113 Z2516 113),(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4822 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z999 20),Z6538,(R u20 Z999 20),(R u20 Z999 20)⟩,Z1852,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z293,Z5088,Z293,Z293⟩,⟨Z1197,(R (R (R Z7400 u16 16) u80 80) u92 92),Z1197,Z1197⟩,(R u103 Z2065 103),Z3589⟩,⟨⟨Z486,(R (R Z5499 u56 56) u120 120),Z486,Z486⟩,Z1414,(R u109 Z2326 109),Z3884⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6006,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R Z1627 u16 16),(R u49 Z2587 49),(R (R Z4408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4908,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1051 29),Z6630,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u45 Z1879 45),Z3319⟩,⟨⟨Z331,Z5129,Z331,Z331⟩,⟨Z1230,(R (R Z7432 u16 16) u80 80),Z1230,Z1230⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3642⟩,⟨⟨Z513,(R (R Z5577 u56 56) u120 120),Z513,Z513⟩,(R u93 Z1484 93),(R u109 Z2421 109),Z4076⟩,⟨⟨(R Z745 u16 16),Z6078,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2708 113),Z4531⟩⟩,⟨⟨⟨Z189,Z4956,Z189,Z189⟩,⟨Z1116,Z6810,Z1116,Z1116⟩,Z1966,Z3385⟩,⟨⟨Z357,(R (R Z5231 u56 56) u120 120),Z357,Z357⟩,⟨(R u93 Z1292 93),(R (R Z7462 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2238,Z3739⟩,⟨⟨Z546,Z5675,Z546,Z546⟩,(R u29 Z1506 29),(R (R Z2485 u80 80) u110 110),Z4156⟩,⟨⟨(R u20 Z894 20),(R (R Z6322 u16 16) u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,Z1765,(R u63 Z2805 63),(R (R Z4693 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4736,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R (R Z6346 u16 16) u80 80),Z908,Z908⟩,(R u103 Z1798 103),Z2893⟩,⟨⟨(R u1 Z195 1),Z4973,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1121,Z6823,Z1121,Z1121⟩,(R Z1975 u110 110),Z3451⟩,⟨⟨Z369,Z5247,Z369,Z369⟩,⟨Z1310,(R Z7490 u92 92),Z1310,Z1310⟩,Z2247,Z3761⟩,⟨⟨Z554,Z5711,Z554,Z554⟩,(R u126 (R u93 Z1530 93) 126),(R u49 Z2502 49),(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,Z4773,Z35,Z35⟩,⟨(R Z986 u84 84),Z6454,(R Z986 u84 84),(R Z986 u84 84)⟩,Z1829,(R Z3051 u127 127)⟩,⟨⟨Z277,Z5042,Z277,Z277⟩,⟨Z1167,(R (R Z7070 u16 16) u80 80),Z1167,Z1167⟩,Z2030,Z3528⟩,⟨⟨(R Z405 u80 80),(R (R Z5439 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1380,(R Z7691 u92 92),Z1380,Z1380⟩,(R u124 Z2287 124),Z3855⟩,⟨⟨Z585,Z5962,Z585,Z585⟩,(R u63 (R u29 Z1568 29) 63),(R u49 Z2528 49),Z4326⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4845 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1004 20),Z6562,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1860,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z299,Z5097,Z299,Z299⟩,⟨(R u20 Z1202 20),(R (R Z7411 u16 16) u80 80),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u109 (R u106 Z2115 106) 109),Z3614⟩,⟨⟨Z497,Z5532,Z497,Z497⟩,(R u20 Z1421 20),Z2382,Z4007⟩,⟨⟨(R Z692 u16 16),Z6026,(R Z692 u16 16),(R Z692 u16 16)⟩,(R Z1632 u16 16),(R u113 Z2605 113),Z4451⟩⟩,⟨⟨⟨Z141,(R (R Z4917 u56 56) u120 120),Z141,Z141⟩,⟨(R u93 Z1082 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 (R u103 Z1912 103) 109),Z3330⟩,⟨⟨Z340,Z5139,Z340,Z340⟩,⟨(R Z1251 u120 120),(R (R (R (R Z7441 u16 16) u80 80) u92 92) u122 122),(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2199,Z3689⟩,⟨⟨Z524,(R (R Z5604 u56 56) u120 120),Z524,Z524⟩,(R u93 Z1490 93),(R Z2457 u16 16),(R (R Z4105 u56 56) u120 120)⟩,⟨⟨(R Z773 u80 80),Z6142,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1712,Z2734,(R (R Z4540 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4740,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z931 u84 84),Z6362,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u103 Z1809 103),(R (R (R Z2969 u42 42) u60 60) u62 62)⟩,⟨⟨Z247,(R (R Z4987 u56 56) u120 120),Z247,Z247⟩,⟨Z1139,(R Z6833 u92 92),Z1139,Z1139⟩,(R u103 Z2013 103),Z3456⟩,⟨⟨(R Z379 u16 16),Z5263,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1328,(R Z7567 u92 92),Z1328,Z1328⟩,(R u106 Z2269 106),Z3765⟩,⟨⟨Z558,Z5738,Z558,Z558⟩,(R u93 Z1534 93),(R u113 Z2509 113),Z4211⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4802,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z992 20),Z6478,(R u20 Z992 20),(R u20 Z992 20)⟩,Z1833,(R u124 Z3095 124)⟩,⟨⟨Z285,Z5061,Z285,Z285⟩,⟨Z1181,Z7111,Z1181,Z1181⟩,Z2048,Z3559⟩,⟨⟨(R u65 Z446 65),Z5455,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1406,(R u45 Z2301 45),Z3866⟩,⟨⟨(R Z613 u80 80),Z5978,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u93 Z1582 93),(R u113 Z2551 113),Z4334⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4864 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1008 20),Z6578,(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z1864,(R u63 Z3274 63)⟩,⟨⟨Z308,Z5106,Z308,Z308⟩,⟨(R u20 Z1207 20),(R (R Z7418 u16 16) u80 80),(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u106 Z2166 106),Z3618⟩,⟨⟨(R u106 Z501 106),(R (R Z5538 u56 56) u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,(R u20 Z1430 20),(R u63 (R u45 Z2394 45) 63),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨Z696,Z6050,Z696,Z696⟩,(R (R Z1655 u80 80) u92 92),(R u113 Z2616 113),Z4471⟩⟩,⟨⟨⟨Z172,Z4928,Z172,Z172⟩,⟨Z1098,(R (R Z6781 u16 16) u80 80),Z1098,Z1098⟩,Z1937,Z3339⟩,⟨⟨(R u103 Z344 103),(R (R Z5153 u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1255 29),(R (R Z7447 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2212,Z3722⟩,⟨⟨Z536,(R (R Z5639 u56 56) u120 120),Z536,Z536⟩,(R u93 Z1496 93),(R Z2461 u16 16),Z4123⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6294 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1737 u42 42),(R u126 Z2769 126),(R (R Z4606 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4747 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z6386,Z936,Z936⟩,Z1818,(R u63 Z3012 63)⟩,⟨⟨Z262,(R (R Z4998 u56 56) u120 120),Z262,Z262⟩,⟨Z1145,(R (R Z6933 u16 16) u80 80),Z1145,Z1145⟩,(R u103 Z2022 103),Z3463⟩,⟨⟨Z391,(R (R Z5281 u56 56) u120 120),Z391,Z391⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R Z7585 u92 92) u122 122),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,(R u124 Z2276 124),Z3816⟩,⟨⟨Z564,Z5774,Z564,Z564⟩,(R u29 Z1554 29),(R u113 Z2513 113),Z4235⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4814,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z996 20),(R Z6510 u92 92),(R u20 Z996 20),(R u20 Z996 20)⟩,Z1843,(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z289,Z5067,Z289,Z289⟩,⟨Z1193,(R Z7351 u92 92),Z1193,Z1193⟩,(R u103 Z2060 103),Z3574⟩,⟨⟨Z465,(R (R Z5469 u56 56) u120 120),Z465,Z465⟩,(R Z1410 u92 92),(R u109 Z2321 109),Z3881⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5994,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,(R Z1604 u127 127),(R u113 Z2558 113),(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4904,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,Z6614,Z1042,Z1042⟩,Z1869,(R u124 Z3309 124)⟩,⟨⟨Z328,Z5122,Z328,Z328⟩,⟨Z1215,(R (R Z7427 u16 16) u80 80),Z1215,Z1215⟩,(R (R u106 Z2184 106) u110 110),Z3635⟩,⟨⟨(R u106 Z505 106),(R (R Z5555 u56 56) u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u29 Z1475 29),(R u109 (R u103 Z2410 103) 109),Z4070⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6066,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,(R u49 (R u1 Z1669 1) 49),(R u124 Z2668 124),Z4516⟩⟩,⟨⟨⟨Z180,Z4953,Z180,Z180⟩,⟨Z1108,Z6805,Z1108,Z1108⟩,Z1946,Z3373⟩,⟨⟨Z353,(R (R Z5183 u56 56) u120 120),Z353,Z353⟩,⟨(R u93 Z1281 93),(R (R Z7454 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2231,Z3733⟩,⟨⟨Z543,Z5658,Z543,Z543⟩,(R u29 Z1502 29),(R Z2482 u110 110),Z4146⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6310 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u106 Z1756 106),(R Z2783 u120 120),(R (R Z4678 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z981,Z6418,Z981,Z981⟩,Z1824,(R u124 Z3029 124)⟩,⟨⟨Z267,Z5007,Z267,Z267⟩,⟨Z1158,(R (R Z6941 u16 16) u80 80),Z1158,Z1158⟩,(R u103 Z2026 103),Z3493⟩,⟨⟨(R Z401 u80 80),Z5420,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1360,(R (R Z7640 u92 92) u122 122),Z1360,Z1360⟩,(R u124 (R u106 Z2282 106) 124),Z3830⟩,⟨⟨Z573,(R (R Z5807 u56 56) u120 120),Z573,Z573⟩,(R u29 Z1564 29),(R u113 Z2517 113),Z4314⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1000 20),Z6542,(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1853,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z294,Z5089,Z294,Z294⟩,⟨Z1198,(R (R Z7403 u16 16) u80 80),Z1198,Z1198⟩,Z2069,Z3591⟩,⟨⟨Z488,(R (R Z5517 u56 56) u120 120),Z488,Z488⟩,(R u20 Z1415 20),(R (R (R u109 Z2328 109) u110 110) u125 125),Z3885⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6010,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1628,(R u49 Z2589 49),Z4422⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4909,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1065,Z6646,Z1065,Z1065⟩,(R u109 (R u103 Z1899 103) 109),Z3320⟩,⟨⟨(R u103 Z333 103),Z5132,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1235,(R (R Z7433 u16 16) u80 80),Z1235,Z1235⟩,Z2189,Z3645⟩,⟨⟨Z517,Z5593,Z517,Z517⟩,(R u93 Z1485 93),(R u109 (R u103 Z2423 103) 109),Z4078⟩,⟨⟨(R Z747 u16 16),Z6082,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2713 113),Z4535⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4960,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1117,Z6812,Z1117,Z1117⟩,Z1969,Z3395⟩,⟨⟨Z359,Z5235,Z359,Z359⟩,⟨(R u93 Z1293 93),(R (R Z7463 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2239,Z3741⟩,⟨⟨Z547,(R (R Z5676 u56 56) u120 120),Z547,Z547⟩,(R u29 Z1508 29),(R (R Z2487 u80 80) u110 110),Z4168⟩,⟨⟨(R u20 Z898 20),(R (R Z6326 u16 16) u80 80),(R u20 Z898 20),(R u20 Z898 20)⟩,(R Z1788 u39 39),(R (R Z2810 u39 39) u56 56),(R (R Z4694 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22574 ok22574)
