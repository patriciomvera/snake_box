import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s31983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 7231871352502177021966) (lf 57349)) (node (lf 1035923583015338118) (lf 1135023662652096579) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 9297969755648862617644) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 1130537656284774412) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11208417415) (lf 711654507528044572) (lf 6494001593950499291158) (lf 11208417415)) (node (lf 8781505959783715618958) (lf 7822230220953321111580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 954858784151945262) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 1071946881670430756) (lf 1990771) (lf 1990771))) (node (node (lf 1225023082331226124) (lf 14362001475) (lf 8560172046994641551398) (lf 1225023082331226124)) (node (lf 135801968320663) (lf 7084360459103108497438) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 1144014369366589494) (lf 1827037) (lf 1827037)) (node (lf 136905641238713) (lf 1044949473161969744) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269899) (lf 1008906383028650038) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 109963242962996) (lf 16980091037) (lf 16980091037)) (node (lf 876611) (lf 1144037459110920270) (lf 876611) (lf 876611)) (node (lf 3277079) (lf 9002893888271801679880) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3391835) (lf 7305739393590442262542) (lf 1204359)) (node (lf 26941055082509) (lf 1144037459110920259) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 1117002670293975084) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1130512367651176462) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 954848888547205148) (lf 9076689879462610255894) (lf 9597722763)) (node (lf 7717969971) (lf 1116998271173656604) (lf 7717969971) (lf 7717969971)) (node (lf 7852433477) (lf 9298167915131978907694) (lf 7852433477) (lf 7852433477)) (node (lf 139104664576213) (lf 882802294390292528) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12147990677) (lf 819749701120606252) (lf 9076861025044543668262) (lf 12147990677)) (node (lf 136902151184567) (lf 9298023791147809767454) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389402717) (lf 1117002671636152384) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703836) (lf 1130534364192292972) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664369572064459407374) (lf 954870336271843392) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 12885540928) (lf 12819292335) (lf 12819292335)) (node (lf 1597603) (lf 9372081019704308629600) (lf 1597603) (lf 1597603)) (node (lf 3260709) (lf 6493893502061884063756) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 9076861011850404134926) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 1116979579475705884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1925323) (lf 1117015864433705004) (lf 1925323) (lf 1925323)) (node (lf 16980484269) (lf 1130511268542185492) (lf 16980484269) (lf 16980484269))) (node (node (lf 11610988677) (lf 810737553727979550) (lf 7674674287159932289060) (lf 11610988677)) (node (lf 103916265447589) (lf 1117015863359963164) (lf 103916265447589) (lf 103916265447589)) (node (lf 7986667591) (lf 136351522078772) (lf 7986667591) (lf 7986667591)) (node (lf 9298276040562678857908) (lf 1107982275759226928) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 84023517546408279781031942) (lf 819750800632234030) (lf 8560226106682844512324) (lf 84023517546408279781031942)) (node (lf 2056381) (lf 1117010365935960094) (lf 2056381) (lf 2056381)) (node (lf 6510338127) (lf 9298122889031309770816) (lf 6510338127) (lf 6510338127)) (node (lf 8523620417) (lf 6493893499862860808200) (lf 8523620417) (lf 8523620417))) (node (node (lf 1335331) (lf 109956397858883) (lf 1335331) (lf 1335331)) (node (lf 614467) (lf 2031694) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 1130511267736879112) (lf 15638241445) (lf 15638241445)) (node (lf 3522863) (lf 7674638245168773726220) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 7305703368091958116372) (lf 1543577607)) (node (lf 97318524510375) (lf 7084324429206577840156) (lf 97318524510375) (lf 97318524510375)) (node (lf 990906280788394124) (lf 1116992774823395374) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040960233) (lf 1130517865746268182) (lf 16040960233) (lf 16040960233))) (node (node (lf 95667109314694) (lf 1134993975838007326) (lf 9076843009546522525732) (lf 95667109314694)) (node (lf 31339772698647) (lf 7084324430306089467934) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553853078) (lf 7379562420672666271798) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775440055) (lf 1130531062973005892) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10134659209) (lf 864790088998453300) (lf 9076897092324469669996) (lf 10134659209)) (node (lf 8389140541) (lf 117659287601196) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 1117010368754532424) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 8707610875103090622472) (lf 3383707) (lf 3383707))) (node (node (lf 810742502000967812) (lf 116553870327875) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 17047683198) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 698140415009931276) (lf 7986798663) (lf 7986798663)) (node (lf 3473729) (lf 7231799294908138962958) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 90119) (lf 3539279) (lf 8707610878401625505806) (lf 90119)) (node (lf 3154485291) (lf 1008923977362178134) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 8264961094718503436332) (lf 7047028807) (lf 7047028807)) (node (lf 16712016103) (lf 738668406630473742) (lf 16712016103) (lf 16712016103))) (node (node (lf 1122313) (lf 783715955829489692) (lf 8560036930209727168534) (lf 1122313)) (node (lf 3288719405) (lf 9297969746852769595420) (lf 3288719405) (lf 3288719405)) (node (lf 15101206729) (lf 1135002771931119662) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 1130511269750145062) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 15033172035) (lf 7674737338654227218470) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1116991674238009374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 1117010367546572854) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933496) (lf 1071971070926241872) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478164998020038606868) (lf 136351656206390) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 16644472884) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1117010369559838804) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 8707754990291166740488) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3318163) (lf 7305793436785970806798) (lf 1335435)) (node (lf 90671650296583557193433100) (lf 138555109695612) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 1008900880974069804) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941739) (lf 1130531059349127182) (lf 1941739) (lf 1941739))) (node (node (lf 13624270987) (lf 1008913529384468508) (lf 7231871364596804927524) (lf 13624270987)) (node (lf 12282388627) (lf 1117002669220233244) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 9372080992216517935150) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104933028021) (lf 891809491497566256) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295670933) (lf 94563235029036) (lf 7674737344151785357360) (lf 14295670933)) (node (lf 16711622837) (lf 9298059819944828796958) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 963875879145553984) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 1130538762238869612) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014031999119) (lf 1008911880586788928) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325167) (lf 16644571200) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 698136016694919176) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 8559928838321111941132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 6493992585651732906004) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 95667980976156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027415693) (lf 1144050656337707052) (lf 14027415693) (lf 14027415693)) (node (lf 69826438094895) (lf 1130531059751780372) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 2080497675) (lf 864777994370547742) (lf 7674728330355460833316) (lf 2080497675)) (node (lf 103915996881045) (lf 1144050655263965212) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 1117009267900710964) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975031351) (lf 936849887965347896) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671546503) (lf 95668451000366) (lf 8707800060372300988486) (lf 10671546503)) (node (lf 2056383) (lf 9298167906335885885470) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 9371954901322555981888) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 7674485120582419595272) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 963880277192015907) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1130517864806744072) (lf 16443547845) (lf 16443547845)) (node (lf 3178809) (lf 8560226075896518934540) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 8707908119275567382548) (lf 2617368583)) (node (lf 131403519221927) (lf 9297933718055750565916) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472298741900) (lf 7822284274044454305838) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040927409) (lf 1130537656955863062) (lf 16040927409) (lf 16040927409))) (node (node (lf 1006739465) (lf 13087637548) (lf 7305703377987562766374) (lf 1006739465)) (node (lf 65424633159703) (lf 9297933719155262193694) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272585) (lf 8265006136212335362102) (lf 6510272585) (lf 6510272585)) (node (lf 140204310323415) (lf 1130537660042870852) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12416376969) (lf 963869282075697204) (lf 12416376969) (lf 12416376969)) (node (lf 4094009373) (lf 139649520484396) (lf 4094009373) (lf 4094009373)) (node (lf 794717) (lf 9371954905720602493000) (lf 794717) (lf 794717)) (node (lf 3293449) (lf 7674638242969750470664) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113556504708) (lf 16643637283) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 7822203208151649861676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 792718755963994124) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 8781325797102559870990) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 7231916388498450808846) (lf 286739)) (node (lf 11745452171) (lf 1144031961552699459) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 864785691690139692) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 792711602964226062) (lf 16712016073) (lf 16712016073))) (node (node (lf 13490004103) (lf 819740898585133084) (lf 7231916392896497319958) (lf 13490004103)) (node (lf 106114751783085) (lf 8264961085922410414108) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1117009267498057774) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 1130517866820010022) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 16912769148) (lf 9002902911963730853926) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 9297978755151535980574) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 9371954895824997842998) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 1130538760359821392) (lf 1040507) (lf 1040507))) (node (node (lf 12684861581) (lf 900825489529700416) (lf 12684861581) (lf 12684861581)) (node (lf 8523341879) (lf 109963377180726) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 1135043459767304276) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 8560226073697495678984) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 8560181040999756775438) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1144052854756982908) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 7896161321232462676012) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980484325) (lf 1130537656418992142) (lf 16980484325) (lf 16980484325))) (node (node (lf 3020005387) (lf 1144003926019784732) (lf 8707610890496253411364) (lf 3020005387)) (node (lf 31339638464533) (lf 136349911466012) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 864790089736650804) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461525) (lf 1044931880975925296) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822230220957683957892) (lf 1008900885470511148) (lf 9076689893756261417008) (lf 7822230220957683957892)) (node (lf 1007679) (lf 136350045683742) (lf 1007679) (lf 1007679)) (node (lf 1810645) (lf 1144019866924728384) (lf 1810645) (lf 1810645)) (node (lf 140204310388927) (lf 5239505895649074839560) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12953313437) (lf 136352529645632) (lf 12953313437) (lf 12953313437)) (node (lf 11806208975238779568176) (lf 116561655005256) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 698140414741495816) (lf 7315693637) (lf 7315693637)) (node (lf 3375405) (lf 8559955859918876213260) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3195253) (lf 7674584206371291693076) (lf 10000375941)) (node (lf 61026184060943) (lf 109961632350236) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906513093) (lf 8264952088618760306734) (lf 15906513093) (lf 15906513093)) (node (lf 17114718443) (lf 1130537656821645332) (lf 17114718443) (lf 17114718443))) (node (node (lf 5301985295) (lf 86866653634590) (lf 8707755005684329529380) (lf 5301985295)) (node (lf 9002857885867424759972) (lf 100066161770526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 9298122882434240004148) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798732086115580952630) (lf 1130534360702631992) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14429642887) (lf 1008901980485607470) (lf 8781695123058330501190) (lf 14429642887)) (node (lf 1400987) (lf 9372080983420424912926) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 963880277192065096) (lf 8523603999) (lf 8523603999)) (node (lf 3260675) (lf 7231799291609604079624) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 11953868501719538221060) (lf 123159664394326) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 1130533257969762312) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 6124985643284297842702) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 6789140491931134230550) (lf 4765048839)) (node (lf 96218744414351) (lf 7822203199355556839452) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806735) (lf 9298023799943902789678) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906513073) (lf 891802890870751259) (lf 15906513073) (lf 15906513073))) (node (node (lf 5435940873) (lf 12886237248) (lf 9076590809066900946982) (lf 5435940873)) (node (lf 101717107859607) (lf 7379481342685233922078) (lf 101717107859607) (lf 101717107859607)) (node (lf 189122443133000) (lf 7896107283534492270646) (lf 189122443133000) (lf 189122443133000)) (node (lf 9372063017957968363702) (lf 1044943975603830854) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1515657) (lf 136351521988660) (lf 1515657) (lf 1515657)) (node (lf 12953559213) (lf 109962840309806) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 1008922871206674510) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244303) (lf 7305739390291907379208) (lf 3244303) (lf 3244303))) (node (node (lf 10847144907794593103878) (lf 139646433083459) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575462789314) (lf 9297942734051098345516) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 891797947766325260) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 6789140487533087719438) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 8707655914397899292686) (lf 1204357)) (node (lf 1417261) (lf 1135030262339436640) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 1116998272247398444) (lf 7047094345) (lf 7047094345)) (node (lf 16040960235) (lf 1130504671069667342) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 900805692213452828) (lf 8781442895090918227990) (lf 1006739467)) (node (lf 105564995961004) (lf 864776895597117468) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309215443) (lf 1117010367009701934) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101521842143284) (lf 1130534359494672422) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10182981059645083369476) (lf 17046683715) (lf 8781587019075087368230) (lf 10182981059645083369476)) (node (lf 171528109367348) (lf 7822284265248361283614) (lf 171528109367348) (lf 171528109367348)) (node (lf 2056395) (lf 900825483825446976) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 1130534363923857512) (lf 2056427) (lf 2056427))) (node (node (lf 10551816850382935736334) (lf 105558351306816) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 16644489270) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 9371954913417183887446) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 9003074032256896827400) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3260777) (lf 8560226076996030562318) (lf 2483101701)) (node (lf 103915728511117) (lf 6641539521041959993372) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747592) (lf 9371900847131911159852) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16980484269) (lf 1130494775867523092) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997285959254020) (lf 774708756708950046) (lf 8560081973902582349860) (lf 9887652997285959254020)) (node (lf 93091568025196665124454420) (lf 9371900838335818137628) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269653250196) (lf 9298023803242437673012) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040563618513076) (lf 1071953478740197424) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10256632915856606773254) (lf 1135001672419401772) (lf 9076861034940148318264) (lf 10256632915856606773254)) (node (lf 1564861) (lf 1117009266424315934) (lf 1564861) (lf 1564861)) (node (lf 1810589) (lf 9298113881832055013440) (lf 1810589) (lf 1810589)) (node (lf 1148555359906676926) (lf 7674476113383164837896) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1581213) (lf 1144019869408149568) (lf 1581213) (lf 1581213)) (node (lf 12953526449) (lf 138551887888456) (lf 12953526449) (lf 12953526449)) (node (lf 6778560549) (lf 792718755695558664) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 6493992581253686394892) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3277175) (lf 7305658332095684329492) (lf 13221666949)) (node (lf 91277957943850287122169894) (lf 123155772080156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906611397) (lf 819750794927980590) (lf 15906611397) (lf 15906611397)) (node (lf 17114718383) (lf 792718756635082774) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911371) (lf 1008893184392585246) (lf 8707800041680603316260) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 123155906297886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951430) (lf 9371954894725486215220) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204444672231) (lf 891820488761327684) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118209782145171) (lf 1135002774548742190) (lf 9076861048134287851600) (lf 118209782145171)) (node (lf 1548349) (lf 105564659515436) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 7896161336625625464904) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 7231862342004387381256) (lf 3449251) (lf 3449251))) (node (node (lf 10773348927598900822020) (lf 1135017070347386952) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369576645) (lf 16644833376) (lf 15369576645) (lf 15369576645)) (node (lf 7047274535) (lf 639588114712608780) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 7674512145478718750734) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3178881) (lf 8560027923010472411158) (lf 13355786375)) (node (lf 7010555477762724118670) (lf 9297942725255005323292) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100948774286038799349235726) (lf 7896107279136445759534) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1071986469257216176) (lf 936838892849070116) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 5436219405) (lf 1335374) (lf 8560118003799113007142) (lf 5436219405)) (node (lf 135801968418983) (lf 8264925058224903012382) (lf 135801968418983) (lf 135801968418983)) (node (lf 778267) (lf 9371846809433940754486) (lf 778267) (lf 778267)) (node (lf 9372058511608756486326) (lf 1130533262130511942) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 221195) (lf 100066497511478) (lf 221195) (lf 221195)) (node (lf 12685058205) (lf 16644423726) (lf 12685058205) (lf 12685058205)) (node (lf 827459) (lf 136353803845710) (lf 827459) (lf 827459)) (node (lf 3490065) (lf 7674728314962298044424) (lf 3490065) (lf 3490065))) (node (node (lf 127005875364007) (lf 1008922871206674499) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 7822230229749414133804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1130531059214909452) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 8560027918612425900046) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 7305658328797149446158) (lf 90117)) (node (lf 1035927981061849222) (lf 1135023667417153620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416071) (lf 9371756731943835041836) (lf 5436416071) (lf 5436416071)) (node (lf 1621353597059760200) (lf 698139315632504846) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13355901063) (lf 10940022812) (lf 7231871356900223533078) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 7896017197248293535772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465225) (lf 963865983540903982) (lf 5436465225) (lf 5436465225)) (node (lf 7986913395) (lf 792724804284579878) (lf 7986913395) (lf 7986913395))) (node (node (lf 1225023082331226120) (lf 14362894422) (lf 8707745999584586399782) (lf 1225023082331226120)) (node (lf 7010591510958326464662) (lf 810734799580200990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 8265096208204882935862) (lf 1810643) (lf 1810643)) (node (lf 136905708437736) (lf 1130531063778312272) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1286173) (lf 1008906378532118582) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 12080234548) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 138555109113934) (lf 942147) (lf 942147)) (node (lf 3326231) (lf 9076680864566774104072) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3440987) (lf 7674674275065304383502) (lf 1335431)) (node (lf 59926672416805) (lf 1144037463741677664) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 9298059827641410191404) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429613) (lf 936833944174329870) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11476770955) (lf 963856087936163868) (lf 9076734915458884042774) (lf 11476770955)) (node (lf 12282405043) (lf 9298023790048298139676) (lf 12282405043) (lf 12282405043)) (node (lf 5704818709) (lf 9371954891426951331886) (lf 5704818709) (lf 5704818709)) (node (lf 139104664576181) (lf 1130511270421233712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295474325) (lf 864785697394393132) (lf 7305739412282139934768) (lf 14295474325)) (node (lf 16711622839) (lf 9371810767442782191646) (lf 16711622839) (lf 16711622839)) (node (lf 6510321693) (lf 9298059838636526469184) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703804) (lf 1099008061853302892) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10671546511) (lf 963875879145463872) (lf 10671546511) (lf 10671546511)) (node (lf 12819292319) (lf 116561118134336) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 1144052860461236348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 7231763265011608305676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3162479) (lf 6051207677487115059220) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 9297870667660967264284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663115) (lf 9298167914032467279916) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 1130512368053829652) (lf 1957999) (lf 1957999))) (node (node (lf 11611119757) (lf 819744752982736926) (lf 8560118002699601379364) (lf 11611119757)) (node (lf 101716973625493) (lf 9298167905236374257692) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839052823) (lf 1135006070466002996) (lf 5839052823) (lf 5839052823)) (node (lf 2023543) (lf 1130538758212337712) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 819750794189783086) (lf 8707800059272789360708) (lf 10671546515)) (node (lf 1564851) (lf 9298122870339612098590) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 9371909865326282195008) (lf 8523620447) (lf 8523620447)) (node (lf 8389402689) (lf 6789041405042750504968) (lf 8389402689) (lf 8389402689))) (node (node (lf 303139) (lf 109964249645128) (lf 303139) (lf 303139)) (node (lf 680003) (lf 16912449614) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 891797947497889800) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 9002839847275296391180) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 7674638249566820237332) (lf 2617319431)) (node (lf 97318524510351) (lf 7895981168451274506268) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062963874826322060) (lf 9371765740242601426990) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040960209) (lf 1130531059885998102) (lf 16040960209) (lf 16040960209))) (node (node (lf 95668115988618) (lf 1144003926154002462) (lf 8781713118765142343716) (lf 95668115988618)) (node (lf 65424767508519) (lf 7895981169550786134046) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 864791189248278582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775308983) (lf 1062957274601717828) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12416376981) (lf 900827139937992756) (lf 12416376981) (lf 12416376981)) (node (lf 4094074925) (lf 123156845821996) (lf 4094074925) (lf 4094074925)) (node (lf 6510338129) (lf 9298122893429356281928) (lf 6510338129) (lf 6510338129)) (node (lf 3178761) (lf 6789194527430081380360) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682631049378) (lf 117653516173379) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 47834058006599) (lf 139654889193596) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 738675560435449868) (lf 7986798631) (lf 7986798631)) (node (lf 3522881) (lf 7305586271203111387150) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3375445) (lf 8781397854696597929998) (lf 155655)) (node (lf 11745468587) (lf 136353803845699) (lf 11745468587) (lf 11745468587)) (node (lf 4899528713) (lf 9297978762848117375020) (lf 4899528713) (lf 4899528713)) (node (lf 15638257865) (lf 738668412469018638) (lf 15638257865) (lf 15638257865))) (node (node (lf 4899020807) (lf 783712101566103580) (lf 8707610882799672016918) (lf 4899020807)) (node (lf 4362477615) (lf 9371756723147742019612) (lf 4362477615) (lf 4362477615)) (node (lf 1712329) (lf 1144009971320078382) (lf 1712329) (lf 1712329)) (node (lf 16577880243) (lf 891803996086911014) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 15033983072) (lf 8560181054193896308774) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 9371756724247253647390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 9371909859828724056118) (lf 1827027) (lf 1827027)) (node (lf 136905708339384) (lf 1130534362313244752) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10478164998020038606860) (lf 1135007172595253302) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523358271) (lf 138550545711156) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 9298122900026426048596) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 8781541966586139164680) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3514795) (lf 7674728318260832927758) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 139654621061246) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035269) (lf 136350985207852) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726061) (lf 1062934733740933134) (lf 15906726061) (lf 15906726061))) (node (node (lf 7453250302387237781643) (lf 136350381867036) (lf 7305658340891777351716) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 9298059818845317169180) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 819754093462863924) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205973) (lf 1130512369932877872) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 99516339626117) (lf 954857689941966892) (lf 8560181059691454447664) (lf 99516339626117)) (node (lf 16711688377) (lf 9371846796239801221150) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 1008911876090347584) (lf 15101305045) (lf 15101305045)) (node (lf 2089087) (lf 1130537662861443182) (lf 2089087) (lf 2089087))) (node (node (lf 122606218043535) (lf 1008911876090257472) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 138551351017536) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 1130481580922486792) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 6051198665889813790732) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 6789140490831622602772) (lf 10000343173)) (node (lf 1433647) (lf 98966515908636) (lf 1433647) (lf 1433647)) (node (lf 15906463941) (lf 9372080991117006307372) (lf 15906463941) (lf 15906463941)) (node (lf 13503584176538450182190) (lf 1062934734143586324) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3154239499) (lf 900806791725080606) (lf 8560172045895129923620) (lf 3154239499)) (node (lf 134702859460773) (lf 9372080982320913285148) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164807) (lf 9298113875234985246772) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386390102) (lf 1130517868027969592) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 12282224791) (lf 95662746656814) (lf 8781587036667273412678) (lf 12282224791)) (node (lf 1466539) (lf 9371954882630858309662) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1135043458425126976) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 8559928836122088685576) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 963880277192015939) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 16644735060) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1044920334828765192) (lf 16443547813) (lf 16443547813)) (node (lf 3211577) (lf 9076734909961325903884) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 9076861015148939018260) (lf 4764852231)) (node (lf 105015240155279) (lf 9371720694350722990108) (lf 105015240155279) (lf 105015240155279)) (node (lf 61028331806795) (lf 7896071250339426730030) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040730801) (lf 1130538756467507222) (lf 16040730801) (lf 16040730801))) (node (node (lf 3288457229) (lf 11678277678) (lf 7674638259462424887334) (lf 3288457229)) (node (lf 93696104730989123407855638) (lf 9371720695450234617886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510256201) (lf 1116998272918487094) (lf 6510256201) (lf 6510256201)) (node (lf 140204310323383) (lf 1130538759554515012) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1220745) (lf 1008905283517022260) (lf 1220745) (lf 1220745)) (node (lf 8389107757) (lf 98967723868206) (lf 8389107757) (lf 8389107757)) (node (lf 794705) (lf 1135043458961997896) (lf 794705) (lf 794705)) (node (lf 3326217) (lf 8560081958509419560968) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 16643637315) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 7895990184446622285868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1130500272888872972) (lf 15638257863) (lf 15638257863)) (node (lf 3227973) (lf 9076473702282449567758) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 7305703364793423233038) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 136354475565152) (lf 15772016811) (lf 15772016811)) (node (lf 7047028805) (lf 7822284272944942678060) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425608) (lf 792718756098211854) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13490004101) (lf 864780749122306076) (lf 7305703369191469744150) (lf 13490004101)) (node (lf 11879702701) (lf 9297978754052024352796) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 9298113871936450363438) (lf 14430150867) (lf 14430150867)) (node (lf 13724936101522781798452) (lf 1130531060959739942) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1220629) (lf 16912449603) (lf 9076689888258703278118) (lf 1220629)) (node (lf 1405158271937331252) (lf 9371765731446508404766) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1728715) (lf 1135043457754038326) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 1062977065811017832) (lf 2072827) (lf 2072827))) (node (node (lf 103914386137229) (lf 900825483422752832) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 12214452278) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 1144050659022061652) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 8707800026287440527368) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3178857) (lf 8707754993589701623822) (lf 1089541)) (node (lf 103915728511141) (lf 1144052852273938499) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249747652) (lf 8265096202707324796972) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941733) (lf 1130538755930636302) (lf 1941733) (lf 1941733))) (node (node (lf 24740957888523) (lf 1144000075715338268) (lf 8781397866791225835556) (lf 24740957888523)) (node (lf 64325255864357) (lf 1134992876326469660) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 7822284277342989189172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664461493) (lf 1130531061630828592) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 1008913530458210348) (lf 9002947953457562779696) (lf 1237015)) (node (lf 417835) (lf 1134993975838097438) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 7896161332227578953792) (lf 16980353237) (lf 16980353237)) (node (lf 1148555360443678942) (lf 6493884492663606050824) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15100797085) (lf 1135012670153392192) (lf 15100797085) (lf 15100797085)) (node (lf 12953575609) (lf 117661166649416) (lf 12953575609) (lf 12953575609)) (node (lf 7315693605) (lf 738675560167014408) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 6051207673089068548108) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3277173) (lf 8560027921910960783380) (lf 11074117765)) (node (lf 61026049810471) (lf 10469621788) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027366541) (lf 1116991675311751214) (lf 14027366541) (lf 14027366541)) (node (lf 16040943791) (lf 1130538756333289492) (lf 16040943791) (lf 16040943791))) (node (node (lf 25840603750411) (lf 954849988058832926) (lf 8781541981979301953572) (lf 25840603750411)) (node (lf 9002857885867424759956) (lf 105563719991326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 9371909858729212428340) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204444672243) (lf 1130537659237564472) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14429905047) (lf 1008913530592428078) (lf 9076861042636729712710) (lf 14429905047)) (node (lf 2056363) (lf 95669054717996) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 1008916274136858696) (lf 15101321431) (lf 15101321431)) (node (lf 3285391) (lf 7305586267904576503816) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 136352864206915) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 16644751446) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 1130534357481406472) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 6493920524759159963662) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 7231862349700968775702) (lf 9597689991)) (node (lf 105015105872015) (lf 7895990175650529263644) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 9371810776238875213870) (lf 61028197556295) (lf 61028197556295)) (node (lf 15638077617) (lf 891802896575283236) (lf 15638077617) (lf 15638077617))) (node (node (lf 5436219407) (lf 13087801408) (lf 7231952430489609371686) (lf 5436219407)) (node (lf 135802102669479) (lf 783713201815928862) (lf 135802102669479) (lf 135802102669479)) (node (lf 189122443116616) (lf 8265042165009354391606) (lf 189122443116616) (lf 189122443116616)) (node (lf 9372063017957968232630) (lf 1044943973456347206) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 101165137297544) (lf 1135006073083625524) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953559197) (lf 11677581358) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 1135023662652096590) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 7674674271766769500168) (lf 3375377) (lf 3375377))) (node (node (lf 10847144912192639614982) (lf 963886874261880899) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 963880284776317062) (lf 9371729710346070769708) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 1130512367516958732) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 7231862345302922264590) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 9002803819577788989454) (lf 1335429)) (node (lf 26941055131685) (lf 1135030259721961539) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416009) (lf 9298023798844391161900) (lf 5436416009) (lf 5436416009)) (node (lf 16040943819) (lf 882790748645785614) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 900827138327379996) (lf 9076590800270807924758) (lf 5033271307)) (node (lf 1466419) (lf 7822284264148849655836) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 9298122879135705120814) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028083) (lf 1130537658029604902) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12147925139) (lf 17047249022) (lf 9002947947960004640806) (lf 12147925139)) (node (lf 12416639157) (lf 7896071241543333707806) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 7822320312737077985344) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 1130537662458789992) (lf 2072701) (lf 2072701))) (node (node (lf 10551960965571011592206) (lf 954868679756480547) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575599) (lf 138550679928886) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 1144050659156279382) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 9076861008551869251592) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 9002947934765865107470) (lf 4630585349)) (node (lf 130304007577741) (lf 7822131141761518780444) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249731208) (lf 8265105209906579554348) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941677) (lf 792718756500865044) (lf 1941677) (lf 1941677))) (node (node (lf 10537246859) (lf 774706001822973982) (lf 8707655926492527198244) (lf 10537246859)) (node (lf 101716973740197) (lf 8265105201110486532124) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 9298059832039456702516) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618382004) (lf 1130534360165761072) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10256777031044682629126) (lf 1144008874291871788) (lf 7674737355146901635140) (lf 10256777031044682629126)) (node (lf 1548467) (lf 9298113863140357341214) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 9371900858127027437632) (lf 16980353181) (lf 16980353181)) (node (lf 9408965512754617893054) (lf 5460875831733246869512) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1843357) (lf 1144019866924638272) (lf 1843357) (lf 1843357)) (node (lf 869299194305118384) (lf 139651399532616) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 1130500272620437512) (lf 15906709733) (lf 15906709733)) (node (lf 3408175) (lf 7305649320498383061004) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221798021) (lf 3309943) (lf 7674593213570546450452) (lf 13221798021)) (node (lf 91277957880799342247591950) (lf 16644276252) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14832672909) (lf 7822239238048180518958) (lf 14832672909) (lf 14832672909)) (node (lf 140203773485231) (lf 1130500273559961622) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911367) (lf 1008913529518686238) (lf 8781587017975575740452) (lf 96217938911367)) (node (lf 1499191) (lf 16644292638) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 1135043457619820596) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204444672215) (lf 1130512371275055172) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782210711) (lf 1135002771931029550) (lf 9003074085033454960744) (lf 118209782210711)) (node (lf 4362575925) (lf 109962706092076) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 1117009269242888264) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 7305649318299359805448) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499013) (lf 1144024264971190339) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369674949) (lf 138553498501216) (lf 15369674949) (lf 15369674949)) (node (lf 7986864231) (lf 698136016963354636) (lf 7986864231) (lf 7986864231)) (node (lf 3375425) (lf 6051207674188580175886) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134610055) (lf 3244417) (lf 8707601875600417259542) (lf 10134610055)) (node (lf 8781505959783715651750) (lf 9371729701549977747484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 8265042160611307880494) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130857723101360) (lf 1130517866685792292) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 5436219401) (lf 1597518) (lf 8781478932684030279718) (lf 5436219401)) (node (lf 135801968418967) (lf 1116988375703076894) (lf 135801968418967) (lf 135801968418967)) (node (lf 680011) (lf 1008906378532208694) (lf 680011) (lf 680011)) (node (lf 136905775554793) (lf 1130534361642156102) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286299) (lf 100060793167926) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 138550143057966) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 1144031961552699470) (lf 827427) (lf 827427)) (node (lf 3195157) (lf 8560172030501967134728) (lf 3195157) (lf 3195157))) (node (node (lf 127005338427527) (lf 1008922877850550356) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 7896017206044386557996) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1062934733606715404) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 8781388847497343172622) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 7674593210272011567118) (lf 155653)) (node (lf 8486322024707295297670) (lf 1144030862041055299) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 7084369473998944649260) (lf 57729796874311) (lf 57729796874311)) (node (lf 197919140266056) (lf 698140415144149006) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 13356032135) (lf 13087506460) (lf 7305658333195195957270) (lf 13356032135)) (node (lf 1450033) (lf 8264952078723155656732) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 1008901980485697582) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 1130500274633703462) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 15033172003) (lf 8781532975879558823974) (lf 1204243)) (node (lf 9076653869361651925158) (lf 7822230222052832739358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 9298113876334496874550) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933496) (lf 1062963871671484496) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478020865789331144716) (lf 1008913531129298998) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 116560312827956) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 139654620758094) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 7674737322161552801800) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3473755) (lf 8560117990604973473806) (lf 1597575)) (node (lf 59926672416781) (lf 138555109433468) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 9371846803936382615596) (lf 128107132035271) (lf 128107132035271)) (node (lf 1639370194860933164) (lf 1130517865209397262) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 13624254603) (lf 1008895937198424092) (lf 8707908120375079010326) (lf 13624254603)) (node (lf 12148170899) (lf 9371810766343270563868) (lf 12148170899) (lf 12148170899)) (node (lf 7852433429) (lf 1135043457217167406) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028069) (lf 891809487940616219) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147925125) (lf 900814494413422636) (lf 7674674293757002055728) (lf 12147925125)) (node (lf 12953526453) (lf 7896107270340352737310) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 9371846814931498893376) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054572732) (lf 1130537662727225452) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12819095695) (lf 963877535526600768) (lf 12819095695) (lf 12819095695)) (node (lf 17114325175) (lf 117660629778496) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 698134917183275016) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 7305550241306580729868) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3211631) (lf 7674521155976508391444) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 9371657643955939688476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772246155) (lf 9371954890327439704108) (lf 15772246155) (lf 15772246155)) (node (lf 69826438324303) (lf 936833944576983060) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 774704907278172292) (lf 819741998096760862) (lf 9076626836764408348708) (lf 774704907278172292)) (node (lf 134702591025317) (lf 9371954881531346681884) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986667543) (lf 1144013269854961716) (lf 7986667543) (lf 7986667543)) (node (lf 69826975260727) (lf 1130511270958104632) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12282159251) (lf 864786790463569966) (lf 9076861041537218084932) (lf 12282159251)) (node (lf 1564843) (lf 9371909846634584522782) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 1117015865775882304) (lf 6510338079) (lf 6510338079)) (node (lf 211114689265728) (lf 7231763262812585050120) (lf 211114689265728) (lf 211114689265728))) (node (node (lf 319523) (lf 954873077803057219) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 17046683726) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1130512367248523272) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 7674728317161321299980) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 8560081965106489327636) (lf 4764803079)) (node (lf 105015240155303) (lf 8264916049926136627228) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062970472298791052) (lf 7379562416274619760686) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040960177) (lf 1062934734277804054) (lf 16040960177) (lf 16040960177))) (node (node (lf 95668115988614) (lf 1144001175226966046) (lf 9076861023945032040484) (lf 95668115988614)) (node (lf 65424767508503) (lf 8264916051025648255006) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510272597) (lf 7822284278442500816950) (lf 6510272597) (lf 6510272597)) (node (lf 140204310421719) (lf 1130533261996294212) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237129) (lf 98966985883700) (lf 1237129) (lf 1237129)) (node (lf 4094074909) (lf 16644407340) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 9371909869724328706120) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 7231916385199915925512) (lf 3211529) (lf 3211529))) (node (node (lf 1026915284114751620) (lf 123151745400899) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848834) (lf 7084333445201925619756) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 747682759690207244) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 7674521152677973508110) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3424597) (lf 9076545759876487626766) (lf 286727)) (node (lf 11611234443) (lf 136353804738646) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 9371765739143089799212) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016101) (lf 747682759824424974) (lf 16712016101) (lf 16712016101))) (node (node (lf 4899020805) (lf 810737553593761820) (lf 8781397859094644441110) (lf 4899020805)) (node (lf 4362477613) (lf 7084369465202851627036) (lf 4362477613) (lf 4362477613)) (node (lf 1843409) (lf 7896161322331974303790) (lf 1843409) (lf 1843409)) (node (lf 9224480056519836713138) (lf 1130512369261789222) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 2031779) (lf 8707755006783841157158) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 7896026205547059920926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 1117015865104793654) (lf 1827019) (lf 1827019)) (node (lf 136905574121656) (lf 1130537660848177232) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 85837127663780156267462668) (lf 1135007169977540662) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 139650057355316) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 9371909876321398472788) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 9002902895471056437256) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3162467) (lf 9076680867865308987406) (lf 1335443)) (node (lf 97318390292645) (lf 139654620758083) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 1135001672419491884) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484331) (lf 1071941932995690510) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155085) (lf 136349911375900) (lf 7674593222366639472676) (lf 1155085)) (node (lf 8929043885775664726162) (lf 9371846795140289593372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206597) (lf 8264961099116549947444) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641205941) (lf 936845489918836784) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117108525670533) (lf 954857684640227372) (lf 8707755012281399296048) (lf 117108525670533)) (node (lf 1116998273120780468) (lf 963857187447881758) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843421) (lf 136352327385152) (lf 1843421) (lf 1843421)) (node (lf 8523800687) (lf 1130538762373087342) (lf 8523800687) (lf 8523800687))) (node (node (lf 8191210140077751713934) (lf 136352328081472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 139650862661696) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 698139315229851656) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 6493920523659648335884) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 7231862348601457147924) (lf 11074084997)) (node (lf 26941189316623) (lf 100066027552796) (lf 26941189316623) (lf 26941189316623)) (node (lf 13624713357) (lf 7084360467899201519662) (lf 13624713357) (lf 13624713357)) (node (lf 13503516619794991923246) (lf 1130533258775068692) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3154370575) (lf 900827138461597726) (lf 7674737337554715590692) (lf 3154370575)) (node (lf 134702322458773) (lf 94568603549726) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 9371900851529957670964) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086116386258998) (lf 1130531062167699512) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14429708439) (lf 954858789453594670) (lf 9002947965552190685254) (lf 14429708439)) (node (lf 1466523) (lf 1135043456143425566) (lf 1466523) (lf 1466523)) (node (lf 8523604047) (lf 1144050657679884352) (lf 8523604047) (lf 8523604047)) (node (lf 3219847) (lf 8707502788712033533960) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 963880284506996808) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 138552693194836) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1130531058946473992) (lf 15369543845) (lf 15369543845)) (node (lf 3277113) (lf 9076861010750892507148) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 6125057705276382412822) (lf 2617434119)) (node (lf 131404458762415) (lf 7084333436405832597532) (lf 131404458762415) (lf 131404458762415)) (node (lf 61028331806791) (lf 8265006131814288850990) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906709713) (lf 792723704772952100) (lf 15906709713) (lf 15906709713))) (node (node (lf 5435940877) (lf 13087653934) (lf 8560081975002093977638) (lf 5435940877)) (node (lf 93696104730988573316399126) (lf 6715398556030482104350) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054145634376) (lf 9371810780636921724982) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 140204310192311) (lf 936857582399258694) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1515669) (lf 1008905279020490804) (lf 1515669) (lf 1515669)) (node (lf 8389107741) (lf 100067235512366) (lf 8389107741) (lf 8389107741)) (node (lf 15101321425) (lf 1144050658216755272) (lf 15101321425) (lf 15101321425)) (node (lf 3358987) (lf 9002803816279254106120) (lf 3358987) (lf 3358987))) (node (node (lf 30239724199943) (lf 138546787237955) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023060679) (lf 8264925065921484406828) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 828747552983023628) (lf 15638257831) (lf 15638257831)) (node (lf 3260741) (lf 6125057700878335901710) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 7674638246268285353998) (lf 1106053)) (node (lf 15771984011) (lf 136354475016259) (lf 15771984011) (lf 15771984011)) (node (lf 4899512329) (lf 7896071249239915102252) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 1130500273023090702) (lf 7449976939) (lf 7449976939))) (node (node (lf 109960357789828) (lf 864776894858919964) (lf 7674638250666331865110) (lf 109960357789828)) (node (lf 12953460911) (lf 9371765730346996776988) (lf 12953460911) (lf 12953460911)) (node (lf 16309199059) (lf 9371900848231422787630) (lf 16309199059) (lf 16309199059)) (node (lf 13724936101522781667380) (lf 1062940781927301158) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 46732801187861) (lf 16913031292) (lf 8560226090190170095654) (lf 46732801187861)) (node (lf 171527639580724) (lf 7379562407478526738462) (lf 171527639580724) (lf 171527639580724)) (node (lf 2056403) (lf 1144050657008795702) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 1130533264412213352) (lf 2089211) (lf 2089211))) (node (node (lf 8117414155484147122316) (lf 900827140743299136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341871) (lf 117659958689846) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 9372081013107238862932) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 9076734907762302648328) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3211625) (lf 8781541969884674048014) (lf 872488965)) (node (lf 97318390243469) (lf 1144052856904466556) (lf 97318390243469) (lf 97318390243469)) (node (lf 936859236700815496) (lf 1117009267363840044) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676909) (lf 1130485979774369812) (lf 15906676909) (lf 15906676909))) (node (node (lf 1946263557) (lf 10940039198) (lf 7305703376888051138596) (lf 1946263557)) (node (lf 64325255864341) (lf 1144000075715428380) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 8265006135112823734324) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664330421) (lf 1062946279485440048) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832446984211) (lf 136350985904172) (lf 9076861030542101807152) (lf 47832446984211)) (node (lf 1007659) (lf 1144001175227056158) (lf 1007659) (lf 1007659)) (node (lf 14832803997) (lf 8265096213702441074752) (lf 14832803997) (lf 14832803997)) (node (lf 1148555360443678910) (lf 7231754255613330292744) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1581215) (lf 1135012667535679552) (lf 1581215) (lf 1581215)) (node (lf 12953575601) (lf 123158724870216) (lf 12953575601) (lf 12953575601)) (node (lf 7852564549) (lf 747682759421771784) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 7674521151578461880332) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3162487) (lf 6494001592850987663380) (lf 13221601413)) (node (lf 61026049777679) (lf 116558702215196) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832771213) (lf 9371756733043346669614) (lf 14832771213) (lf 14832771213)) (node (lf 17114718439) (lf 747682760361295894) (lf 17114718439) (lf 17114718439))) (node (node (lf 43433863667727) (lf 963857187447791646) (lf 9076689887159191650340) (lf 43433863667727)) (node (lf 9002839869819446395028) (lf 109961766567966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 1117015864970575924) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775538391) (lf 1107986671322202139) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100615985488019) (lf 136351120121902) (lf 8707908152260916215888) (lf 100615985488019)) (node (lf 2056347) (lf 98967589650476) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 1135017065582280776) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 7674521149379438624776) (lf 3293443) (lf 3293443))) (node (node (lf 10773132750418740527108) (lf 136352865214536) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115941660810297348) (lf 138552827412566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 1098963530357309448) (lf 7986815079) (lf 7986815079)) (node (lf 3473723) (lf 6789068429939049660430) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 7305649325995941199894) (lf 10134560903)) (node (lf 131403384938639) (lf 8264925057125391384604) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 900815588220796974) (lf 61028197523471) (lf 61028197523471)) (node (lf 130857723298000) (lf 891802894427799588) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 3288440841) (lf 13423108168) (lf 7305739406784581795878) (lf 3288440841)) (node (lf 135802102669463) (lf 7822203200455068467230) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 1117002670965063734) (lf 761939) (lf 761939)) (node (lf 9150697582724241866934) (lf 1130531063107223622) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 237595) (lf 1144013269854871604) (lf 237595) (lf 237595)) (node (lf 16980123837) (lf 117659421818926) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 1144030862041055310) (lf 876645) (lf 876645)) (node (lf 3408145) (lf 9002839845076273135624) (lf 3408145) (lf 3408145))) (node (node (lf 88859811120685952352403462) (lf 963886881576763476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 7084360466799689891884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 936833944040112140) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 7305649321597894688782) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 9076590795872761413646) (lf 1597573)) (node (lf 59926672416811) (lf 1135030264486920288) (lf 59926672416811) (lf 59926672416811)) (node (lf 7047028745) (lf 9371810775139363586092) (lf 7047028745) (lf 7047028745)) (node (lf 16040943787) (lf 891790796242771982) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033287691) (lf 89620667285532) (lf 7674737329858134196246) (lf 5033287691)) (node (lf 3691421747) (lf 7896071240443822080028) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9371909855430677545006) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 1130538757541249062) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14295408787) (lf 783720904101576748) (lf 9076734924254977064998) (lf 14295408787)) (node (lf 136901614297269) (lf 8265006123018195828766) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956932425629850) (lf 7896107289032050409536) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389566573) (lf 1130538761970434152) (lf 8389566573) (lf 8389566573))) (node (node (lf 10551960982613777399830) (lf 954868685058244672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 139650191573046) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 1135043460572610656) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 5460875833932270125068) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 9076734911060837531662) (lf 1409392645)) (node (lf 130303739076749) (lf 7895918118056491204636) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1117010366875484204) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 1130504671472320532) (lf 16980484325) (lf 16980484325))) (node (node (lf 11610988683) (lf 783715955963707422) (lf 7231952429390097743908) (lf 11610988683)) (node (lf 99517816152213) (lf 1117010365801742364) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151127) (lf 9371846808334429126708) (lf 5839151127) (lf 5839151127)) (node (lf 9150688575524852891828) (lf 1098975076504469552) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10256777044238822162438) (lf 1144008871808360492) (lf 8560181070686570725444) (lf 10256777044238822162438)) (node (lf 1548459) (lf 9371900839435329765406) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 8265105220901695832128) (lf 1826911) (lf 1826911)) (node (lf 8523849825) (lf 5534662808028219293704) (lf 8523849825) (lf 8523849825))) (node (node (lf 1843393) (lf 1144021520621748288) (lf 1843393) (lf 1843393)) (node (lf 565315) (lf 14362001486) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 828747552714588168) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 7674584201973245181964) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3342711) (lf 8560036929110215540756) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 138548935098396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906414733) (lf 7896026214343152943150) (lf 15906414733) (lf 15906414733)) (node (lf 140203773452463) (lf 1130511268676403222) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783713206178758790) (lf 136350381883422) (lf 9002947946860493013028) (lf 783713206178758790)) (node (lf 31339772796967) (lf 138549069316126) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 1144050656874577972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672183) (lf 936856485035114564) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7896026205551422750854) (lf 1144009971319988270) (lf 9076861061328427384936) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 11543363628) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 9298113886230101524552) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 7674584199774221926408) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 1144024269602144328) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295801989) (lf 139653010145376) (lf 14295801989) (lf 14295801989)) (node (lf 7449927751) (lf 639588121155059724) (lf 7449927751) (lf 7449927751)) (node (lf 3408193) (lf 6124994650483552600078) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 1335363) (lf 8781388851895389683734) (lf 11208351879)) (node (lf 8781442908838841073806) (lf 7084360458003596869660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 9298059828740921819182) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130857454665904) (lf 1044925283906158628) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1225005487863463944) (lf 14228676692) (lf 7305793449980110340134) (lf 1225005487863463944)) (node (lf 105015642742935) (lf 9297942726354516951070) (lf 105015642742935) (lf 105015642742935)) (node (lf 614427) (lf 136351656296502) (lf 614427) (lf 614427)) (node (lf 136905775554745) (lf 1130537660177088582) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1302683) (lf 954863182198366262) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 139649654702126) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 136354475016270) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 8707745983091911983112) (lf 3277077) (lf 3277077))) (node (node (lf 819750800901554310) (lf 136353669611587) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899528773) (lf 8264952087519248678956) (lf 4899528773) (lf 4899528773)) (node (lf 1621353597059760200) (lf 1130533258238197772) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3342663) (lf 9076536752677232869390) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3490127) (lf 8560036925811680657422) (lf 548869)) (node (lf 1400875) (lf 1008923970718318659) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 7896026213243641315372) (lf 44535120453641) (lf 44535120453641)) (node (lf 197919140249672) (lf 1130485979371716622) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 7305658333200028598407) (lf 774708756574732316) (lf 7674593214670058078230) (lf 7305658333200028598407)) (node (lf 35737416622125) (lf 1116991674103791644) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223433) (lf 136351119425582) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 1130504672680280102) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 15033720928) (lf 9076680881059448520742) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 8264952079822667284510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 8265105215404137693238) (lf 2056413) (lf 2056413)) (node (lf 136905708437688) (lf 1130533262801600592) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10478164980977407000588) (lf 136351656992822) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 123157382692916) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1144052852273938510) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 8560181037701221892104) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3539291) (lf 9002839848374808018958) (lf 1204363)) (node (lf 59926403915789) (lf 138555109113923) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 963864884029276204) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980484331) (lf 1044920335231418382) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476787339) (lf 1008892084880957468) (lf 9076861016248450646038) (lf 11476787339)) (node (lf 16308936883) (lf 7822320292945868685340) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 1144050656471924782) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 891809493645049904) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408773) (lf 900827139401121836) (lf 7305793455477668479024) (lf 14295408773)) (node (lf 136902151184565) (lf 8265042151815214858270) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241820701) (lf 954868679756595264) (lf 6241820701) (lf 6241820701)) (node (lf 1139548160517701820) (lf 1108015261108060268) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14966579343) (lf 1008911876090232867) (lf 14966579343) (lf 14966579343)) (node (lf 12819226783) (lf 123158187999296) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 1130480481410842632) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 7674485122781442850828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3244399) (lf 6125057704176870785044) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 94568469331996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415749) (lf 1135043457082949676) (lf 14027415749) (lf 14027415749)) (node (lf 61030076637231) (lf 1130517865612050452) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1171471) (lf 864780749256523806) (lf 7305793448880598712356) (lf 1171471)) (node (lf 134702591025301) (lf 1135043456009207836) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 8265096207105371308084) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975162423) (lf 1130512370469748792) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14429642899) (lf 900827139535339566) (lf 8560226107782356140102) (lf 14429642899)) (node (lf 1564827) (lf 1117015863494180894) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 9298167925027583557696) (lf 6376054863) (lf 6376054863)) (node (lf 3162371) (lf 7305550239107557474312) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 954873085252239432) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 117661971955796) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 936833943771676680) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 7674737324360576057356) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 7674737328758622568468) (lf 1543626759)) (node (lf 97318524477583) (lf 1116987276057215004) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970471896088716) (lf 864786791201767470) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040927441) (lf 1130534358420930582) (lf 16040927441) (lf 16040927441))) (node (node (lf 783713206178758790) (lf 11544059948) (lf 7231916401692590342182) (lf 783713206178758790)) (node (lf 30239992635415) (lf 1116987276191432734) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167561) (lf 7896071254737473241142) (lf 5839167561) (lf 5839167561)) (node (lf 140204310421687) (lf 1130534361507938372) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1515671) (lf 954862082686738484) (lf 1515671) (lf 1515671)) (node (lf 8389107765) (lf 138550008840236) (lf 8389107765) (lf 8389107765)) (node (lf 6510321745) (lf 1117015866312753224) (lf 6510321745) (lf 6510321745)) (node (lf 3260681) (lf 7305703361494888349704) (lf 3260681) (lf 3260681))) (node (node (lf 1026919682161262724) (lf 123158389325902) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98530627489893313900199942) (lf 783720898397323308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040927463) (lf 1130494775330652172) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 8559964868217642598414) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548871) (lf 3539285) (lf 6789194530728616263694) (lf 548871)) (node (lf 15772000427) (lf 1135024762163740739) (lf 15772000427) (lf 15772000427)) (node (lf 5436416069) (lf 7379562415175108132908) (lf 5436416069) (lf 5436416069)) (node (lf 15638241481) (lf 1130494775464869902) (lf 15638241481) (lf 15638241481))) (node (node (lf 1188989884648439812) (lf 819744752848519196) (lf 9076545764274534137878) (lf 1188989884648439812)) (node (lf 1369129474381430828) (lf 7896026204447548293148) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101206729) (lf 8265096203806836424750) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 936839992360697894) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 2031811) (lf 8781541983078813581350) (lf 14161207443)) (node (lf 1515577) (lf 8264961087021922041886) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 9298167919530025418806) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 1107999867945271376) (lf 1024123) (lf 1024123))) (node (node (lf 10537312397) (lf 1144014369366499382) (lf 10537312397) (lf 10537312397)) (node (lf 4228309023) (lf 105565330604086) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 1117015867118059604) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 9076689871766028861448) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3195235) (lf 7674737325460087685134) (lf 1597587)) (node (lf 97318390292621) (lf 139654621323390) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 1144008871808450604) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726061) (lf 1130534357884059662) (lf 15906726061) (lf 15906726061))) (node (node (lf 1946263563) (lf 1134992876326379548) (lf 8560036937906308562980) (lf 1946263563)) (node (lf 1482805) (lf 1008892084881047580) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 7379562419573154644020) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641074869) (lf 1130517867491098672) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136348821) (lf 963864884029186092) (lf 8781541988576371720240) (lf 117110136348821)) (node (lf 516139) (lf 1008893184392675358) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 1135012667535769664) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 1130538762775740532) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302685) (lf 136352327295040) (lf 1302685) (lf 1302685)) (node (lf 4362543153) (lf 13422411848) (lf 4362543153) (lf 4362543153)) (node (lf 7852630117) (lf 1130484879457419272) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 7674512144379207122956) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 7305649324896429572116) (lf 13221568645)) (node (lf 61026184060967) (lf 105563585773596) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832771269) (lf 7822230230848925761582) (lf 14832771269) (lf 14832771269)) (node (lf 110621361574202983892762670) (lf 1130534358286712852) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5301854223) (lf 89620801503262) (lf 8560181053094384680996) (lf 5301854223)) (node (lf 6936804533563976614036) (lf 95668115193886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 8265105214304626065460) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798700558169410289718) (lf 1062950677531951160) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12282159239) (lf 954858784151855150) (lf 9076734941847163109446) (lf 12282159239)) (node (lf 2056371) (lf 1144050655398182942) (lf 2056371) (lf 2056371)) (node (lf 6375989279) (lf 9372081002112122585152) (lf 6375989279) (lf 6375989279)) (node (lf 3252619) (lf 8707529810309797806088) (lf 3252619) (lf 3252619))) (node (node (lf 1400995) (lf 1008916274136809539) (lf 1400995) (lf 1400995)) (node (lf 11953940565910847266882) (lf 139652204838996) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9003074085041038983332) (lf 1062934733338279944) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309881) (lf 6051198666989325418510) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4764917767) (lf 3359103) (lf 6493992586751244533782) (lf 4764917767)) (node (lf 131403519221903) (lf 7379481341585722294300) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 1116998272381616174) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906709681) (lf 882795697320525860) (lf 15906709681) (lf 15906709681))) (node (node (lf 3288457225) (lf 12215148598) (lf 8781442903887011250214) (lf 3288457225)) (node (lf 105015777091751) (lf 7084333437505344225310) (lf 105015777091751) (lf 105015777091751)) (node (lf 189121772027976) (lf 900819986267308086) (lf 189121772027976) (lf 189121772027976)) (node (lf 9372063017957968363734) (lf 1130517868967493702) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12416360585) (lf 136351522775092) (lf 12416360585) (lf 12416360585)) (node (lf 12953559221) (lf 105564793733166) (lf 12953559221) (lf 12953559221)) (node (lf 15101305041) (lf 9372081006510169096264) (lf 15101305041) (lf 15101305041)) (node (lf 3244301) (lf 7231952413996934955016) (lf 3244301) (lf 3244301))) (node (node (lf 10846928735012479320070) (lf 139648916504654) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118210990497927) (lf 1116988376642601004) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 882790748511567884) (lf 16577847527) (lf 16577847527)) (node (lf 3293509) (lf 6493992582353198022670) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 8560081961807954444302) (lf 1138821)) (node (lf 8633859947400709554314) (lf 136354475827296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 8265006130714777223212) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 828747553117241358) (lf 7449960523) (lf 7449960523))) (node (node (lf 1138699) (lf 900809546141335580) (lf 8560081966206000955414) (lf 1138699)) (node (lf 12953460909) (lf 7379562406379015110684) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 8265105211006091182126) (lf 14295916691) (lf 14295916691)) (node (lf 13724904574675183108148) (lf 1130533259983028262) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10182981046450943836164) (lf 17046986878) (lf 8707800042780114944038) (lf 10182981046450943836164)) (node (lf 171528109367350) (lf 864777995108745246) (lf 171528109367350) (lf 171528109367350)) (node (lf 1728667) (lf 9372080996614564446262) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 1071984265065775208) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 105564055650368) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 123157516910646) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 1117015867252277334) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 8707908112678497615880) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 9076689875064563744782) (lf 1409359877)) (node (lf 130304007577765) (lf 86871887822876) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044945627757707400) (lf 9298113870836938735660) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2072813) (lf 738675560972320788) (lf 2072813) (lf 2072813))) (node (node (lf 3020136461) (lf 13087522846) (lf 7674638258362913259556) (lf 3020136461)) (node (lf 93091568025198314593337364) (lf 9298113862040845713436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 1116998272784269364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513108) (lf 1130533260654116912) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 47832447049751) (lf 1135001675037114412) (lf 7674737348549831868472) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 8265096195010743402526) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2072797) (lf 1117009268706017344) (lf 2072797) (lf 2072797)) (node (lf 1148555360443547838) (lf 7305541231908302716936) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1843359) (lf 1135014321366990912) (lf 1843359) (lf 1843359)) (node (lf 12953559217) (lf 16644636744) (lf 12953559217) (lf 12953559217)) (node (lf 7852564517) (lf 1130494775062216712) (lf 7852564517) (lf 7852564517)) (node (lf 3506477) (lf 6125057699778824273932) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 7231871355800711905300) (lf 11074183301)) (node (lf 91276186993368266130636814) (lf 117658213859356) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906513037) (lf 7084369475098456277038) (lf 15906513037) (lf 15906513037)) (node (lf 16040911023) (lf 1130494776001740822) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044522893318) (lf 1008895937332641822) (lf 8560226089090658467876) (lf 81605370723245044522893318)) (node (lf 9002857884217955877012) (lf 10603839518) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 9298167918430513791028) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775538359) (lf 1107986671658254392) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118208171532435) (lf 136351119335470) (lf 8781695128555888640080) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 100067101294636) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 1144024264971239496) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 8707538817509052563464) (lf 3350935) (lf 3350935))) (node (node (lf 10773348923200854310916) (lf 1135017065582231619) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295834821) (lf 139652339056726) (lf 14295834821) (lf 14295834821)) (node (lf 7047274567) (lf 1130537656016338952) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 7305577264003856629774) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 7674584207470803320854) (lf 11208302727)) (node (lf 131404458745999) (lf 1116988375568859164) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 7822320302841473335342) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130857723297968) (lf 1130512369127571492) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 5435924489) (lf 13423370312) (lf 7674674288259443916838) (lf 5435924489)) (node (lf 100617327796375) (lf 7895990176750040891422) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007711) (lf 9298059833138968330294) (lf 1007711) (lf 1007711)) (node (lf 9372063017957162926262) (lf 1062958374113345606) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 253979) (lf 864791188510081078) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 123156980039726) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 1008923970718318670) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 7305793433487435923464) (lf 3457297) (lf 3457297))) (node (node (lf 100617059360903) (lf 1008922875703066708) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 7379508371979579588652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1044920335097200652) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 7674584203072756809742) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 7231952417295469838350) (lf 1138823)) (node (lf 59926403964965) (lf 1144037461594194016) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 8265042159511796252716) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 891797947900542990) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 80396297311661228071944203) (lf 85767142006812) (lf 8781541974282720559126) (lf 80396297311661228071944203)) (node (lf 3691405331) (lf 8265006121918684200988) (lf 3691405331) (lf 3691405331)) (node (lf 5704933397) (lf 1117015864567922734) (lf 5704933397) (lf 5704933397)) (node (lf 136905641320629) (lf 828759098861748272) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117108525670547) (lf 810742501865848876) (lf 8707908129171172032550) (lf 117108525670547)) (node (lf 12953526455) (lf 1116998271307874334) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 8265042170506912530496) (lf 6510321749) (lf 6510321749)) (node (lf 114852565098911132447113276) (lf 1071986464089030764) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551960982613777399822) (lf 954868679756505152) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 109964048269376) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 1144050659827368032) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 6051171644292049518604) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 9076842997451894620174) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 8264852999531353325596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175328513094792527882) (lf 9371909854331165917228) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104127590573) (lf 882790749048438804) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10537246853) (lf 783713201077731358) (lf 7305739405685070168100) (lf 10537246853)) (node (lf 134702322573477) (lf 9371909845535072895004) (lf 134702322573477) (lf 134702322573477)) (node (lf 6376054807) (lf 954862082686828596) (lf 6376054807) (lf 6376054807)) (node (lf 9298262528114529304756) (lf 1130537658700693552) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256777044239291965446) (lf 810743601377476654) (lf 9076689904751377694788) (lf 10256777044239291965446)) (node (lf 1548443) (lf 8265105202209998159902) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 1117010368217661504) (lf 6510338135) (lf 6510338135)) (node (lf 8523849793) (lf 6124958618387998687240) (lf 8523849793) (lf 8523849793))) (node (node (lf 123158188507292) (lf 109962102161480) (lf 123158188507292) (lf 123158188507292)) (node (lf 581699) (lf 15033172046) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 882790748243132424) (lf 15638241477) (lf 15638241477)) (node (lf 3506479) (lf 8781388846397831544844) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 8781397857995132813332) (lf 1006706695)) (node (lf 91277957943850287122137102) (lf 139648446742556) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472298791108) (lf 8264961095818015064110) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1144045712696983726) (lf 1130512368188047382) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86871016292486) (lf 136350045593630) (lf 9076734923155465437220) (lf 86871016292486)) (node (lf 34638441930775) (lf 139648580960286) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108003719927611542) (lf 9372080995515052818484) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775440087) (lf 1130517868833275972) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1237141) (lf 864790095440904244) (lf 9076870070726705397868) (lf 1237141)) (node (lf 4362575901) (lf 116559775957036) (lf 4362575901) (lf 4362575901)) (node (lf 1144037465621446814) (lf 9371900862525073948744) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3547567) (lf 7674593206973476683784) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565637) (lf 116559171977294) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 16913465468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 698139315498287116) (lf 7449927719) (lf 7449927719)) (node (lf 3440961) (lf 6493929531958414721038) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 734173611149213724) (lf 9076536757075279380502) (lf 13355835527)) (node (lf 8781505959783715651726) (lf 7379508363183486566428) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 9371846805035894243374) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 129757943038128) (lf 1062939682415673380) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 1225023080049508360) (lf 14362001443) (lf 7674728331454972461094) (lf 1225023080049508360)) (node (lf 135802505322663) (lf 9371729702649489375262) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608356753915930) (lf 1135007169977630774) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775456441) (lf 1130538759688732742) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269907) (lf 963870381587324982) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 105565196386356) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 1135030259721961550) (lf 843843) (lf 843843)) (node (lf 3162391) (lf 8781532959386884407304) (lf 3162391) (lf 3162391))) (node (node (lf 1035927981531652258) (lf 136353670520916) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 1116991675177533484) (lf 57729259987013) (lf 57729259987013)) (node (lf 197919140266084) (lf 1130534357749841932) (lf 197919140266084) (lf 197919140266084)) (node (lf 3162443) (lf 6494001589552452780046) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p31983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2416d806100c6019402e91d923ba42148f2c1cd03f9477616d800923b247728f0c66b2119477602e82db238e018403191ad2112022c8ee908f0bea122c87851d982be47648e191e0a34f04648d384ee8f3f218c3cf51e18116018c032805f00ba400c7eb81cd040a128c2f985ed206a2b5481851d980ba471c1e3808b00c6017c02e800f000246b48e18fd1200e128c2d58ad507aa402c3f485f10e9a0fe440b91d3897613ba8e1c1a301c546fe04591c0a36b158427851ad884a1e962f590f08eaf1d5c3d251a18116019402f805d039a09a413390351fae128c56a91e32061458e0c080aaa0cb402c831c4a315a90996132826106ad2b5600780010b56174c301919d07a91dbe4248818817302a406f4009879a0b6c07a80f700c2018c032805f01120174004876f01723f640d1814d15aa40bc80bc3c707e53f667f28267210d2b560d191e5200902e605c90948edf06bc07a808b00c2018c032805f00ba1dbc56a829316b602dc5284ad581721faa3b7c3cd01160184031806500be022402e876f15aa479480b4ad5879a022c031806500be022402e81a3029a479480183c7084a0fe480385d123411dbe07a808b00c2018c032805f00ba419405cc1a3029a404c8e58ffe8013418c1e680f501ee022c056806100be017400480b70ede1584296848d08c2110c06f8fe502be02e47ec476f879a0b6c045806300ca017c02e81bf0a721dbc8f081bf0a720f34045806100ca017c245867108ce2ed45cf8baf15aa10f48b1854123d1405e8428fdd084a09bc84491c121191dbe0df853902f60184031806500ba46fc80b87eb02be065419c833d235a1dbc87851ad801e002c00091ad20c143c61e383f4a02f06fc030806300ca017c80b9065a12642048e98fdea02f14e40bd83cd00c6019402f808900ba057c0ca8339067a0d048f290e904f617c429c817b00ba0f1c21283f909a6135c266851d0886037c80b400985b603dc05680090a5a0f34031806500be017424691e08fd7424c1e391d88edf17c43a7c5f904f502e625191b48013418c16d80f501ee022c056800f001200040df817b030614e405c91c30ede1d3c3f583d30b5643c41be819502be0a4c83251e5839a47da832c06100c6019402e91bf2126420483291d7878e475a878c06300ca017c02e90f0a0cb01848f29065084a057c84b50f1837e14e41e690f123c3118422180df205e47d480250f189162d6a832d1e5084a128c8325063836a02b404580f701ea43c40328061052a4784831805d07360b6c03191eb23d9418e030806300ca0174894909521d60f1c2fc83f902be12ec80e9062a3db0174032806300c20b6c0de829523da47ec1ba848b183e1cf461151fb852a47ba8fcd19b1c2547860328061052a0e6c16d806300ba47848f5c371041608fc0e591eb077547de10185ed0bf210da8f5c16723d54786032829505b6018c02e91e1225243ac8fac5f923e7073410151f18a8a153c61451e180ba0194031806100be0a548f8833d068247cc84990811fbe0f1c2fc827523c20fd28f9c05d05b60e6c2458c250cb209fc39c80df0ab2009c0ae51f180ba0194031806105b60a548f691ef87360eea8f6c16711ce47ae8498811210147a623c91e78eb61e5a8f2c3cd00c60194044805d21d2073421b91e38bda080a878c1b501ea03dc04580b7037243c452851bf801e002c000909502be418c8d6c4a3022e46fc1e850f180ba017c032806300c20a548788fdf202a404c7ff83c723c543c602e806500c6018416d829501be009c01491ad21d64204874815d084a135c87691dd21e146b602e806505b60a5424588112251407625191aca02f407480b51e3884a17e41fc901709ae40768ee901ca3c3426421291c1212d477e38a8738a3bb17548d051db84ce3f828ecd0932102475e2fc83f4a3ab17dc10151d3884a09d484b91c1213104b6096811f0061049e08e812700614746105827ea387003c00480010172470c1e851cf8a6212ca25cc531097147361e383f8a3970f1c8e4c5f907f1471e0e685f9040947163f488630f95470e3f588570edd47062e991a0900321c440051bf8fda1df6424877ca37b1a1435b51bb8a5a11828d3d1a70ef521ee42b887aa37314bc1bd91b78e261c9a8dac00f000213cc8d483d0a367218c3f448118bf2080a402c87110211d6e3ad88048f6721a43d947618ec2200423e47598eb2204a8d8c7ef10521e8a8d7c371231d46b6007800107a246ae27791a98fd2469e4318816a34b1f1442f8788a3471c5439a51a1801e00042d583d3233f180c8cec7e910c620d28cdc17d0302037a8ccc20b04f5465e2c386f0a32b45a443551938bde1bc28c8c1cf03a20d5a8c7c20b0489463619e827aa31701cc04a801701bd45ee1c2917aa3131d6c3bb81008f0f1f743bcc8690f0d1d763ae8778a30f0f241e5851ca30b0dac2949166a307020c1fa5181854645fe105837706ad45f60ba8529031145ee14e82eaa2f317241ef51778f3a1f8e43087a681c7038c00f80e48ebf1d7c3f147c18ebe1f0243ac25d10ea1ef642787bc8f7321c43dc5175892612d2433c86910cd45ce3ed879190e21e428b8c8770f3320ac3cc486f90e221ba8b7c377048145b62c2916b9066218441651698eba1e328b3c175016e062c8b2c1010eeb1e1c4348774a2c705dc2a283890339) (ReplayFast.packedGroup 6 0x9a42f98200801f003407a806500be09cc80981cd00ba09943a99031040207f42c382f105fa0bdc810806500be388470f808b02be3f5c831800f220e40a41ab8ff5223a08b40f2426580ca003402f82731c42387c07a9013039a400417882f720420994032805f02be3f5c00786732061003e045806500be418c88390291fea44742e6800ea003003407a806500be09cc8098009039a022c032805f00ba057c0b391a120522e445cc8203085617dc385427380ba068c3e682728ea707342f6820084e7019400680f50ea6002404582729fff000421585bf093a0f7a56ac5d30c0909ce0b3912302be41847558ea700ba068c13881cd2386037c13a8273002e009c897815d06020bdc89883571ffe44ac80091a315aa06fc3968489177540061bc837d03c242d481982b1224e10ac5c04fff9d563a9c8319107224e42d42e68fd183ca46040f34ad586e20dbc0f0872d216a0ac45c6475380ba068c3a987cd84ce0392138c0a704e203723a9c4bb001a002407a808b00ca057c0b3815320c2407489391c304e609d40d181cd00ba037c00b91e300ca44bc89190611d563a9c0e6805d2256441c85a85cd1732080c0f281e70bee45fc15f870889a71f243e687490ea6215441c82cb8d9e15dc30140b9804e037a006d00901ee022c031805f05962b54802816702be416c00680b8895b0aac1ab40b9834643dc1e3805d23860fe406f826b04de161c2cb85f50bd6005c0139119222a05748838305215a0a8c0f3400d82ce43dc0af905b0976407487f84cd09a612ec0d18e911d1e01748e180df0172098c13780170052147488c84ad08b2445c30f900d078e441c00690ad0d0217342d183ed07bd2b56804805f00c62b540af8fd11ffe4002803c6af0e11400602f80631c1a383c1e3808b00ba46b487383f9200e40042f890649fff402402f806315aa057c7e88e0d1c1e022c02e84bb203a439c8004ad580ba068c06f8029004e005c16591c304de09ac8d6816702be40241e380090116018c56a83f907e605742c385f5083e0c1415181e71ffe43cc87c91c121f53ffe82a8fff2202417481990aea0ab441482f903321653ffe7ff91c120ad3ffe883906321512b5602e91ad02ce135c0a9870b17310b2e0af9009078e03d407b808b00c6017c02e90eb20aa3ffc25191ad21da2b5480e90ef09764762119c5c900b608cc16581e8801f08cc0f2400d8ba6003c00686150b4e20662c2916b0c09002e3a9881909dd0006005800122360c52804c5f9078e017480483f8a06716e4007800109460ac41ea91c5062940262fc8153039a0174101473b8e2a1cea416c839099f21243e6400985b603d407b806100c6019402f805d0012133c4168fe3212640cc842482d85b60184031805f00ba20b484a90871fb2471a416c3c705b60184031805f00ba40248418e5521023f7472b841f07e6113c87885870be217d4846908f0ce2422c41680e501c2069c00b80a923d9443624983de905b018c030805d235a4224045824b10594026030805f00ba17e48e391eb23b64242267c2db01ea03dc031806500be017480484cf205e44a4884903384ce4792267d00900c6019402f90332006470c07a806300ca402481990e90012133c87e44d5878a072c02d8030899f018c032805f200609bc887824b03460b6c045805d01be009c0ae84cf09aa444c338910d105a19cc88544cf85b60174031806500be400c0d180df004e057400b80b904de443c1258e8d1d16022c8fa910b23fa133c889882d08a244328fec44f0a3947d61e2842b0b7e113c8f6c3df225b124c28e5103857e0b2c1ab503385b601740e681fd201203d4032805f2206404c125805f00ca09a48199034a23b022c032805f00b601647fa91071fad40ce0e682db0116019402f805d040617dc2f69037206220b43389032a20f0ac4883510384ce09d41259102a23704643bd87caa20f003400085d30b5a47b2881c065201203d40049127225e068c0e682db0116017406f80b9004e05748f180651d563a9c16d805d2256446c88184d5220d440e881851ca237133c883d131105a11448965103839a140c8ea84d8a013002416d80f700c6017c02e9009238e440c8e19004a2070b6c8e391c32002383c70690e7883e0f1c1f984d3099a113c223851ca01347d4125800901ea03dc045806300be402487f90eb200a068c13791191d223a3c16d805d01be02e4013815d09a6135c266911d0a3a116488b882d201b4454805c4210f4912b624e84ad234e0ad488d50098496022c031805f00ba3ffc8739001083e022c031805f00ba46b487890070be217d4805900d105a19c480450e784960b6c02e81a304de037c05c91ad2336009c0ae84d309ae13348738451089e147474c8e931d3a20b474b50e7a20a4404883882d0ce2440a7ffc3c721ce3a0c7ff8e85083e068c06f80b921e20fcc00b858709a613341ef85310a3947d616d805d23e9469e0058001234d1dee431877aa3ef21844214e2f9c5e38b428e51ed8c0607643cf8834a3d7107c878482d8bb6003c00685a70c2a180c4198749105a210c2c286c50c95477641487eea3b317c41fc400980120b6c07b806100c6019402e91d923ba42748e39086a3bb03dc031806500ba057c8ee91e52211477607b808b00c6017c02e91c7200a416c0d180dd004e057425d901ca3b3)) (q (ReplayFast.packedGroup 6 0x20a4334882f0ffa1eb486d92350c2a1a042c25237849a07c291ac3bf038a17940f983eb05b612ec37a52338496039a918c61521b548be33490daa45b0c8c5e95229875e0c5a90fc3bf0bc213041f5520784d21d4a848c05d243e3d7403c807500ee433483b90910812481a859c1c52165481e1df84c3240e0faa90fc41d21b2017490f8085010642b483b85d924524144915c0372437486c0475229a44e05b486052278bb20b8488990572419487e02e90cd243e023c2eb921aa44b1fcc911c86124431d8c047521fa19a00dc82885d7077e0174873883310c21fcc1f584c3243b057c83b521b8ed61f6441e8600a43308e41178356a42f46cc3fa521590521eb2903c7fb240e17f2909c50d08bd0f4e22e90c900760f4a908c5a721b216ac907c45d219148362d38602a41717bc37c92098b32197a903c8291075481630183e9200a20ca8fac03723e9480e11c8193213d480612781f0a3ff0ef42da91fd89420f528fac15f20a1196e378865b0b4540a685b80ef205147b61df81970ff21d9c1f3808f019e45ac814d0871fed13861e384232051137e26f850b09c147ae04291d6a3c3124c26e51db8d0a17242d151c782d641428e2c4a307a947068919127027945e61e29178a37f018409e8005011d46861749112a2d700e401a8fbca25f0efc1f5813b224f43ec3fc51238bc2131c1f5511da1ce019488dc83b011e44664148768861717d403c83f686130c241a1830aa22f16f438086129fd3070c7f451158d6e0a9c35d5113838a4412888c1c505c607cc887d0570c09443639b865ea2170714883c1f120bf417c04751058bb201b40f946fd8d0a1bf437a5101878e0fc287fc1c5020e0b840f9813d21fb1eac87dc8490f010b6603f83f485ab0b6419d82d49023021440850f9829a156c26e4cb9a1ee32e41b58bf4a1ef0d841ad835d180143ce87990f58e861d045f150f397b61cfc5ee50ef8a0e14041d28736a1db1b7400750eb8396014c0f046c1819e034456746bb8d82162c35d50e9891214b423447b5909e1ed2873c5d70c0542ce3d387f303e2034483250a1841209720f4c5cd03d1427e05080c4a1330e841815097a32200c284ac7d9107942462eb85d92211075e0e1803f044e075a847c0a101b91bde34286bc8de71bcc2c986f68fd70e6c3f547c790be1f1a846c6f10dde0c0426d508b892a1a32844c7f510a3218c42850878142037a842c1cf041a00c2841c2e303e5420601185a2a0cb17941f4c3bf07d1418e1df807107d5214e4248852a0c307342f985a2a0bf1f8c3b1505d90c61d923e1c8570f85416e300905983e2415e3f18832a0ab1fcc43087628173008405c5033841609e2406c85f101940a602783dea03b168c38b86890a39403602c83dea0130ef41e943e5877e0f92802c8610fe54006284851b08c13ffe0e181d688230ef42d5841107a53fa615885ad008607627f3c5ab0826180a3e4c3150f4e21843e44fe18d6a1c927efc14d0ab606b239cc55d07561ce27eec53107ae11827ecc7150ab21bb439b4fd7a3460bcc1404fd182ee0e4c06a819e9cab1844245867e90871ac435085a28fd7082c148827e8f9b1c541cf87388e9b1d643ca47278a6e1c9a3a4c7130e4a1c9c34285c30b45113e14a86768857072c02685cb058a079a1f9c0270042156c06f42fd8eca0bde009874d0e950996041826484e71c5436987370a161a32132c3c709ae17d41fc41fd87521cea054c5ad03ad00260e682f10405000600080610012019407a90930152427c07b866b213902a600080610012019402e8063210a03d4849805f1fc6099c3a98643039a08040fe85f721421cb40078be101170c8c385400f874a468a004c00101ea03dc030806300be01740049095210e3f641314009800203d40308063001242048f0806300120004030805d00be3f748d690891cae39541e3800f01ca03840d38017015246fc841841f089e43c41f9851d0b0e4432007c06300120004030805d235a42242e980f52102022c12591bf2106107c33890f1211617d430a85a7211e181c419874910860036396864a80130034000800900ba017c030800f04c717e4116c1cd0401003e13382691fd1003600485f9039a000407a806100be01747ef909904ea0802004c05d039a17e4100800904ce00042fc808b00c2017c02e91ad21e23f9c20f91c11fc1002600080f500c2018c032805d0fd646b420f9097237e4242000c0f501ee018c032805f00ba0034000902f225244240d187cc8003003407a806300ca017c00790e920060004887826f23850006006806300ca017c007900303460174072800d00c60194007800102ce43d2000c0f500c60194006800f21d208b4004808b000108ce2b081be8003018c032805f2006068c02e80df0052005c1d0806500c63a34745815f20b200048858233215617047e842338056005c031806520660ac47ff90fc800300a400b806300ca418c88390fd215617340f3806300ca017c801826307423a3474582af054600041ab84a504664442116c00d00c60194007816721ea08b402e805f00ca018c006800f2006068c072422d801a018c032805f001e400c0d180f521d20024045805d01be005c013802902be057482c84bb203a43f45c8842b2216441c85585cd05260792007c00d01ea019402f805d039a09cc809800f206a) (ReplayFast.packedGroup 6 0x461e3861107e9000e008884d0d9a000c86086ff0e02437c86e86830bc24334946808f0eca1dac43187d90fd2207406b45e1a43e13042f087fb1052216c365872d245d1b36031805f252e42b2001c003219a4a34008808f0ed220a43d6873521be1dc436690ac8ee3071484146cd8022000c866928d011e1cd486f876b0fb221742f583c7109a0734101920705b6436c36690770c224912366c4c50e5a1b3239ac76b0fb220743b288630fd24a3437d90dd01af1cd48ff925e80072134032826b21be000c42590ac8007213413590df00ca07342f6929904061d4c9078fbd05b6092c93a923d1fee1fec3f987f71052218442b87cf0ec620543b88065062e023c1d68003006e035c8288197031e13048da81be84d7019494a90ad0bca09ac7de916b01d2442c7fb824b24a909ae2f28065250a17940328e7b1cf202848fe927b04d6023c0198005007600dc8f690c920a241dc1e281092406425a94ac5e900ca0734101875305b60c0493a90770fe61fe4261886110921d8c3c091bea49b0b8c170924d21bd4a167fb90b310c21d8c942484b85c6212c91d52558bca0efc031808f0ed61f643fe83eb0986448e8e19076a20f068c83b484d802242dc07780f51fee3ef442686ff21be448c866928d24aa42b40e280630bc6441a92bc72d049e2df292ac5eb039a4952891c011109a1bfc86f8065252a42b4891816720ed213692b90cd216e4a3494e907700c22134047529d81ea3ef494dc0ef24a23fda93bc7e90946218c40b84f2a4af00448e990df218242dc07a8fbd01de3fdc032929524ee42b492b87faa3a7430485b80f51f7a03bc7fb80a10df643741d7929b23a60e6c1dd819106de0dc4062805500a2432482884a1056a12e45c2529b8c222e7a8e9c1b5211d189630a86249097212c3d7464b838a19a486d85df04aa18548e981f50c960b6c39586f0a48f041c09e40118022018402f800120ee3fdc9288fbca0bf417c0f9401180224334923928d8bd60f1c946529981ea03a485b9297a41e3fda923c08f00224334426c76510c61fa4426520f84ce1d4a426c5eb078e2134923401180224a5c01d920f22d5193e2ca859700610046032801121be436432790ad224641dc8fa9296a4f707143b488290f5a49ea94bc01100ca4a5c0475123877e0ba4891923b242b48543fd5297a1be1dac425c7d90ffa49aa327c01121be178403292950ea6481c125923d24ea436c3fd86151052212c396864ea52b07340328e7b1cf242dc07780f51fee3ef405092770fe621843b19295006600ec01b90c920a20f14018845b089a042c28e81a720514a56032808ea4ef0efc891907724a3068c8434011802219bc928527180c6023a928c011216e4a4492890cd24e249da949c7e910c64a063b2808ea4e349448668011252203d47de80ef1fee39ec73c882f24e24322928c01125224944940529181ea3ef401d920ea5034a048565251839a019400885e9011e1dac3ec87fd24a2080a947c45b089a147291cc5df245d004691c90cd078e17a4008928d8076491a945c4cb0a39004691c90cd002249de856806324c6023c93b90c8a4730044856806321b24a0485b923900c64a14860928782da023c01b9050a50b018c943528181de03d47fb8fbd24fa4a0486043f387e6147293ec0f51f7a03bc7fb928524f94a26125910aa50f023c942c00523da4a0e8fa9076a3db179403182e1098604f48978781109247b2940d27d24ff00dc925527d8bca018c0e29107a3fa092c883527b83e249e612580e0802317a40e68011219a080c9318301219241dc01d8061011e49de3b288630fd22132938c84d0fd2218c3b2808f00c2099483b484d80764022417c5bf084249c2008c1cd21b217a41df80650402080c16d830120ee00440478005098604f43c088490ff249d41f590b70bba03bc86d82751fed00461258065077e17a43b2876b0ec6218c3ec8861105e1ff4426877f24ea42dc07780f51fee3ef413a90db0c2a177432583eb0e5612ec84386ef032e1a0409c80110b0949d6903923d21b617741f45271814207341e2805507be00c422d844d092e49c2939c8630fd247fa938c51d034e037a937d263219219bc2d890d8a4cb19a486d872d243e13043fd92650d9549b636985a2a4d7019490f42ff85f20bfc1ab52698fb22172933c66f216d4996414885a90ab218442a500ba0164322931c5eb084249862df8612a4bf16fc864523182c641428fec0a101c108be028818f014608bc06251d38d0216143349230a01b212c32647358bd61cd421090c9077a00ec8fe4735878e0fdc8e9849d20190bbe86f8e7b039a080c17786610e6a494c86d525d838a018c841c5e32105496e179820286330ebc18c5259877a00ec1ea46f78cc219bc37b90daa4af0b8c41487ad247549561918202a4a71cb45f05251a43e437c1df830120ee130c1f585dd0cc2436a927c16320ed1bde12790b6858f0ef401d83d523fe128c37b90dd058e4142926c4d720ed492e0b69050a01b128425290c9201a4142924c7790f25491e864842107e9417682e87e8a48b054c1fb5243832604c2368c4f10e821b36368857d0d99490601d91fe8def00ec1ea91ff093a43742de86f6a47f07142f182e903e548f6903826721b611d47fb523b838a17940f952398bd217940e283bf0eca1dac3b488630fb2))) (q (q (ReplayFast.packedGroup 6 0xfc486f85e3098a105468490ff2192437482885bf095e0f7a1f8c8570046005488b8f5d21ae192c2f583c700060fec73d8e79082a43242df83df0a620fc426584d10daa147422085a287e3192c1e390d700060fec1f851c187f60fd288bcf5d220f000c86b91070b7e105486451078c96435c2f5800307f6184a684c0630bc6441a42bc64b00060fec3d290d6908f435c32585eb078e000c1fd8845810a0fd2325c8471eba05c44238f5d2182211403b90ad00ea41dc32590cc908f43342058002907f218c41f4845a19a000c1fe90c907f6102c4178f5c8f930b8c3e48770905f013c04a47ef90ae211a3e8c2250b621892325c5e500e2130c2ddd0ff238d0b1e43887d1066d08e63c088490ecd000e86b800300ba08e4042808300fe42b483b8ff7038a20bc16386ff0e02437c86e82e90bc6131434186cf10b2217442487d90f561e0c8f181f4858f20bc03f8ff700f23d740419077010a42b42f5805d01de42dc93190c90b760fbc16390df05d2131433490db0e5a34240078d9a858f0ef433790d90b620b1c3f787e910c620a43d488451062192a2ddce7b0c26445c2dd90dd21b21c742508d6b1ab614cc390482f810601e404290ad1eba430402e807f1fee41dc012882f01de48e485b43f18bd60fc2417c2e1038a17ac0f987a70f56218442487630f02023c8df803b0976432421083f08473000c86b823902e220ba814c1070946011408c482fa1ae20bc001500d838a48da805c6850ddd20be11c8167105e42b411c805d20ee3d7486685e5077e130c1f587f310c21d8c943485b806e023a417c23900ba020403e8ff720ee3d7486684c301de42dc334866f02da436c86c90510bba11d411d8615020e1fec8978829019a403211cd0cd047201dc85685e5218201d483b82e1077e017480546d1898620ba11dc5dd08ea0fa211ccf5d219a017411c808100f642b47fb815f0bca414401b910b049a095491790b684733d7486090cd00ba0054010801f1cf639e483b902902e610d426185bf105e42b403e91c11fee03bc07490b71f7a063c11780c5047208ec1eb844d02620abc8e990df24d60b943fd87f3105221843e7885b102a1b4418951d38bda008c01286fb05fe0b440ff868b04d2187c2d1482f877e20ba8e0d0cd20ee130c7ae8023002a007c73d8e790bda01f47fb80ef01d242dc7de8669031e08bc86d80c508ea08e414981ff05fe137c6bc5083898e0b948e05029a0ee3d7486090cd077e01740b984c32052433483b84c300ba005400f85ed00fa3fdc07780e9216e3ef40c780c5047208ec84191d321be137c93582e50ff233c442481f70f0231e48f1c0cd027d474e86c8e7b0df61c9c86e871d1771420e86c8e7b0c2616f439390dd0e3a35aa814d0ad105f179441786cd85c248ea001d0d700063d748da80031eba435c0b881652182433436690772052130c037842f2192417c8e3502985b60b8484146cd8d9a01bc04a801b009e012c8649051205242b426185ed04060b6c82f51b5878e17ac21483f4a247073440851078ee21a0c859c6cf24d21eba84bc6e30611420e85681cd23c51cd60388734a0bf041c251813d09de1e0c3ec881ca053430417085e500de0efc805c4c307d61fe44248781027a041c8e3484d8dc6137a425c3c507bd20be90a83ea8e97423c7fb46f780920252366c16520ed15ee217926085df0114251810707aa04f4072c7e701af21843bf4003a1ae000c07280d70e0243742d785b521b2432422e8fbd01ea499a06bc0e501ae000c946857b0ae60bbc8568063011e1da441487ad03e21bdc86c85b120150bbe2f581cd1022498c17990c90b620bbc86c40e5a182039406b80118bd60042072c0d7251a000c0728fbd00024a6404790ad0ed220a43d685e10ee241dc36690de81cb000c06b80e520ee49bc94d90b68d9b4a342f583c70af615cc26b83f7084243242da90dd0d0a1bd416d8301215a018c82f40e58006035c94685770ae6018404787650ed61da443187d910521fa442e87ad0bc242b493790b701ca437c26282e50d9d17862bd857304d70b840f940e581de3fdc06b928d0bd60f1c00185a50af239ec73c81cd105e43242d885b521b2437434285a301ca414425183d081cb03bc7fb8051031e18bc84f40d781ca4334032826b0dfe1c0486f80d721b909ae86090cd000615dc2b9826b0bc2437a135d0c101ca433413591d2826b11d432640e5a19a1b3407290c124fe0194001857b0af215cc04787650ed61da43b188630fb220a4430874b0ffa1eb41f5884b215a42cc0f981f11fee092c93d8097002604d4891484ba4ea1d4a072c0030aee15cc0728005006e414442590ad23da4872425c065252a499486f40e580ca000c2bd8573011e03943b590ad0fb21d4c3fe92748e6b487c90a877081cb0194047910b0ed21d8c125882910c21eb485981f31fee0b8488380e48d9b433403280030b4a15cc04490b701de03d47fb8fbd01421cd4860884b215a07342f680090d9a184a425c0f51f7a03bc7fb80a100ca15cc93d92868e6b000c86690b701de3fdc07a8fbd014201942d285770ae602242f090df0bd249f485681cd0406184c18086cd886a41dc1e28055098640a40188197020a44ba2f0c065243e13043fd87f31052218442d87630d9e023c172928281af487c26087f310c2205427784a52495) (ReplayFast.packedGroup 6 0x39e601380c491df17c4878485d80f2475a3f9c3a123011e363c6833710561f5a3e7c1a301b91e9e03b81628f071f643d74203821605ac101878182e2042a3bfc1c515aa093c82c4769802e0382269c1c5049e416a17ac55903f9080e8288003219a175c8608203215a1da42694203a19a000c860840920a2175c1df810b039a01dc3b49077020e130c17a83eb21be1fe42fb88490f02491c16d82028ed3059408540ab88860f140e681f904d2098413385a30156117430f44d3a0ee130c87f445b8c32168a1fcc0451fce467416543df8ee20f4e82b86028603073418091d485eb0efc8414239839a0bcc2fb81fe82c7073422d410b9eba000c20e80079eba08e4856806302160bd4828924f047242b400185d90c0a000c7ae8163047242b42ec81c5097620d4419883b10c6218441487e90efe1e9c3b481f1011e092c003800522d60f4c09d42f59eba08e485680030bb239e211cc2f50216058c25d82391eb90b2e1de85ab2389081601d808e8217058c08590b71eba0bd4165805d00c6018402f90ad20ee3fdc0e685f904ce08140ad8001211e3ef2165c3df02be058c00190c105ea3d7483b82cb21be134c2fa83c70f9e0fe400188470f0643223e7c2f500063d7483b8163097620cc41d886110521dfc3d3876904d646fc85686fd85b6448a26bc197037d134e86081cd215a493448686e311dd0f7e17a8f5d0006058c828885b0ed61f6441e817309ae437c2ea860485eb3d740018163097643341df85d700ca0fac42387fb0fe64324414886110761d8c906808f21b211748b5416387be1f3c0b182f521be1f3c1ef8f5d20a2134c86682f1215a018c3e78f5d05ea437c82884d323064332269c065243e415442d42f58f9e0f7c91883df0f9e0bd47ae800309a643342fa80830dfa002486e90ad0b521764031922a89a70194269885a8f9f41dc1ef885d215a3d740309287000617643b587690fb220a441e87ad0c0646842d490df0f9e437242ec3df000617ec88390cd0872130c5d947cf80061f3c85685d90ed61da43ec88290ffa1eb488982db0dfa17d48668857877e48023e7c5f705e61bf21efc7cf02be0f7a423c03b1047446c7f343df9eba0f7c8568063000617648f147cf9eba4304001907700c20f7c85685d9221e09aa165c4c505950f7e1f983de8f07000c301920d0b52436486e91db0c322b5486d43df9eba4304866806507be41dc8ec84d38006175c42b43df9eba433403280030bf610e408590b70da2130c85683df18f2099c1348ff721b611d46a842cb85ca134c2ea82ca8e97129c1eac3bd07a90fc60e281f284d707142ec826a87bf092c00185d7077e3d7403283eb0fe621843b187f510c61fa4047800522d644bc1e9c3d3032e03343a543d39eba000c90883d32121042e7ae83df07e2042a165c83d10ba0b2a1f8c00309760fc48668239215a208c20e92870006176420e88568473000c20e81cd10220bc416d823920ee134e3ec876b0f0646fa1fcc5730c0d08e642e883d00060b6c17990df0baa0b2a085cf5d07be12ec1f890cd00061074860810b20ee135c86f85d50472448c8568063222108e600184bb07e24334860810b20ee135c86f85d5083a0b6c2699228821712ec1f890cd00061074030810b215a07142ec924d244e07cc86c87a72522488a085c06109760fc48668003083a073440882db047241441fc808f021600ec86443f985b61da441487cf245108e6030885b0472491a1f8c003083a0efc2eb806507e20faa1efc0031eba10748f6884710460f7c83b82f1215a0fe43d388610ec6216c91842f1839a0bc21efc8230006107488390ad0bb20fe43d787a70fb2218441e83de87f3000c2ec83c721ae474c1fc5107839a204417990df098a48b2423d1ed078e000c7ae841d0bf64304423843b239241dc04191070106000c13290df0baa472c88890aca3b347d404751c9878e4764856808523914766001841d244e436407a845d1f79460e0418037078e000c047876b0fb220f456a91d921b5211e7ae800323da0f1c20e8bb3108e41dc041815f07ee41442fc8037215a018c8c14847878e131486f85f5108e0fda900c4c307d547b67ae90cd00ca000c2eb85fb087210745d984c320ee057c8f1ce7920a1474e2fc85f1215a436c8e0c1c52401460e1e38003011e1dac3b487d9105220f43d68ad521ae436c2f883f6a20f018c8e490aca1af000c042807f215a435c7fb482380c6441c0e690ac902713fc409885f1045441e0318061215a41dc178c2f11021435e2ec900ca12b01fc8e64e7b8b56174c3004e79806e023c42bc76b0fb220f430248458b52439a22dc5f724b50fce04291ca821701641e281cd1cf639e407780f51fee3ef403e80a10062116c226810b07e5192e84a876a87e3000c20685d70ff61fcc414886110760f7e3b1808f2522483486c40038c96000c1fd90d70bd60f1c42b884500da0f7c86b83f10dfe437c2f181c505d21c0486e8683098a1b3c42c88490f5607ca1f8d0d70c9617ac1e3800307f6441c1f88f5c89a3134494551178bd634261e391c090af460c83b484780fe03bc7fb4845a1ae192c2f583c700060fec42290ac899701b487f43f58a6212d21efc64b21ae17ac00183fb078e0f7c1f8c07907e90f7e42390ad2182192c1e3800307f6435c7ae806310ae0054041907705c2)) (q (ReplayFast.packedGroup 6 0xc2e0019075217e42ac1708d510cd2434c12a90fd19de31d41d0830a9aa303cc85a46fd8dfa01dc37b809a90d3130483f46fd82e2437424f809b02ca05ac37e8fdb1f9e3fc47fc8fed220a3fd242fc4c309951bf600186fd20e221a485f46fd90be354423790cf209e1bf48554d519aa2412c26190aaa0af1fe487d9246a0970b8482b90cf209e1bf691390770df9217e83a904320f241b42ec8fbd04924014839883308ba483483d455f85c2415a255d0bd20960924861449f8006127c00184ab21b601e442c90588957026c024800302d6437442f85bf109614c42438483095612d42858571177d12ae0018483090e12ac5df81b715ad12ae00190dd0136012442f85bf109614c422684ab212205940b88e0b01e642343348483090e42dc066855f0376155430390830612402a846c4032169420e024845d0cf6025400f82930189402e641813718b1157e0cb8d770abe321409b8659075233ec185c30b0505382e03b80949ab3142c2b846078bd21bec805430b86960c0a04dc09b02ca000c24f86071fe63f6c1858ff5098605ac7e784a31c1635627cfd21707d5382e2988e098966144c23049c980ee3d72434c46f098635422b1c4c3098a435224fc86900f22164841409b82ca181c7ed8f9f211a000c04d8ff921b23fd4261816b02e23f3c7f890c11fda0b7e2f284ca81373f6c7048e0b06163fd41df806f0986175c4e483eb0fea1fe487d876f09e2158c2b3816b02e23f3c7f88107007a491c09d82f705be13bc04d819f093e33c63cd84fe86173f6c03c830b07ee3ff47f682e9098a33c46b083230611430603b882e8c0f437484681650006442c23790c08c0b181c2b98604a217354486080ed220f130c7d9510585c2130c3f450ff838a0b8413581f30f5215e417b50fd88e211bc86950df895e45e286ec079202d43262b584f2a11b000c84690c921b2436e2018ff4a1b301e442c50c9a1b201e486450d9a11a216486450d78aba06b2866c5550ae143260018403218303b47dd50918806424285bc40320e94236001908d00f2217a856c44322c542467398e770a39004e87d8012a11b000c80b885e9f7303cc0768fb88e8f1d1c3f3508ba33a416a841c419081e432a83bc45d21a141962ec81f0a0b716ac300505988323fe282bc82d20a348544314ff78e1a1a143854fd79fae20b27f0c5a90c0d3f7e16d86f89fb3142c25a4fd78ffa3f463c181f09ebb09a4438c5f3045921a62078403218d21863be801290bf106420190ce87ef17e41fb48598bd60fda055c1810155213e03892348cb717bc32d48498bee4232422c06f225d20c6031910a9057103488e4829874a3f5a413c36922cd134e2ec84d28eff17643bf43df8bb20f7a09ac5dd02691f2603187c88da301c43684825881221122f0c06d0bc120861e291da8d9b01c436640a9838602a240fc7131fc106260ba8188833305dc0cc419f82ee067a38fc70f0e3d07560e181d483b3070c0ec418b82ea062a0c6c175031906160ba8184830f05d40c343cf877a0f3a1e8c3bd07a1201e188917a834305dc0d0419d82ee06720cdc177033507d60e281f483df07140f743eb877e0faa0f8c1c503e11cbe388872e87cf0efc1f347e588263d723cdc7e50f351e3e3f2878e8fb320ac403476b8fb21daa3aac8290ea9206e414881a8ff720a43fd4777909e1dda3e2c85f0f891f4e43487d28ea321a43a847d590e21f5204fc871013d1ffe4248858887f218421f474790c21d1a2c2c8310b0913fe41384fe8faf209427f47d5903e13fa3e9c82109fd10fe3ff843e866f1f5c19b476d8faa0cda3a8c7d3066d027e3b6809e80271d4400947478e8e004a3aac75500253ef62f2807108de0fa2684c5f1220108ee035823a90c701c491d430b878e0c2a41ec40b24d50b661e382d883d3072c0f445b38e2e422a0ebc5b303ad20b60389064903b05f47ef47278e261c9a408c54f1fa109c603e8270822305fc088468d8e2e1a3210bc1cf042d1cce38a87328e6f1c5439b41ff839a07fa0cac17b0329079e0e581e683c7072c0f141e58396079230fc7190c3d1c9638987248e471c4c39147218e261c821fbc3c707ed0ab60e882ac83c3072c0f041ad82fa06b2394c7130e510c0604083008f5f01f49074781874a3f6239cc7150e711bf685590c70bb209222ddc06b00e23fb218bc34b068a0c12085c49309b1000e08581650005092620983f884071a1437c41f38bb207141e981f28007042c2dd807720ee080c03790cd0bf243c400187812182042c2dd90770406019c7fb806f219a17e410090b707f6108c86485ab04920c5a100c077039a099c1004249a0ee080c03790cd0dfa16ea101c781021616ec03b82030f5e17e4684424384860cf412445bb8f0216ea3f4c06d038a491c87e91048597104c16545bb821641dc856806d0406000c2ec90c10f5e0fec2dd83c71022042a3d7d07704060f1c085800321821fa485681c50bb20b8488287af0fb2207441e8fe70c0643242d2842309c2127427788118976131418590de8fd3042c10180790bf243c440882030216108c86480030b56073410185f9021601e4100826921b6174c2fe87e910692046408882c8fd3218c3f48f5d238d20b6085885d0405204600190c1216e080c0e6810b0846204486482db0b560c5e1d78317105a181a7aec0450595) (ReplayFast.packedGroup 6 0x7643d0877d205212fa065c073012a0fec0654135809e10bc04a409782ca08040b5906b04924514039804f012a108c8a983bf07f604fc7e6803d214e137c08380ab00de130c25e87f50ff223fc89082f721f6099c04b8134819701cc065915d0f5e448404a8429097a454a30bc30f06120b845ca44bd8bca05c40b2816b2272429c42f906a8197032c100c5d10bb2080489040cb827e12f40659158897b12f48a98073084e025225ec5d70979098613087e68acf1e7c823413f81420124039809507f6185c87285ad0ace45141e2842322a6175c3008833200a09840559121214e0734133813f23c9159e30b90e500e6012404a83fb08d2159c89085d10401185e0398049012a0fec11a81e50b0e0f64100914508d244822b3c0470b5a18042b1c8352366402225ec4bd200a02ac25fc165214d12f62d5883321cd12ae89a826f23f911a62ec905b106a20cc8d987e30fca41ac0b78161227204e485340cb81963f32231d145208201a42ec81712272416412482e120d60584853443f82e244e21f3c06310b50f46231850508d10be62f28071049e11b47eb42618bca01c43f1927903e107be31d867882ab09d4438413f8062055406e4135a3ca037416d81970281032e8458d50813b20d48d984108137032c03b809d0136472c7fa409b813a032c04d83fb026a3fec2ee81651fb601bc26180ab0ff243ec03b816b02e23f3c7f8924705b60b948f985f71ff904d61df807707f617cc8f982db02d605947e78fdb00de130c92390fb0ff202ac2b985d705de3fe42178ff2815701bc42b409d819602ac03b85ed23e60b6c116824b013610bc1fd800302d6059407680f3013a11bc0358135240e41bc3679048826b0fec001846f00d607bc1fd8fed0fea1fdc8d987ef026a130c3088d78826b41f48218135008a128c2ba83d4813b01dc2f691f305b608b4217842907f6431c8279075216a0ef402284a300ce3d74130905f05f2434c25f813f0c2e027421f84aa83df41cc82683e7098641ca09fc1071cee39d47388e7305b6417c2b184bd05fe0d6402284a307a207bc3f685670efa13fc08b878f031502ae0b8813f015601ac001846f07c2026c1fd843301e63ee485c85d707d24014419920d08ba42ea367c4c307cf415c1f3464d85460b3a09fc0cb00ee05ac05583e11eba000c04d83fb08660594035846f1fda1fe487d813f218641e482984c3248e0b6c17291f30bee438209fc46f01da3ecc23785d71fda401441987f90ffe43ec3fb87ef241a17f42ba8577027e092c326845d21c504fe035822d23ca17dc16d86cf098604fc0668c828d9f41fc43486ce9f67175c7f6900510661fdc3f791071f663efc7d581070bfa21142ba80cd0c9916ee15585b2815702ac2dd90b501e6000a4f4c2130b4518568ce86048157032c03b80031eba0be40b880aa85f3472c87e40ab800603b406580771eba026c1fd81650b7639cc73b90cf0866434c83a8fbb009e174c83d90d50bee08b48f983a104c20be417f9219032203141ec845d0156434434086d70b4e483430a89eb13d245b283dc6c3098a1c2c6bc506d898a1b3a823c8350bf93fb6035823b07ce130c83e4fbd84a219322ddc0cb00ee472a069c61d0146085a064c5e5077e01a40e28107008a0bdc06488448197026c1fd80cb085210bc0698fed1fea3fcc2dd85e502ca3f6c26183eb0ff21dbc7de44ef894613ba7dec16b09de128c7e741ef89e646a41e840d38136032c217842907f6000c06990ab215211bc035816520da130c1f387f90ede05ac27784a3208d034e04d80cb07f6000c06981ef02ca05ac7de87f90ede41ec26190b6a0f7410c25190c883df026c1fd80031f7a1fe487d8069085e05c40b2816b03de41cc82686fd8986491a069c09b019610a421790c707f6034c001430b8aae15c2069c16520ea05c40b590bf209e0b84069426b874a0d5a065c0cb01360fec37e8fed1ff23fd418585bb02ca3f6c26183eb0ffa1e0c135908c9f6f487c260907a8dfb026c065843307f6000c37e90af215611bc03585d707d24014419920d216203b422e8fb68dfb05c437e50718a5e1c8237ec0cb01360fec00190712186433c7de87f921f601a40b2816b20f2414c26186fca0e3032c04d816507f6000c84890bf20e23ef426187f90ede42de2b584f0a1230fec848883320ed424603487e3200a09ac7de9074a0f71fe43b784f08197032c857809b084642a400183fb20f605ac823507b8ad61782065c09b0846032c7fc8ff320f642360b88ff0a10717c48e6507b8bb23f9c12488331f9e1f8c0b08fdb027301b413540d3820e011425190c9077a01a40e28817102a46cc17b80d70fc60f5409c857301a607d23a3c7d50f09178693b87e4819705c406544ab8fce0f420f7d07305c242f2065c09b00d2071421183fb02ca12ac86190cb20f20ef4170816b20a6041c02284a320f607bc2f080cb0e8e0f5283dc7a90f560bdc87d80c9027112ae30288330fc605ac2ec84ab04d641cc1249042a0ef0fec30244aba186176425550598b5607ca825c5a90c053546020841099df16d41ea449f8b5e1c7434c430b8bb21794867409ba1ba127c04d804902ca0c2c7ed8ff5098601bc0b581711f9e382c7f88fed05c21794923912707d51bf6170924686171bf40018165093e437404d81710092382c185846f175d)))) (q (q (q (ReplayFast.packedGroup 6 0x4562738c0431f3601948af81d522ba174c236922507d12e462e9846d24091fbe8af81d522ba174c2d5919f03aa457425fc5ab201107560218f9b03aa44d407d915901ea3f34229914500762e442129153097e1fbc029805121ca41ac2dc809700863e6c01d84bf1c17019494947ef80863e6c0ea913501f6456407a8fcd08a6451401d8b91084a454c25f8065011e010c7cd81d5226a03ec8ac80f51f9a114c8a2803b172210948a984bf00ca457c7948f270eca1d8c8d987e3172a448403e87ef10be43926a8c05921bd2e562ef91c0972307544e4d13500863e6c077904090e31704434c2c303cd076615981d890bf16e480444258bd610920ecc5b703b121763f1900503e202ac12591c3214d07560ea8fcd00863e6c33983b890af04a4169477d8882187a1dcc0f722b10756339915903aa0ee442e91208abf410402180f11f350ee60218f9b10ae457c2ef80431f36018c89c80a107721df42af915300fe10848a2803b011e20c43b1824b0fc6037425e81a3214d157e8af85df00863e6c031846d07d2157c3fe90a70f06068c03d923303e11df63be81a300f6421a417c24b1fad1ebe03f87a48efb07ac89c90a706120fc61708b908773010c20d8f9a83ab0ee48ac80431f3607543d7912083ab010c7cd877d105e08d487280390432457c03185df011e010c7cd806300721d943b1879f0fc63ffc0ea83f10b6e0abc16d91610e020cb2417c85f105e010c7cd803300720794872485f8efa183c3068bb6905f217c417912090bf457c0218f9b00c6177c944829890bb010c7cd87af8f5e215e0789040884b109416c474b8e9645823bec0431f36106c3be44bf80863e6c2038401097d20be3d7904100863e6c33987f381e24562265c03f04423ffa25ec06d05c20fc2234c5cb03cd118e1bb918e887f051c08842ef8b820792100c0470b72025c15887f10eae076204bc4a307a9010e0b280971f9a0124021915300f2080425e915c8403010c8a9807904021744878804322a60fec21191450c0a20d48d987f28403010c8a9807908d2080425d82ef23964482177c4bb05de4372100d0a7040244840b5906b099610fa177c3fb08c508060219153214e11a48208067105e0fec2119145077a16ac89182db05de0802417c04310ba454a021d0a708d2410404b8fcd0092010c4178e0b224120be03385e5105e1ff43c186cd087d20be26183eb027e0ff425fd159085b114c8a2404387f6429c261904100ce12fc8ae85d707d61fd48d9804322b210b48a287f38fca0802021d041008603cc89a44bfa082010c89a843101e64562234c0971f9a01248538073012a0fec25f912100da11a48a984c30bca0fac3fe87830d9a44e40b7906b020e21140cb908f049607c2234c3fb084610a48a2846922b912fe03980971f9a012405081cd097e454c1e385f9224600c411683a1055205c418344bf80e605548af80971f9a012404a83fb214e3ca4793806f098617741f587f50ff646cc41d84bf22ba10bc3f7914521ca16e40239008897f01cc02185fb20b619e425f9144827f130c20183ea812f025c82087f300e602b40219135012a013c026914521ca090c1108b5b081e104c1fe9159027e45723f9c097208201cc85383fb008644d407c9159084e12fc218816b22a645148ae906b00de130c02085d71f3e0b2a3f7c5ed0b8247cc11681e70fe607920e1c5cd03cd04f61a28244812f010c07591348087010c8908077012e04f425f9145082620ba09ed159012e010c89080770832103c8ae81352289025e04b9041027a3f343f78043224201dc25f914502d641ac09e8fcd007a025c82089c922be070c8a9823b0fea46cc165882f8ce6457225fc04f085a025209ec0972082010c89089c922be070c8a9823b0fea46cc03b816b20d6012404a813d086210b48ae87e5228904f6021912100ee012404b90411392457c0e1915304761fd43cf816b20d612fc09a915d02ca05c48539139027a3fa416d90e523ca0a4c3fbc5cd03c912fe3fb84bf027b025c8208043224227248af81c322a608ec3fc90fb02d641ac083813c8fef010c8908077009202540e182db23e617b4219413d80d6130c09e41c3808644844e4915f00ee05ac83581c31f9a012404a8423085245148ae85d307f1070e021912122460b6c03b816b20d6025c8208099007a1fdc21383f7012a12ec027804d02a6451487290a7077a070c0338013820e004c09e47f7812e41043f7c0ed22b11b3e11a81e480870594021915d214e1b3c8a987e780f246d2367c16b20d61b3c04b904100d2179405584c30ff243ec92382e1087d159e05584c30017002c3fc44638846118a021c5d90d9e025c820806902d641ac02190e5009a159c89c8249228a17340f282351f9a026401e8165214e041c87f4567812e41040b5906b0d9e010c872804d0bb201a40e2842b22c212942d482490c06451441a85cd10a207940f38235055e3f3434b8099007a160c17b810702d2429a021c5d900d2010c2d685671fd202a489c82190bfa20cc3f181f104960ee414c45678bb2159a367c3fb0d9e4574204841322a6451403c882e8d9f1b3c3bec67322b11b3e1fd8419080645748a980790f4912f62148094840305ac835413fa35a454a065c8350bfd025e039816b20d6025c8ae8135228a0114065804d21ca16e40b891390562) (ReplayFast.packedGroup 6 0x3ee60a983069f6715643e64f9f815a08a223dc5c703c90ee612e83b908f5068609b872f22e206827cdcf2904b9078e2e381e29ebb1b7439b4d6f8e221c3c6b74f298f321efa73bc7b904b939d61c091b69ce719648764e718d521c923aac1f7213116163aa858499df18d431585a28f9f0dfc3e749c98a1a11922e2c5c5109521c6289846490bb04a425a48458f8e1e523e7c52f09d91db62f981fe8ed719641d4827b0ed301f413f4767892e0442384c12105a5169624984da8abf01f401844ed8c7246da265d1e708f512ae2fa9100894f49240c44425868a090220fc39b04fd103614e82c6831b04540c643b98f822022164c5cb03c5078602b81e085831d6c23c42bd8106405a15dc7770f2d0986031840b0bca023c82a83ea847716e426541a9894613cc3b780450fda025a0d1c4a3008a46ac1ea4155809a0792087c5e503e104263d1911901af0004047404384ba1ef43b6400581ae157c0aa9121000a010c8ac842522ba176408440438abe01fc06b80431f3603dc07d84ab1f99009e1d5855d0e6d00168a980d70abe009c0218f9b000a439401c81552242018c91080d70abe055489085e5004e010c7cd806310b9042600290e50b5a009c0218f9b0072035c2af81552242018c3358601226a20d4419879f0fc63ffc1449064804f157c06b80431f360fec00c840b22a5006603f88ee800b035c0218f9b000a00641fd88ef22a61034203876b22b90066013906b0aea45840218f9b01ae157c0aa912100c600648a9800511de04248ae85a90bb2015c2f891cd0976180c41a883923661dbc92091450b9a107c0f3915905861c245e0848509e104260218f9b08424514053c03b252647fa013c0050032454c06b85f10abe473425d80431f3605548908063006e009c8a280a722ba10948ac808f09461d9c3b7856b09d9029e0218f9b01ae157c0aa912100c600dc42d905d0595009e002801922a6035c2af88ef00863e6c0aa912100c610848ae813b10b5006600280d70abe055489080431f36029c8ae85c1021241ac01b81a30032009c16282c122c2043c0f281a9035645141e284d5210a028433482448353010c7cd803700c64a4a087c0431f3600dc2af801700b6043c8a24027814e45742e081e700a6009a087c2610355009e7e680d700863e6c33383b88033068c0218f9b021241ac01b80a722ba170406b85e70abe055489085e5000a072c0318f291e4e00640f382bb058a0b04013823b214d009e0178027021e1a342d1861d06ae09dc0d480e68347010c7cd810920d600dc06b855f02aa44842f280051ce220c412581a3004e1f3a0d1c0d70abe055489085e500863e6c031810920d600dc0478763200a0fac25d87e310c60b6c7388005034605720d5c4a719dd0426053915d0b82035c2f3800500863e6c2af81552242018c02b887103ce39c415e82c9021206ac3b18845011d06ae08480d70abe055489085e500863e6c0318f291e4e1f8c802886303e20fac16d824b097605740d481ab06ae187488640a780863e6c05385a520d6015c2ba82c322c2079c2d485cd228a00ec41545a5814e035c2af8155224217940218f9b00c600dc04787650ec61f8c0f8824b0b4a0b148b085a9105516960218f9b006e46cc2d280050abe1da40f340a781ae157c0aa91210bca00140218f9b00c63ca47938e71139241ac01b808f10621d943b19119049646cc3f190051076169443183eb05b612ec82591611ce6009c05381a902b939ce3e7855e814f005c053910303cd2726002855f00863e6c2ba810922c216a44158845807600d48a28fcd01421352002c0d70abe0554890807f22a617940218f9b00c601ec85389c922ba103473987ad03e2092c07181971cea001426188449ceb010c7cd840d0bca018c11dc23b011d39ce3fd80aa9ce3035c2af81552242429c36891389393035c0218f9b0cce19a4738415580fa0552411c5d91fcd1fce01b8415012d157e2af915901ae19ac4e441578b9a055a3b5c66722b11d2e02892428b4b16942e685cb0e964512004c081001115d602b85cb059a079a216c5ad099508ee3b181d5a00a02aa09dd1191076181206bc1d501ae3f340218f9b000204ec0218f9b01ae3f3401a808e83ab446441d813b22be075456a915c82af016c425413b83aa4574021841d1f35035e0ea915d00863e6c20e80431f3604ec0ea915d01ae43942d6876b22be174c021921b1f3504ee02e806100be429c928904081af1dac0218f9b01ae410402f808f01ae41048af81d522ba174c3b191190fe647dc41d913520b618048a285751f7a114c238915881af014c0e5876b0476454c1e381d522ba010c7cd80a100fe00c40829087032e208c04787630fc6035c21684bb02ae04ec853482380863e6c0308063214e44840ab91ca885b01fc07091cd049617e421647f380a6446441d87f28fdf0954832476b80863e6c0198039007600dc872914520d6114c8ac80431f3603c407d9041226a063c11a909e8477010c7cd806522be07548ae85d3047600cc02a8823228910b683291208477010c7cd806522be1fbc820823b0ffa1dac216808e8fe7457c0ea915d0ba608d40f285a50c0510b682080431f361fcc0218f9b007610b23f7c0431f361fbc01c803b006e43948a2906b031e427c22982351ce3456407d91348fdf1fbc8a28e7108a6)) (q (ReplayFast.packedGroup 6 0x3a7c18182e1161a033462e422180e601fc03e807b1b723a9c7418e59027700d402cc4c304c100fe084813b08a200fa025c0eb1c3d00fe19f835100b20fdc026823f044200fc3ce804b006629546ef8e3f085a104c3d191dd10bd295628b8509009612cc0268a551b66104c25180931761295619f817b069a2d7c523811520f62d523cec04b009a02240bd85090a2e41cc6f18e370966128c5af80b714a90fde09d805909160252110c22107ee04ea110cdd51bee00fc6f7919b1baa3c5c01f8351068e09fc71382511baa3c5c6fb8059007e0d4419f879d04c608b47138ef10c9e11d4026823f1cfa08845f34def86a20d1c13d879d01d6389a6eace8b027536ce6d98dee9b970c8c0a986e3060d23d60bf8181078a013c018413b827600fc8cd88f501e6376a47ac8f5027516b61a883470b5936ce1108e6e8c97072c0268030827737d401f80eb2336388a02cc03f00b2192c09d8dc68c97192c6d288f581f200fa43ec6611d01218e8cd8e2e8f3f1a6c346474f882a106c76e464b807e04ec02cc059007e3a2c6fb80f51b9516b613d879c88b745dc0f843f78cc60422073c41508163b6202cc10901ce198c02c841d0832371a073c059083a01641fd803f1b4a03ac6d480e70812370a073c351068e06040be80e70e9e0b6209dc0fb01ea37d202cc03f02fe060402c813b1b4a36fc26a8db3085a1e7c0eb423b806a403209dc03f20be04ec06bc03501ad016602c803e816701941f540598b5605fc0bd80b30c06092441a883b23661e7c88c80591b4a36b4020823b07aa47fc6d9849d1baa015c1668130816702cc0ebc8350c0902ce2ec85d702fe06048d9879f0fca181441d911900b236946e18db51b5a08ec0e68db300ae0f1c01840598076035c82f403f821237a40eb8eb101663a7c01f8db9006a107406b8765223246cc3cf883b00b20f141e38ea11d4e175c7f3405980b23a842d591ff10463f9c8468ebd1d0617442e98ec10b861a140e6845b1d7101660bf818109aa016473680310b5a073430185d91d0500fe0eb8eb11bd2042485383f7039607347368e83007e16b42ec88f50c0620d441991b310c6402475384231d410fde0eb8eb101663a7c08490a707ee05fc0c08031078a0f1c7508ea70b5605ac0b28e3b1cb2130c0d143f7809e01340258ea11cda080471d43e7878a0f1c21b40b38c96075c758810907ee429c0b38e5902fe06040b8816d1b7238ec0308107016600c41e283c71d4e10dc0e0c4c3139902ce6f48db9006a0d4419f817b039607040e6823f1d060f9c44188e710fa02ca325cde903ae3ac408483f7214e059c72c835102fe0cfc0bd85110302416401881cb0382073411f8e6d1d0600fc036817102da36e471d80d71106239c43e810701671d9405982f687ef075c7588de90a22145c019906b21223a0c0b18ec10c96137483f83fb08120fdc753507fa0d641fc846464b9d8205a46dc841d01ae192c84650a78826106484ccea108a23ab2848d091083a104c6dc804f1d4142462ec906b1bd217f483fc033106a20ec8d9911920fe035c6dc508f89ba4732846c5d50c0541fe027804b1d421f9471d506b8b5616b4750805b1cd9016602d80591cda3fa471d41d78a3605fc284818103ae41ac01883c51d16118283ec6a70e49218e0e68e8300e217940bf817d0fc6401405583eb1cb212ec0ae82db10c541ae6f481cb067e0d4411f817b2003239c05b88828c9f05fc0c0864e83af04240eb866d20013a2e336810883af04240eb8de8844b198475c41d7809e36e433680f71d5904261128e8b1d6a37a483e8ea1009e36e408483fb081610748354109809e36e402d8e6d006604240eb506ba0d63ac283ec5090a360f34233506b8f4a3a9a745c2250a3614248358e8aa0f705c41674e8b844a3a2c83d919b01d636a283dc51b0a1241ac6d24e8b81ea417a13ace1f04ea3a2a83cc3af16b141d60c0817d04eb09d40734841908247748045073a0e6016c0278db2a0e736fc0268e6ea0df0184923506b809e119a806c64b01ad1e760c0817d01cd089619f8351048a146c0bf85090302089475a8de90f3a39b4113900d08cd1e7628d817f0a12060426a8466844b1e748358225030205fc1118de309aa41ba835d06b20df142428d8466a0d70cfc1a8824502fe0604806c3c511ce00c23cec33f06a209140bf81811bf61e7401881cb1cfe0884473479d867e0d44122906b1d2a37ec0c0817d078a0f1c7718ef700821794038906f1cfe08842dc8fff201a1e72837c58d03c940363f1900d03e248cc715506b8a3605fc2848181039a00c41e28466a0bf06040be80ef01be376a40fc53306f6207a005c4c10016487a82ec6290c66168a82cc3cb078e136a82bc3810a763fd48db90558d3641323efc7c70fbd186e38c861b0a39414e0e781cd04f1413e2a1871102ea148c3e9504d8c62189c2d146b38d461acc2d15049887610d42f591cca08718dc23350418a463fea814c5c91aa2212c7fec0bf03293fee1b480b703153fe629a86a71feb0e043924e758a7639d27f9c12105a93fc61d482818db6156439b427d85020d1413e4fb98cb23f6a376c6ed1f713fb609184b2862f0c5c13d4fdb8752477a7ebc64904b93f3e29791b690eb192443a872e9f9b1a4415b4fbf893604427dec375236d3eee28184dc834315441cb86c90341) (ReplayFast.packedGroup 6 0xdc009817b030203ec06280a923620ffa04ec037002603ec1374007806e0fac04e8007007603ec13ac2cb0025001e044801302f6060413a80fb08ae03142028219047a1fc41f88006880b12fc16542758026005413a91b3097e03ec1654275a50206040be806500c6017c13a409d813a3a9a1ffc45708ba3ab42088ea08153004c10c823d015239b204ec01304de004c0bd8181013a115c062845d1d5a086411e8ea1082239b43f883f18eae02a204ec0551d42175c00984571d5a027482d43eb806e004c1f58ea71d7201941f8806982f6060403443f1802641ac5c884571d590fae00980fb07d6115c78443eb80260b2c01d8e7b079b16ac2b142cb88ae117476e426f8076117475042638cc6004a11cc5df172a07c412a8e12846f198c756408d80a602320e2c351068e08e43b48162827704c40b94109826605ca023c057008d032602d8046811b171c11e81e480d7095423a900b15e501a631d80c4808f08dc23d401380d63c1424580470192004c715807f00e604ea009c0c9008e004c7328075010604ea009c013019201a4771806b1e0a02342298dcf1bf600f41374013808e04246e780791dee0efc1318e95038a01a4771805d00d63c142298dfb013205c40b58ecf1c96130c170801284c70324023808500ee04ee77b840b1b9d032602382630192373c0348ee3008e01ac7828e95059638ac03f807b08a63bdc732813b1bf50b2e0648dcf021301a4771806b1e0a114c0748dfa819305f4023805d0a22145c039807700f201d47158e951dee399426d85e5098602ac59287fd019a3f42034c069008e04246e7807300ee01e403a8e2b1d2a3bdc73285e5098602ac3fa80c904df05ac725410982123a54034804704c7020473280851dee144428b84c309b62eca084c03b00d2011c02e82631d9e04240478e650eca1d8c88c808323661f8c802883b1dee49043b888231e463c9c78985e90d0a1bec427426380d20f34284851702da392c25984a317610426099806903d60d1c1a68ecf06060fc2034c069082a373a034c04700f20ff477b404780d2142428d804708cd01a60238dfb02123c4c1a8817f067e05ec0c083c509aa091c03480312336098c4778ef70812225c05b892484c738ac0e68e9506a205ec1a38f1f050609540e0c889016e2472034c04f1b9e011c6fd919b01d238aa023c1091e2601ac78284531dc6070477b88ef1e3e011c019804900a2373c72584170596174c0358f0508a6422c771404782123c4c0358f0503823bdc4778f1f0ba60f1c2298ee30b5605fc0bd81810c9e03143d1803105b2086474a81cb1c5639fc0348255008e116a0e0c1091e2601ac78284531dc616ac0bd81810382098c13780c5043208d473f804710be1fc43ab8ffe84df098c0358f0508a63b8c2d58033009240247058dce84c701ac78283ff08a63b8a0e0c1091e2601ac78284531dc60ffc75a83e106a20cfc0bd85110a2e06041378dcf009203140b282411cca136c0e083ea8213098c0358f050212373c75a826fa33603bc715426380d619cc78241098dee19cc084406b84c637ec3bd80550d9a01ac04a806b0d9a10b41378e2b0f523bdc2378351068e01dc74a84051e2619a478f828304aa100c63a440580d609bc71587a91dee11bc2028bae80d709bc71587a91dee11bc28886cd0ef6145c03588f500ea399426d84c3177901ae1fd826f1c561ea477b846f00d61b343bd842f1e26175c1f487fd0f0605f40e688cf1d2a03340f8442d8902098c6fd842d06a20cfc3ce47a98ef6098c6fd80550d9a108c03c864f21e11b366e7826f0d991e8e0bf8181039a0214018477b8902142428d845e84df1dec137445b88b63ffa137d19b00fa3a543d18eb502fa1ea413780e28f533bdc2f28071233601cc6e7840702fa3c7c236882f01c51dee1318dfb09021e8c75a877b030205f403f829301b91e8e21682631bf612041a8833f050a1e76120877b8a3605ec2848181018a015422f442d8902146c0bf8509030210b41318dfb0ef638ac3ce80f31d691e76029817b03021e723bdc2631bf6014c0bd81810ef63ad43cec23501891dee03980fb1b9d1b360788e2a8c970ebc5d0442d89aa117a131c26301ee373a131c0ed04c638aa1f5c17f0302192a17bc2c309690b7e2a8819e84c701cc8cd423f8a220d1c8ef42219d5a11b47534119810a098a08bc325077502be18182e116d90166430811880971b6c26c40378442012c01b80eb01de369201bc04b007e02bc6d28ddb00fe01f403d8df11bca378401b8ded08161b4201bc059006e05b46ef40af8096088407a8da9044203d4025803f00fe370c03e8db50bca07141df807b1b62017400a8351067e05ec28885170986136c11f816d1b5a041c01e82df0f521eb43bd82f70ff602bc05883eb022e298c1fd83fd093a09142e28dbe85bf05f40f8824b01c508fe11080f5009636c42618db50bca03e46e3803f00ba0d4419f817b068e0d346de830305c21b3454787ad016e1fec60383eb048a0ff42288dbe8097088401f807500ee01e4039823f0096130c0b8816b085a03ac70b8e0d05be380a216cded1bca0b7c6ef404b809637c211fcde101d63812110c03f06a214441a385171bd2088470980e91b7201d403b80791cb209e475384db098605c411f43f795ee0344596423f9d0639641a3834d02fa))) (q (q (ReplayFast.packedGroup 6 0xe94151871502f604840bc8357059e077411881950a6a1adc2c986e7060a0c1c740c081045939fe1518459074a052c18386eb07d201f41164ac194aa31045608de99bd21e4a73ec6b705a539de6d98c9f18822b041c38df7841237dc3f74e6f8c221b743854db9961e33ec2a78b0f1b72067a736c501032939968cc85f71b9d0bd617a8bd89c9714c44314e3787ae0f423fdcae50ff630a217acbdd1bde2e1c72583ff0db2196404c82f50752385c30887150e1a1ab472c867110fa0f141a8862920ba027471b4e59891619d2725c6590c22122c33e4e4587fe1b6432c90ed0752082c6e74e3fa2fa2b0271dc0ad085927a61ec887c86a30d2c19e835113d138de01481cd01be0a0a06cc0d9006138be153868c9c5b0b44169805703c924c649889330b4538ae356870c9c2f0a9c34f827285eb1b6c17a4e13854a00c20a4c55d029206b2705c55d1c1538361bb917f23220a9c2d14e0b82be06b26fdc81107263e6a6fbce770f090b9e12b82e7033137d63c28df18f22067a6f7cdd5170d37b629c81949bd31de43f74de59426285c82e485f8dd6217a6f1c87d002a013c8e684389bc31ce40df4ddf851a2d8a6eac32917b1373e13d8da504fd36f61d487150dd61b9c4f4d19113d20d5a6dcccfb019e2c3a6dac389070a2c3a6d9c28b051a2fb26d8c05305dd36b667d80d118bd2ef61c38bbc8ff70e243fd4da580fa47ca5f3c6110cf92ef61c28c5e976700ac0704baf875247425cac2a706ad2e461e283c708652d56066819e964b04dc0cc4b0d8b16161c37a4af396ee2efc4088ad894c71f6c3c88a55993e35f44088b46924b279c06889528d831b045df48f5a2e60ec244bc28b16ed1a2634485a290fb10ec21980792399218e1eb845e90c3033c2a7819e825f04bc0ca485f8dce168a42ec4950961213e107877c905f152c0cf482b8712067a3fec5390ff9208e1be80c304891ff61be80c302da06523fdc0cf033d1fde32c82930ced1fd6107861e8d9f014c36747f3826e152c0ce47f1825212e23f7c5291ff51eb61eb84b88f53168c3ce87a383f20c123cec6d70dc2168a3c1c1210329063e0c782ce8ef718443854771835e2d2a3b4c6530cae168a269c39b09a508f620e823c8bc3104c2f047578ba64832376c3a50dd91d3e2498fec8e1314dc821417986f21c2209fc06f027d025e03187ee808b011404b409f82f2027a22bc37b08ad10b61b6842c846f01e411b410f80e2043a366c415248106ae02281aa8c9f016c3fb464186ea3f3a2eec53b1fe907a602d81e88b731b5c370905c8b5b15541d287368ac714b424685708abf0d7414683b08a3714e481444d58a4e3fea081c6af0969026632c873880b3067c15d8102807b026401e805889a70a548c683ba88df1404285845b8d5e217222cc14b07460c0a22bc6a90e45112e13d827f0142157a216c5290315104631d8244880f1b6c38344058a6a3fb2200c6410e4d0ffe1d4865923450fc636c926c87d70eac2ae87390e6e195493643e98756435a165c333070a0b2c1d843d3870a0a1c10483b1066e0b2e16e825684eb112c22c851c84df00ec2d5882a834b06941d480e284c7018c832423d8b56467c9204237884e1bda112cb7905162ea2110c17f030208da100c3d303e1071646680cf138501a603d815c800f001c03482011b8e36e40e280f31b5108061ff8036838b00dc0098457000e01a4100807f1b8601ec6d884c30a22145c26d85091b8e15c42b58bd080d300dc0098069002a012401f4007802600dc22b81c5006e001c112822102fa08e603e9086844b0d441a3817d04f6038c110c0fb080902760129080800f001c0098225002609bc13a8ead013a08e4753826300ca05ec0c085dd044203dc1f48de90fea117406291b31d4208f442f8e6c84df00d41378de884eb004c336800684c7100420390988473004c11c841b082a426211cc26300fe384c11c80e91bd108e613183c7013a1e8c03f8e8300c6001c009826f011e1d8c3f182390449098e1e3809d0f463a0c031801302fe060401f803104de11740e58ea11cda105404787652366217a04ec09d002a00fc00380130cda3ab407882cb1c25027600a800706a20d1c04e85ed038a098c13f822c84c70054100c2cb007d071600386610025027604e8013000e198400a85ad01de383204ec007002619b400a803f00aa02740738013000e19840f580150b5a03bc70f8e2305f238b204ec015007e001c009809d0cda014402a81c5040203ec722420180aa1d3c031885b0eca1d8c8d987e3172a1fcc02980130b7221f20e2c0fb1db902760038015235a098c04e8007002a00fc029805100aa004c28883470a12145c25980fb1dba391410084a30cc207148ef8f091e1e1cb45e742019dba391400182011d91098e00380130cda03ec747409d802a445c003c007083a027211bc1cb00a600c2003c007013b00dc758801301f6115c7804007806e027413a809d000e00dc009823700fe115c2084237813a0fac11b82632336101211bc23700250fae1f885ab013a00dc1f583ff1d590fae8cd80ef1c1a0fac03184d287e302740038037085a02141f8442d810a41d41ff84119d5a10160778e2287ff115c00943f186a20d1c8cd827f02310fae28d85110a12145c43142cb82fa421a04ec09d002a03ec07891f881531764300409d813a) (ReplayFast.packedGroup 6 0x50c0a481dd05460e943288715037e05ec1bc812102f20d5c8c882cf01a6085c2e581950056217c87741dd874a0a8c0a581af07d20c1c06386dd1ced05260a18db30e360abc3958231177a052436081dd17da31ec57c8c850a9e120c0cf87930f2e1de43bb87ef020229d4056833283bb06640a181491d2a038c3608bbd1b661954321871b055e1cac11881bf06f204840ee8259054212ec38587070cc219a433386af0a363f4c8089019202a16c420781a28543038c3608db306c244043db83b11c3a0b2c171877304be36f43df87990c4509663608db30d861b6c3db8e1c83bb33ec5878c09041237ea0a4cbbd028636cc0cc86430e360abc39582310aba0eac0d78149018e36b40d6881d026607745f68c7b190a29d464b84830fde0f8c2a387851002201423b84fb09921b0c01341dd86c21c3c06887c718522abc3c28779041205d43dc82c70fba096416e83b0829306bc0a18db30e360abc39582310292191a0c7c483230905260cc83ab035e2ef40a18db30caa19443218e771c2e05244548df7126105260d787b31ced050e38d837702860a8c39883a505460ddc38a81bf02f6048474183570dba063c8778194828706640a181bf02f604841bb86550ca22f640ee82a106860b3c16981cb0d3e0522150c3770e2a464470b81499216168a0a1c1990caa194438d82af0e5608c438a855d075606bc0a18a5518f6052464f86db2219052653a8529190a120c4a983ab06ee1c540be91910aba1954328864306c2325c1f1854708fa200c3bc81890226327c88681dd07e1050e1d583770e2a05f48c881990aba195432880c7124a06b440e8e0b0292050c56082a7054207742d14ac186ee0d5c16781db2109295652a80270db62f6252ac28b07560ddc38a817d232206bc5de86550ca2190c0138ac11c2e2952560cbb30de9295648585a30f671ab4306870c83bb077435682d485430a9c32a86f5004d06660cc90ed05420e941518739158204841bc82cf03a605ec38a8357040e2b046d9836123be310452a85010f2606543d98f9e8f6f1f6c3f087910eee188c6de464797da31ec53a8529104e120c64242a1833243b438d8e8b06ee0a8c39841998e721b0438d82af0e5608c415087391b662ef41b08de10242066462f8c09161e08240bb86470f2636e2323c3790e1e1ecc3a8829b059e14e40e98f9f0329066609083790e7236cc5de81990c8e468c39983430a0214f4167819503a602b43db8c7b15f23214593c19f14c7120c3fdd1890f2d1ede1b0870f0f6e1e5c3cc87770f7a36f4080817707a6307c2418c288f6f067c3fd8b27165e0824241822902021d743db46478332048439c8bbd0fb61e443238af9033e14f439946478fc21ddc3ed879106f236cc3998dbd0ab2188a0ccc739177a1b0c5318e950db639b463d8af9192e04dc2a581990f2e1e543ad87590c8e3212736c6db0db21b0c09083791c3b36cc1b0870f01c6440416587731b7a05dc31187970f2a1e643de875b0eb20f4c60f8c3b23e230a409b86478c8e0f8c27d84c89b7b2c9c597848302022c960568dec85970d8438787910f72188c1658ae51cda082470e82c694c71ce45de87db0f22298c36d8dbd15f22c9464b4dbd94c61b6c3ed87391b7939b65938b2f07c62cfa531c73914c5384657287ef147d37be5f687ef14e92a465488c088f8f30a43f78aae8c8f120c1f1847885430a8439c87330a0206fc1bb812101860652150c8970e721b045ec86db0db21b0c38d82af0e5608c439c8b77177a36f43ed8b9706c21c3c3238ad917a21e5c3ca879902ee04dc3de87c705420b2c19b825317a22ed40719101177e0f8c81a4dbd8f22191e56c86239afa2f422c2c393033d11ae0688d2a86670de40908dec8543095c19982ec81b3036c06c412b82563ff20fec2a302f60de40908179059e172c6de81e503fa014c73641ed8f261ecc3a882290536074c167409f81a20e34104828906d61c3c0ba8529016e209c3f787850f161ee416387770f6a095c12e829f054203f411582290bbe07b4323846b0c4600e404f85849afb03341c9882e8e630e9438a817d08b2052c1ab83e9041a01f407042f5974e08c66f78b8717ba0bd46be82310e612bce3da878a8e630d8438786c10e6236cc071829916ee38445798b631d1e2e5a74ac6c106c21c3c6208c9f1a1a2d1c52a81771d1f1e5c3c887990f7a1f6c1e947318e2a0ddc5ec86110e161c3436c86d30d5a06fc0bd812112163a3c32887312322168a747c17b06ee1c54747919123be33bc2d1850d0fe93a3e1bb8343068a0b3c0e58cef0b4619dc30f82350a0a065273fc48b0c7619d2737c79115e538fe06383e895231fbc5484de5891607ba118c23117b12ece1b082a70d0a0d5c1698207022609743dd87791c7d08c61d583610c22385c39c870d0ca2195434786ad04620ddc1bc8931115214a43f7878f10da1c7c31082991ca922a639c8651115222941f54231804e1b6c39c86550756385c3568651013a4734308855d02fa1c548c88bb3104206b40b28436831f0ddc118818e97671ce432a865107d602745d94d7d9cfe3a3c0df8e6f074a0a8c38a817b06f204841ab82cf040e074c6d986c1074a0d8464f8d7d168e29546208dfb0f26190c3d991df001e08a4280850d0dd61b9c2458de5015a1192747ce7f1cde3a2e0df8e8386ee)) (q (ReplayFast.packedGroup 6 0x36cc0a18c6c83db063c0f642fd98861cfc62241ed808e0de420880d30242351c6368c171a921c3c1b5814304120e5429c81af032a2c74056817703da085a16ac799066d0b3616885c71c5909662a68874845f21dc3974227a032089c7f7422b8c2239620c7c1b9008d050e1458289182d027e579822a808f384c04f8e6d06de027c561870f082229941b58a7504120a240c78259158a1c541cf85bd036a2abc51f8143102237ec0bb83930f26190c3a887cd05361404286851105a20b4c1ab864f008e08bc2334259813e29d41ca841114ca082414481b5147e085c3cb87bd1bda2aba04fc819013d08a602a909e824b156c0d6409f82ea063c20881251a8e31b460b870f06d61fbc05b828904121e143c587b50452074c16a825905a20ce46a287ef0f0a1ee410482891356269c0af8d2b013e37b46748d49057f1b74183425985360a8c163838d19d104961b7818f024a16f414281b504b20bf41048e6f057d09660c7841119422fb46f782cd15f21e1415186ed0f2213dc197862283bb1844386412586de096409281b503b90afe05b836908221e143d887310a3507760c7841115220afc1b48289041213dc14d82a303b913de05b836908220b4416981d3120a1cc215fc4111881049612c836f031e10440da8ec1024a2a440e8829b06860d2c15382a307760afc1b4820903bb24cc6d081dd169613dc3c2493386d205d438882c70f0a1fbc5ed42bf92661c3430682be84b310440da8258824b0b44169812505de1c320c7c18f1bee39b60698a9e9bef384c0c78411055e034c6a38c6d182e14a43f782890f0a1ee46fb82f51a3e11ac41384831a5537de60b8c6d051208246f68d2a9be30a6433d4ded872a03447eb415b8ab6056c0d649098bea1bc20c7c909031d2b961c987910f72067c12e853d1cd913de3c884f7042e3442484c36f05cd0bf62088b62811f0bf4047490595e608a2360c78f1d4116f61cf83ba831f06d40c7422d816e3a2a0c7c909045a0dbc48282a3059e04a41cc84111d8205ac0af86c11d4e0c1c08c86e70dba1adc2e485bd086e063a484c41112122a445ed8b6314b22f7456c8df70fdd2a461c983951695242620882588f97170c2de86748ea71c2c35b46eb8caa468a189c6511bd90b366508c5f15f237bc642838f0f6d0afe33786090cd21df42d1422d836a10442e582cd03ca005c00a80531d9e007415f864f0396037448287530d820c4c3e5822d0be61bac8d147cb860a1b9c42f86b70ca21f34285850109651d4e48285cb0822079400b801501ba0b340298ecf057e193c0e98ec104b22b941898bd88bc3145428384b286270eb4189822d0ea61b84385431385b60abc18286fb062640947ea85e1203d0c4e18987cb236624245b180b714b124267ce8fa90fca3e8a12ccca315f20e5c12c490588221b045bb89051a1e2a445878cfb0f0a0e4c2a78df0920b2f6c482890916c6296404f8bbe9c231e141ca8791042d2b960a180cd16923844572836d0f1602dc10487b50451063e0c78bda9d9f0e7406e83b51d822d8c52c86c11d9302dc7d042599942328c57c82591bdd3b065bb828916c53af6068810084630d7c1184eb98c1619e2747c38f00b11d560a787548f8f1c4c01387390aba17bc3e34897912e2e9a212c425077539961cd8291077524c61cf8e64882324c420888191d1e0e6c5d3441190323a3c208839f174d10462088e829d6b0db48be4eb18c121c2a12cc7850f220962756c4990daa1a7c71744119d1e0e747568383068a2f6c1bb8b7715b22f7410b87930ef206e452c842d015a1042756c3b51d1d145e28b851109b53a9e15183029d1f20645d383251d1d3a86436871e9d1f20645d38e8f06ee0eea74fcf411f4203dc80a4e959e823ccc0768f689d1f0a5c7414e8b885a1dd407e4e8390322e9a73bc2a30dba0c12736c64323bd399614b83ba9c8b09fc13c85f31c3b01dc8f942ed908a0bb240cc3ad01a51b1e36e8026825f14d409746c58d8a1b1c40c4e0b8226382a709c37b05cd382e05681849bef492410b4ded8c521df26f0c6af02520b526dec6c30c861cba6dcc6610e1936b6308843897671b74877872496ab1aa42ee40d381a62f64560c6a914ab0dec4a9c5370e4924c65ec89258c72115a069c0d317b50fae39c865107d5188e4308623190922a606787fa900b18e473a4801835e2d2227bc791019a0a8427b819e8f8f461c3a447b7a4922182398c113025206240c28527016e30ca173c6370e4d08c6293818a81a7375406941fd8f2205e61c4886081a71cfc39882e701a61c6c15782310f6e06bc090837902f235a46228b4b1b02120c1c480cf10c21e5c3bb8539032a02b4146810082f31964151817906f2048416785cb03fa00740f247b781a60b9c398871b055e08c40d7812106f22f746ef86591fb614040ca80ad15b22efc6da80cf10c21e5c3bb810109062ed2398c0d30e7e06fc04c8bdc8c8f140c28984668a3708a40e982d4831f2d8c52c8bb5031e2efa27dc16507d206fa173c2e701a50cce0e88e1285cf1cfc17342e38526082c17142e785262f747228bd885c70ea432c8e6507fd0b7628089c885970c2408c884c854305dc3c887b905ce0b1a12cc6c105bd085e2a88b5483bb31143f78ac481a7034c38d90f2833301cc04a4149818637b20a1ca3f019a29d2069c1990c86) (q (ReplayFast.packedGroup 6 0x3a6a825d20d20963c92863c5d70bb23a32861c5ab0b523ba2860c077203142fe19391faa17b0b0c87542018bb20802117c551072a20443248799045d418e31d867a9ce30dec2978e7088d30b14234434d869a0d1c1814f71888211927b7c2350c9d204e40984c89083179483147d1808221043e84f5b9ede0ff47b84f599eb20ff47ad46f7803e1bda85dc531096110961b88424894f14a41b684a6a17314b490985708bb70dd4391400d8bb6003285bc52b22e942d619581dca1633ad4924819ca15f0a8c18d8856a15718dc73750a986ea0b9a853c3a9234542662f591008c5b18b43be44cb81aa132a26bc56109ad39de1b281889b170c7473b481986be362a31fc37f0c7d0f4e3df83d28897206422546178266185a848c6e309b1417e5cf84e9174921360a9884c9b170da482f4d639b16358c2728d5c9b1713a42758d8a9bc30a944e684e5138d27d61948de0854b13a427589f48237046c152508b8a86151429f8b448b0b03342c25081882203bc07580f31e713cc607d80f91e61007e00f8015018941fe2fc85a2a0fb324c2728c9a9a8334e42728d40a0f72d0c2728b3aa0eb139458c4215842a187a839cbbb09d62f3a835c28918394196145828d17e540d60e59034a0bf0db460d412f86f204ba82cc49702b91ad631c86b4a0ab148c413505380aa212a821c35f031540d60e782409fff3ffc56942a589360a92814c5bf1095409659c84e5168110fe473828d11e105562e38154854b0a9421f4ab78a42148c28f8ab6a03f0d7c1ae836114d1407603c9019809a025280ac04d033109ae38a82a304d540461a5833d05ad39f673e8d3ea01b0a9408d8110a017053426d4fff851a2b327fec28918d53fd67fa8b6f05122d627f9d1151fe539f62728d3683db0b4c34281ed1cf93fd6146828b16a516562ce85950de93fbe58e92490fe53fb6010801502612b1634e8ac49cdf14cc73747bb87160e245a5410d82fa04340d6474f8a66210c3924535853a3c8a17fc5350e9d09c613882fe813b1eec04e85a29fb7172c35f410d821a0d5a77bcb97170e0c445d347df9dee335a17dc5350965063e1d5817b0e2a0e040c7410d85f604323a5c3850fbd005e00b874a9faf005c00a80de8d13461c344851c813b027401580dc8c7f18fc35287229fab0c7c1dd410d821a0ab634582ac9fa70a74175c38f05d506361b2852703193f4629984b09f9f170c35f4fcd8d5e215a0a4c37d02911ed63478720896f0e6c1488f12872305c438542c987221ed202cc0cd00b1085e1ca821683c30b240f190eb03d2078425b4fc186ea0c861cc83209f3f0a7415b4f9d86ea3b8a7cdc35b06ba2ff27a0c6d51e813dae7b584091ecd3d7636a86df19dd3d0636f905c9e6717d480e4f27871e0e5c6884f2384120d8c3a848238c76208a78fc3670e3d3c5e18888f48f8f00a401187c68fbf0c443ef45cf8d56173a15bc365056e2c723ddc0290046037227cc6db23c10ee612e83b90f7613e43a8440d871a10325f6c365163a46945f64f1386560eea787c63915861c8a767cd451d9e3432784c2ab06092d2639f8b4884071c2c101870c8f6b15243da4f058c421a3c38f4f018d86137a77bc3111a1d10061bf84009de31b8c385487590ea2862579caf319ad0c8619083ba9dc714cc83e42b7822a0ada76ec0e103593b6631b87209d9f0c4466a4ec1870a0e2c6884e598f223962384c3c507922a443844e9f8a6e3a7a750c6850de13a7e31e8e958d4a1c82741c5370e4e41543924e798bd6168a737c6a70e411d2e00a80e082b70e8c0ad405180a239e43a54e6da2e61fca72cc7db0abd095e321867683d708241c382570ea207ac14d84589c6f0c446884e2d870e157a6fbc3850abd086e10d82c69bdf082c8c78ded848237560298db38b82079a2d9c2ab065f1a742d9425fa4920b7a12dc25f065e096a165c6e302a60b2a695c48b1c6d31b62458c179266144c7ee48078d1e1c1a2e7c3db0b9d1f7e3ef880697db04547e647df8fbe0ec25cac6ab0e192c761b28527022a06223f9c38f0fe5211602d81c285d704dc2a582eb108a0672579ccd90e7e32d215bd1a5056d2b1635585a28d8314a41b686c108592b0e122824108d3014c234469987960f1425846959a1a367c3648d968aef1a642bb8694834f1aa40ee40d9834e461c06c4a918056007406247298aa20e5c0ce46b586f61ad4299872894cb492426a42df872e0b7a25bc53108ce144c25b4a638f0e157a51fc7850fdd287e6eb871d1ba11cc61c283b0808f3a0c3988295008d1cc674183250e61269e249893387ae473a482cfdb234615642fb86f490eb26a439f8a1e9033073c0e6827a847309fc11c827a8f8f037c82942cf859e07b40f247b980e6421a3dac6c90e5d1ec615186ad0d3e1ea23c1c4930a620f5c25840818a36020413c47319d06011c376c36f23dd188e1c788608a771c5c5ca451b84fe09e42f991f289ef0dec738446b8a6244b2069c0d31b39063e8c8818e88233a5474f80e901e23f020c7c53b02f639d43e386190e7104ae29c83790255034e27b8d9e808f375428d818f01a6011a17ac3a51eb907b616785cb05a5011e0c78d4718da07b43958047055e0bd42358d1f035e14e4208814306f21e0c58e8c6d015a34ac531881083db07b428dc04706f20b9a27bc73f1a890cde16a82168287) (ReplayFast.packedGroup 6 0x1c5428a86c30982093426c890317ae23fc1f28e3920c2393c32286c5062901be05985cb0e2e1c4c2ba85e10d7e0b140d185d707c201ac38c850f0a2a072c7208ec50196136c72e806f098602ac36889030ff23a242d190fb0bee491c1728eea819702cc2e58575039601ac0658e4102ca0f8421b8dc100ca216c3b19005021e20f477540b38346175c06583e100d61c5c28387130e2a14540e584b1218607547748603106620e480284cf015639740b484a51c82058421b8dc1061a20f405982af05863bac25d8ec5021e0c542c38fde82d33ba428a8507096201ac1a0834f176210dc0b08e4102d20ad476241d58a2a141c25881a30bae032c1f0806b04de07542288bb1086e05bc25188251066092480280ab02d238d2251c5d709dd114625084a31bae05bc72841d5834609bc2eb806b08a212842518dd71ca205847f38e6903aa20ca228c5150a0e12c4065845089df092472844518e1a2f2a0d1c0cb07c201ac28785070a2a3b840d184b11e3612845d8843708a213bc0b084db1cc6130c5e344ef9d9a3c6c1a0834f1c920ad616982b51709068e0658ee107c201ac2ba85e11c92128c5d881a3086d138e2e58575058a178435f44c789421c746ae41a39dc2392425181651cc6130c2b38573034511d626091a7001511462da806b02de392402287ed0ede05a473184c309dd09468798250821f40143f187190e2e1c5447b8bbb0b4617dc2f78e891dce20b4324810e87bf01ac2fe430d97722ec43488b8084a309445d642f787760ebc5cf42799776123c5ee4251974e1cf45d5424d80e20f7a02bc05710d1032e126850f07c2032c28a86c309b218442608bd2849b032c308806b049a0f8438b850f0e2a145477585e910924144744424d8a2a141c2e0824d09620f8403587190e2e143c38a81cb04a217a442485a304f2414474d4279894223f2128c0cb0a2a141c2e0824d0962072c79784a10c161c6438b89ff0b45093638b87130aea178435b41f59e5615d472740cb8b8201ac38c8717039602be47b85a30c122eda035c06b01960fec057815721a1040e28c850708c2023422f40af820602bc02b81291b65040e05785c107f6040c30985e703ea02346d88235049a114c33d424d80d6032c86841f58a32141c0fa864f08c219b4233410380d6032c081884521a1040e2838515020507d61a985190682141c31d84650ce60912057c0af00d6032c6e6840b1de902be03580cb083a10246e2406b819601340358db3108a02bc8658ef4815f032c0358845009a36cc1fe90cb1dc101ae065806b015e436422840af819601ac228806b04a202bc2018eae815f3b7c03b806b04a2093403980af03e909362018e9083eb100c71240af84a23b7c0358fe106920d4c039807704f2143c03a834f049a03cc7308b7308ea3c2c2f381f5015d09460658edf00d601cc7778e2101e63aaa035c3491dbe01cc2878075035a01dc01280cb0e320d4c38b834f039601ac7108e8d1cbe094477a85c10ce6168c13c8eab0bd209341868eff05d231640678aec84a33b7c03a80cb1cbe01dc74680731c42143c1a4834f03eb07d40d6830f05c20c0c56880cf172501ae204806a83eb032c1fd85070a2a432c867815708560bda035cedf00e601d403b805d019609443398e931cc601ac12590df0bca0b840fa87ab21f605ac37e8e4880d719ac7318e931c520d2428781ad069e145478c81710606136c03542519dbe0d24039850f00ea06b403b80cb06a60d3c28a8279203202bc2f485e7061a138c0b882511d763854742806b1cb509461a4834f061a143c0d682511cae399c703824d08ea2dca128c2511c1e386430b8e3284a33b447438e9d1d32131c172825118b93b460358ed11e5a185e2638616815f0d241a982791c523acc749824d02e2398c7498349069e02bc76650199dbe009438c871703963f842d185c107fa3b8276fc3fb20311146228840f07fa3bba228cedb08063b7a065c3fb08a2407406550df82e23b3286cc5190a0e03247b7846488a3107486d90df1dc2143c1e381cb0a0e1c6428c83550b9a3ccc78e88471d260fec0ab884508a2436478d4451855e0b1422850d9855e145434783f5058611463e48ecc8197437c86d8dcd1b82193c06585a70c763742065d0db1b9a436486f8dc11fc2174486d8dcd08a220fc06544519fc217c46e9864f043211443128dd0a1bf104c86d84151b9a0fec80e50db8396170473c50d78cd6435a846c061040941fe70092511c613f6e75f860524e620d2423c7190e2e0f1c83f4417878e105c38c851906aa143c28381cb108e3a7479985cb1d36185630a86cc908f105c2d5803b0e2e1c4c2ea908d049220d471c91b30586211c8ff849d1fb63a6a484c7170e2a242286cc4191b91211e2d5841724b10f562ec8063108e3a8a054c5ab0e2e1c4c16285cb0d7e12741ea919d0151435e38c835306921c542f8801904f2197a828c7170e2a1bbc37884bb05b641444204e798e321c5c1e38e78a1ab1c6428c83550a1e141c7758edb078e3cca102c4170409434e39f8cf8a1a343446e0840b1db543461fe84151b89433e2048ec6a19710242098edaa1933a440388eee9fc31c6438b81cb078a17342d143cf8b5e12841e74ad5878e1c6438b81cb1fc2168c2e885f120b62b54773504b9e4239ec7724fe18b8e172c82585d91fc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xca026c6af0e19011626d86f28083015c1fa403b890219fa019c06f02060104019803b02aa3bd201dd0db1b8a10c4333804d1df500ce020806f006602bc77a403380ba010486d8ee1020600cc01d85b121b601ac02f8e9300c649c405387651e3646cc2e58575016601143678fb080bf436c03581cb0232211c13385cb1c523c6c02f80a680bb436c020805d1e323b8401d8103006616c41e3806b06a60d240e58eb30fa237e40298097023217e48918085108e09fc22591cd05b6172c84381050976056478d81971cc601840a080e50d99025e7598f191d26177c127883080bb010486d8ee1020600cc1e387190e2e141c3898515039617c42d185cb1e3612c4250871d17990106081803300de01ac38c834106921c4c38a85a7012e017476d8ee7008217c43358dc10152197c247824b04a205a41dd81a31d11017604b810300ba01bc03585070a2a058406b8efb0c0a20d48d987e51c8615d477e84b109422ec41a083490e261c54335810e81af1c6438b81cb078e01046e985f10b4602a42e580d682c308dc0b080411ba602a406bc48f1bae141c38987150a2a035a0b7cbcd0e7a2f3a0b0c0330b4e01bc0358dc502c246cc41a85fd0baa431c3d38efe80bb025c2fd8103006601bc035808900ba05bc11b8efd0a0e1c4c28a84370962131a0b7c06f1df602242fd806b06820d2476384370cd60bdc755416980c6080202ec0970206017433583c700d61c6438b81cb02d2172c2ba85a31c9e17441fc41698c2a3caa02ec3c7012e040c03587190e2e072c0b485d10b46172c0b781ab2366017430241ab80d6075a0b7c03b1fb505a601985a700d6467c01985a700d605a4300805d9076446402e410f891e043a02ec06b0066169c059803b0d9a1f94846927101de08140b7805d20fe39a20b4c3c70e321c5c0e58ebb0be21b342d185cb1d7d025e08180330b4e01ac2e98169035a075404b8ea31b7600ec0ef8601236620ec88c823d0fca49c40b78ebe812f040c0b4809703aa06b42e980330356077c8d981f10066169c037806b039607cc30088330fc607d477485cb108e435492e8e8883eb01ac11d416f8396172c2ba816e83e73b1476987e50aea38f20f8c103006605a404b868f0bf61c4c38e870d17bd077e2e985a700d6411a0d5c0330b4e01ac8238dc10066169c310806b236621440598da7046a1b3c87585cb055e375c2508a1f0aed025e0ea81ad0ba600cc2d3806b03be20d441991b30fc607c411b81a3012e37046eb80b30356369c0fa8dae812f08dc8d980330b4e01ac0f980971d123a6c05981ab1bce38e40fac235217907ce01991b3049208dc2d3806b03ea09340f98262849b3a2470780b300fe47f46f3424980d6092c1318e89047700ec25f41f58b4e3a6c0fa824b04c508de38b871309c507d67748e31016601fc8fe8e0083e71c4c38a871d17c619245e141f180d636ec0d183d51d09077e01985a707bd07560d6806f1db6371401d85d300d60f3482d41ad8066169c037806b00823b6c7558757106a46cc42880b30fca37cc72182350aea43ac77e82af0942127a026c04d0c8601ac1a9850f069243040cc80951d1a3884141807504aa31d40d680cf15e1068e28785150bf2448c04282f105e6423a0b4c103006617ec310816882df211c71c4169850a095a0b0c06f1db601ac2158efd035605bc721403380de00cc76d8ef9011a37cc3388eab02c237142e3804d03ce0d041a487130e2a03ac7109015091e045c12841618cda3bd403581611cf6198c77d4161811a37cc035823a8067436c0198f15011a19c46fc8eb301ea05560208dcc80670f1c38c87170a0e1c4c38a8515039600cc2f885a30b8e172c7728f250152123c06bc4b109422f345e7873d179102a68f590d6806700cc3388ee51e42174c0208dd100763b9403580a91e4a15d41248e4c815347fc8ce8fe68083109c80e403382d202a40208eb702c24674019404180823c8404681551bfe03d46e9404180d639ec41a883b2366446401980d7007601046e882371bf9035e019806b01ae07942e591ff1e49035e035804d00a6374406b8dfc806701ac23d8033097d05a603583530692072c7728ee71d46171c4238e8904f6093c3bf8b7100c6109c6e040a980d6072c054904b0b8e211c56a416180d639ec75d40a9a1b60f1c03587190a320d5428785070e2a072c0b08ebb1d6e02342e38deb108e3ccc0208e851d861cb45f0870301521c2a0b0c835236601ac0b08f21011a37fc02087e523fe07d20b0c5d3078e1c641a985190e2e0d541a0850f0a0e072c0b085f51e6633bc2e582451e4a08dc11e8dd082c320dc3e1821906a60d24389871502d209ec0b08e9d049e2df45bd873f051d05a61e383530e2e0d0428783490a2a072c08c85f9224602144238cef03be4734122844b02b213720b0c353069209ec86d806b0e2a05843968bbb17c2109c38584171b6d058638a925680df01bc08140af80d6072c2e080ae821f0eec12840af8e321c5c05786110c16243c2d140cb8e2a3c5430380048167010480440ab8c222e42037c06b0e2e1c4c38a81a30bae02cc2e585750bc21afc15782c500de16ac7f38249106620e471e87e3200a133c0558e350196394c1808e3900e207cc0f88841105a0b6c12584bb2416393c324827909ca2f3a065c5d707c20efc38c87170a1e) (ReplayFast.packedGroup 6 0xf9a0aec20902b303546fd4155a4922c720a0c65904fd04e61cf828082330f141e582fa821f0a8c1d282be820b156c80540d78c2219fa017c0d700ae00bc0dc801d00822744290832b078e0094015889b0e7a277402589cd138614fc0828371124e06d406f8a91119a033c82080b71f4a1e142618791033504164e181b50b7a47ec4668285052e251c06a89270207121441340e789ca269206cc6af0fe1035e00e8743121503261d28d8a80e31d0c5144057808226544d8802f8c22015a00ec02f003a1844487402f891a01044e180d7005d018614891ae803b0324020801d005f06f44ca401d8082039c2b7801d005e05f40e2401d8082039c00e83c7078a018470d8e1f1c4e175c2d5817b00c205f44668389003a158444d835f1386226c0be88cd078e387c1e28e1b10c206a43c98e030ef2057c0c48e050a4e159a030c56f005f0184038401d8ade16840178025003a00ac070919b01be0364030c0610e26277439f89d881cf010406b89c281cb154c26c40d7808200ec4ee838b0e7e27644ea852f1ce202a42b88963138e155c46680d70376226a06bc7b71639032e29790cc81930f1c1e2848f086502be35f870c814f154c26d408d8e7a26da042c39b2065018e2a9857080bf04e48bb8fe8808301041fd8025003a025201cc03903b216dc15987a110a61a4a020c05f011a018c0208a1680c7017c046891500c6242a02fc3c5078e021402f80970cda023486880a7015223f4275890a812f102c20e84152279021602f808d078a0f1c86880af010a025c33680a787920f2c50b84e909d628344ff8533236e3ef419f89b10a3a1d042ac8a2e810b02bc05483c7078a017c046858d003a0f2c05380970cda19cc042845703ce1c0437d8f591eb6136428091b71f7a0dfc06583fd1efa03247b240cb9f123d9c064c22320f1025e1e383c5012e02ce1fe84091ef5021604680af0152029c02f83c7078a0f2c33684570e42176c28084d9010a1bfc7ad8ef709d623f2054c6a7015102be02f808d015e285c0598a23009628241e383c50192199c4f383e3012d032650483c7005e00941e2873921da236c4c2815d026e3d4c1fe8f50816702340578a17143a0f1402f80b307fa10247bd866d0cce3df47bf871d0e5a3e0437d8f8281670f1c1e28f7708263e1c33686671f123e2c38e872d1f1a1bec7c740af921e2454031c0630e7a246a031c04b09d2240a020c58d0b3a0f141e584eb13fe010403140a9878a0f2c7e840a7854a282427389fa80971564025408d878a0f1c868805f011a0ff42058dbf00e1025e7bb84131f0d023602f83c5078e43440468dc300e1023602f83c5078e4344073807187920f2c0384085878e0f2c84840718ade15b428e405f80be0f1c1e280711eee100c7bc4071881e0ff47c2405f882a017a037c36f217d01ae06782de80970f1c1e5804a80c714c434c40618e2a15548c3405f878e0f1420d840b2275015e2458b9080831ae409491ce807715542b140338bea2082005c1cb0e2e1c640358033078a193c2e688451fc20abc01d804100ae3b2c005849d02ae436475780af1e0601bc1e287190a320d5428785071d22017c2708f331b921f24788405f9d223bbc86487350efe3c442f78f0a8017010401d80331fc201ac02f8f0321b617a42f6800a80bf010401d80331fc201ac02f8f0b0be217cc2f7800b9dde43240058f1080bf00ec02080571d9600cc42282af00d6017c75786051072133c18c405f80760104019864f043201ac0648f070b4e1d5c41a883f0c49015e01d8041006621141578fe10b9a193c03582c500ae3c3472384a521b2017c78185a903de17c42f985ef1dde43240308f1080bf00cc42282c50b9a015c2838515096a055c3058fe08083122c020405d97c21cf45ef4041891a0104019884500d61c4c38a81570d5e359c026cd6d0e7a35aa020c0330b9a141c28a804100ae12d4026404180660104026c48b02ad0106019884506820d3c42b403b806601c4020806300be17ec422871500ba00ec02686f2807701c401d80331fc21b845e0403b80663f8403885ef0bea017c2fd803b09020214064867c810b3be42368f2080bb00cc7f080710dbe017403140718082018c02f85fb00663f84422806b0a1e1454803807117a62edc1f684d880e312ec042807080bb01ac1eb8bb68083018c02e80410065021602e803308464372038c05d00e2130c26081651cd501c677f84c502ca397a031c05f0bf61204019864f0b9a0f1438c871702ae4364031806fa0c23792031c481006643640ab805f0bf6193c6f280330b9a01742708fe10bde017c2fd803b0ba2193c03587170e26018c215875280c7018c31d8f2480c716a42fe863b10663be474b8005200a01c490f40618d06487c844869680bf017401d80330c9e017c217863b1e29017e02e8061007612040198fe1108a193c035815721b2017c031863b1df1018e094849d055e0d04287834f0a2a0b4c03185e909b218ec06584751c99018e7668eb31c92018c74985f708ea3c72031c73505f23c742f78f1880bf00cc0ab805d0083173428a842b0081017601d803300ba3dbc0648dd101ee37f202ec05d007603ec75b808d01ee37aa02ec03b1ba236ec04680f91b4d00ee310805d00be00ea030c0330846407202fc0330c4201742408fe10bce19ea02ec48121b2)) (q (ReplayFast.packedGroup 6 0x1d0448b4459836e231a228c0b70802248a225c0ad086f0a9406687fa85970c8c165443187ce2862215c1cd03a20c8c22c44279f7615c21f3c03b07cd0e761c28a630fdd045e0be8116864f1d0445842d18a6e3b62137c73d1365086e3a187411461045e38a83ab232103762a98562800f001c06e890d067207440e5832705a21aa41cf8917122206f408b40dd8856001c1cf891704de045c003839d01ba0e6c45e88b9118208241b1839911860e0c14e839f11c61c440de81b911ae21fc0ba878d20810376003839f122e001c1cd802300520e7406e817707320e0c10d8427037210dc4c38217053a1c443c98f231269109e0bb821b000e0e6c0118029073a03741cc801b0372031421b8427124210c44474437803600a4062891f111a10c614480cd1d91109e3888177053a109c0038399070610dc7918f9d0861086e003839b00521c441cc8383003600b40e5891d12b224fc4a08363053a112c7ce81b9129a04c444480c509aa02dc08a821a88970e6c4aa4437931624dc29a897284371e147d5821b1f5910c6003839b073e0e7449d891f1172247449588871c222c72215c935000e0e7c1cc839b073a0e0c4b78a2b11ba261c4aa871102ee0a7479184278f26085a01fc48b10c5001e0de803f000e1c542158427142510ae003803f0e262892213c73d145500fe003803f04de1c4c38a8911082f245c08bc73d120d00fe0038341022d001e0e781d1007e0dd41ab80070c421c9a01fc03f11ce06f41b988831222241c2948ffb0f0a1e440da88b50a8a16143e388ea807f073c0e883570036008c014817b018a00fa18cc371052e18ec81a426f837a0f34488826f11e20a2c4758333063109be13781bb036e224c463803b13720e5c2b185010a1a15b44cb88610f261de421687ef015a248c1e2c63b08c90d3e36482ea84df0d3c1e2826f036e06ec43f426f86ce09bc39f81bb116109be1c4826f082e0c441d887db0f2221840dd889c882f06ec44743c58e7e105c1c483c4882f00ec0db88e2878b14b42b1848d0a1a155420b8465015a10b43c287910e7e0f1220bc63b0e7e0f146f4893a869f0f344b981bb037a06dc446895f069e10b43f780ad123e1046296863b0ac612344e4434f91820e241a743f9891e2f9a1f8c29d17d90fae295857087cf0c6448843cd83760f321f2c48f0ae10f7e00d8029080203121eace5910c10f36014801b080203141e5c52f0ac6123431b89c8879304cc39443c786720b9a1e2c86113dd0d560a99096869f0d3c3c243518d4e45d21a7c79110c2259219fc55909f10cde0bd871307024642199c5551f710c6639f891686070ce418143158db21b4c0e18e6e861b0c447e942fb8c4e0bec8ef85010a1a46dc19e861e85f70ce41a291b70a0a187a007c219001d0be6374828e85ef0c447cf42f38cb21cea178c5eb21290b9620890811e623d2407a8fa685b71c3c29287d2858b151c24183e308f9084e109862c8587218424288a8857f0a2c75e42b58db2197485342b38dd21b9405442a58a8a161204fc0b7013e4102147c5590e6509fe265881084f7024c048803084f31c9428085090e6e464410242738b220c7415185930b0e07ca137c6dd0b5909ae03f901684cf03f43ba818a84c7184438142579dc639bc19d833904e6468c32a81c281171b74045403d9d6a00f421642558dea09ac377401d803a0cca127c01d0e9d093600e8ac4849300747a0423d803a3d7211dc01d1d0508de00e87b0846b00747064223803a0d42110c01d07d5086600e885e840b00741f84201803a16e20fac01d19dd07ce00e87a883e300743b441ef803a1e72093c01d024d071600e90568387007482641ad803a41720b4c01d0d6504b600e812c82c3007432d410f803a4212082c01d1085039e00e8748815300742d14031803a00c204dc5590db61cca022c50f0e2a14544848044811b066404d40658bda387202dc06508163eda020c5e90ddd00be02d864f08c6070a012c01d044200fa00ec01d1216009400e890b035a01040e2802f004a06ac0874041805e01044de802503890106020802f1342007448581bf020a039a020c01d121600bc04680a9008102ae2aa8732808300940b0402f921e06e40b480ab008200bc24589d883bf05dc3888397066d075e1cf91a2815702ac02088f6815702ac487408586a602120e2c01d121506b63a0891a82c326c43a08a2e82330cac8fd410f811a28d43a189bc811b1d04046408580160902038c7fb033d015e148808480970dbc0d6402b8646043a012c0710096009408c8902804b01c40258057075a1584012802b013203840d784fb02c2010401789d90152378208cc05700e20eb42b081bf023200bc0d584e5140501c60e281ab00e2015a0a0c3a90281071602b83ad0ac206fc01381d7029a052c2ca416387560a0202bc05711e622dc0b18297052a23ec47688e910221e4c3bc9041037222120b1c8fb004a00ac06f802502c60f1c1e281b90082221447688f710221e4c3bc904111d20dc42de832b02e20c7c1f384350cce07120b1c39f0cb20ffc0a0827d02c6076619e85bc80af06d402b41d7804a00ac0eac55d0756026476e41c5873e1f348d185590b2906b619383ba80b30e4c02c4119824604620d5c6371ce904161e383cb020906a61bf86390e45068e1bf84ec82d3100438441618c22) (ReplayFast.packedGroup 6 0x1226244873f09c513e63bc8e3a89df188433a44e3834a14b4270d0cd06162392258c1bb110112260de81a5070306dc46441a5891e06942708381019612c21c0c1a5070212240654459877e0f042a784e2870313844f8838908b213840d288610f261de42b182e70c6e0f2c286838106f6392c05688b312ea0634502445989c20efc1e0848108b227c406784e3a3d22182270c48909c206942a8871102ee0f0c1e0840109c6131c49484ed8a4e1d1c26a44e3834a13840dd8551072e1c440bb83bf0782033c43087930f2e0dcc3ad852708fe190c31b86750c2222b2270c1a5080214bc2b885530a1a142c2a88397077e0f040dd84cf13c2033c43087970eb611fc31b86430cea18444fe44cf87ae24cc7ee816b003e4122263c1bb113d128e0bb83c3078213fc3cd819c88c7154439741a58076128c0d281bb08c60e2439f870f02ee0f0c1e088b30a521f4c3c9886113e106962a7855113e2152c2a8854f07f615842c183bd0afe15e41df89eb09e2205440d885510761b2c4f182810db60ea40d2894b019a40b481b84210bfa40fa231c463037a131c4dd84cb8aaa0f92263c17707860f041cb855105b612fe3c988611331118e23181bd133d118e2958463091e15c42aa84b1837a26ea231c3970aa21c3c0bb83c3078206f44cc84170a52118a251c9ed02ee0f0c1e0854f07ca15545198711072e06ec0de856d115e26d4430835f0f261de43e9852708a228021f2c52d07c903b60bb83c3078213fc3cd878f033e03b40c5446389fe1e6c43044598a9e15444f844318886049a160c2c10fad105e0dd81bd112910161bd86a91765034e06984050e861d046d1440581a6352c39e8d4c87cf082c19d82a904820c540298030876f082c1498ac286e70f041e187d2866f0f5c2988123080a00b47048497092a064405d82490633182c21d42b38c22122c21d427b80fe2162139cbf30e822f92137ccd51b1e1a446ce40618c76018212bc21122c5064e341906c800f001c0c9424f800e0cda126c00704ad003e003800e8493001c13d423d800e0aca11dc00704e500ce0038032846f001c73c4221800e1a2210dc007049d0866003824c840b001c1244201800e08f20fac007047507ce003823683e3001c11041ef800e08620e8c0070409073e0038200839b001c0fa41cb800e07ca0e2c00703e1070e00381ee824f001c09341c1800e07120d6c0070385064600381ac82d3001c0b4412d800e04b20b0c00702c1045e0038820820b001c08240e7800e039a054c007015100c6003803080db01b491f409d825200b601f85131265006e324815c800f00b4003811711e1001e00d8319000d00a61bd86bc80470d6c0e5401b8052008c00d8295005a0f9c04e4029804600a400d8293052a248c4cb89b9032226a41b987ef0f0a1e4403584588323006c14a84630047008c00d402980360644011c1cf039a19641d48283004600a404c80de8323006c01682951366086c21841598d8e06fa00dc02d0036045e488874307ce241a00dc01b052e23c204ec21b10e9006e00d802d1222105c0de829880370a641db859b0b2e163c00d859f005209bc0e88117018a02740ac81c10321056614c83b703a214443e6859f0b1e166c2cb8117013a006c014826f018a0a140ac88b9019a40046ed41598c860824251887f02b22272251c0b7032306446ed43738376224a137c17b06e6074210dc21b04de26e224fc70b0cd21cca0edc67d0c3219fa00ec1db003904d6039813488eb1b5c155830688a314342858fdd1c1624ca21fc57102da3f6221bc60d17290bfe0bd855909264a3c17f43158526463a12bd0ed06461b743288655049a1c1a0c9c3150d4e095a028c19300a108de18e823688571214258403f8a6200fa059c40b01650f3e20783ce80c714ac031435586460d521a8c53306a10d061b88e6485e70ea41794223868a088a042c34101090e36317884e83d70a1c0f542a1871a0a820f9c3a103e50f7e1d48904846f0e8411b43d386b61d2a12cc39504b10f361948fcc86a70c8c778422386a6088a19bc55905661cda193c2ab0d190afe1058822848f0a2421b4227824605220eac9f50c9e03620e8c1cf03a21c541cf835683970e2478b87f28323064406880cf117906464a480cd119d00b6016837f039e072c31c82471cea0f7a0a5c28b086d00b600d8029005a03140c882e6805b00b424f8537079a052c02382e70c6e0e0439088a503aa42ac50941d58d1e25ac2c7859f13ee1af417b842b1301052e854843f005a127c29b858f0b3e052c2408485090e26fc173863706f60e0439083d112ca227434783d70d7a277c21582f712f1052e0168227093e06ac443835f004600a43a0893b022e009c1bd86c3123e0754099814b0e962482113c02d093e114411383a7066e0c9c04c849e844f1144016828d2152008c0e5802901c20afc17386370702227444480d10532089a15fc1ab004600a4070835d051a227444482bf01a21ddc3ae8dd91f4237747d387e10e820f4c33588ab116243b44474451805a127c82080b70f161ddc22888f9057e23aa228c7410132245a016c3cd2152006c01689a90356224c22884a305ce18dc1bd895f135a39bc098899d08ea04542458fae89630a24068905489470f344d48485132d127e1e690a908f706ac0df4475933a13ac4c8446391e2))) (q (q (ReplayFast.packedGroup 6 0x1394275896913960ca40d3408b920203b41af80cb09d213944e28611011625f4188847f0f0a1de43c887dd0fe60ec42cb82870132253a23fc0cb208203b220bc0cb140a1394508440581961d043a18405215628ca202c00701961d0c48940d9865203644fa86af0b9a1c1c0e88651071a193a179c6df0daa02a2065c0cb05e6288423f89ab0e7e286c20b8a150e2203b40ba83c3078242ac29b863713f213dc390852712da1a3c3ea8404895303b40ba83c30782141a23fc0cb01da11fc29490a9143511fe06583c107860bcc510871101da05d420b84ff0f3606d42c788d8882f032c179854d1441101640582da85e7032c17989ab095227e423f8a0701da139c50a89cf036a2364023896d0c223fbc045898285e7032c50a80cb099e23641c4847f140e152c25489f905e6286c0768547130610144b689e5163a1e143c8819d1022105c4a845478a8e032c1798a1b08fe281c26788d9095227e40768fef12da1aa42d44547819611fc50384cf11b2152c1e183bf0d861b742a48982899f032c1798a1b142a1b1c4c18739004e12a44fc80ed0a6e3a7c27b81d112da18643da82f68953032c1798a1b000e2852251c2db101e1e3c58e447f88fe156439b828f067212a432884a28953032c17989531435128e06584a313f203b423f85590e6e0e7c4d5878113060a3c1798a1b0d1e0bdc4b6865502d1128e065847f0ab21cdc1a38339051e0bcc50d84930a66186c32a821a88ff032c36d8a14877b194417d42f3819627941de83ab0aba1cdc8ef8a150d861b6c32182f3140d0ef606588d913ca032c1de89ab071203b4294870f02ea0f0c1e0854f0fa6128c3c9881112a2285420bc3a901960a0450381371ce6260a1dec0ed0a521c3c0ba80cb07860f0450a8139140e0ef446c854b0fa61e4c4f287f31022260c7398950877b032c50a8139140e1ce401386430d862794179c0ed0a521c3c0ba83c3077e0f042a387d705e61d6c0998e3f08fd0bce07685290e1e05d41e183bf0782204a16dc0ed077a0f0c08a84a881db0bcc0658a1501960bcc16d80ed14410b6e1e083c301960bcc26788d902ee105c4fc85a1143615dc503854b05b61e4c27389cf0c22022c2ce457781960bcc20b89f90b42286c292870f099e23640768577144103b606582f30b42286c2d380ec8b530ca438345a781960bcc0dc88a68b430bcc06581ab114d16763f98982899f032c17981af114d105e06582f3114e105c17980cb13ca0bcc06588a7037226ac2678337139d0cc68f3847e85e715a419888ad0aca0cc417988a309ca13a445088990b4222bc39e87431166225419590b50ef61aac2ce81f111010bce198889f0ad6169c44a874111661b6c140855905e6009c1c1888b034a22022d3c331113e15ac0da888102ee0b022d0c3311f3a22543a08007116516761e183bf0d861b744488549826e1fcc3a684c88a2b184438582051ca913ee1eb82b2866313ec2a483310356280428f89ed0a861c44242859d06e6200c23c80cf0a2916760bb85148a930cc427d81ab0a9102fe4f184e513c102ee05d80bf006115265198a0109ca167451344fb866215247fc81b9136a06bc27d88e08b3b283c2c1858c8a930cc40d58a268a330eac14089e286631cf429081b90a3215240bb87430662121c2ce4519835e06e428c85a70e8616822d3c5450e1e14840bb83730f260a943a189bb128a0ea414089ae8b4720444a245a1837216522cfca0b09ca27f22cec3371325166e27489db119607c44e9433789160cda2cbc8d509ca234a2cac9a309ca267a2c7c06b13c915362a689e485f3195417c458d941e04e44da45838db615640658a1b077e0f047dc809b004e27b44ad84890c8623842a080d508fe479c0cf457782ee156406583bf07823ee404d89e512a2190c2a780d506e6200c23f4575877e0f042a084768ae7151467882a48adf195404d456d8756207223cc3bf0782150423c456786561dea27dc38913da121427d4549837206bc28cc743119114560d788e0897f0a340114417835e23621c0c7430e8228ca076c73f1355032e0de80ed036e232406584170a4e05d428a8330819703b40de838101da06f425f89bb0196264c4cc848308b20ccc4a244bf897e03b420b44bf837a03b44d7899f01da06dc46484bf215626d225fc39701ba03b44d1854902ea1c441e183c10a521f4c25f451581da032c4c98483133111661c981a486632664160c3c3077e0f0422c80cf0a9e0cc4160450985d21fa2283ceb50a521d1a276c1b511c9138600f9016898f1a6c0e2445f80aa45e2076c0cb01da274c0db851481db032c296848d0076158c286853d0aae03b431b90ab1d3e117c1e540ed819613841c484c70a12275c6b781bb06c203b444c44c78712131c27d848313d9131e1c48361098e1cfc27644c78e1e120c26380ed8a5203b2270c50709c1133e24184ce8a2b27ac241851288bf414c22f451391be133c4f545099196133c4e0430ba20212ac18545078e7e238227dc8e108b227b2276c8e513e2133e1c48458896317d416c4459819e1162244c387071222fa185c6550155069606a84588197123c0d280cb0962069424480cb061623840d988ae819712240d283c3078205d40c181b711c214bc06588e50e2215c4200850b0a1a14f42a988bb099e13b446944e38a5e15c2185c52f0615) (ReplayFast.packedGroup 6 0x6441c782c3015a0b74245905e85430f0c69e4103974a2f4c387832b0206011c64b8ccf06ce06d459f80cd09da30ec10481b915761fbc3c287910542161410b8d070a7a0bd46cc44ed86e218ec14b81b9077616f455d83451b32112e12284ed042d040e1958521036a1cf422584fd0a4a2fac15d810319051496292848503060dcc61385130549149629082bb104e2d8227ec1b914ad112e1b8863b052e0d442de83bb1aca32745a28345090e112c122404389fa010a1fbc54116590aee15d83f68a331614289d2492081141e5a08389168221846bc44ef89de2b8a27fcb4510c235ea256c717095913e61c58389168900f60f78026801b003401e408f801a023a27bc389070e2bda277cc3f00d6309a276c4f90f250d4614b8350899f0c3c1a040ed86e203b2254c5250d223c7a06bc48f01ad128e8b2842c857703340678c8281ff0aec07f44898512006a23fc4330bea21f215fc293057d11e61c38c9c87870f0c1c0447781320e0222cc7431a51095629d8254882f35e42158c3c880b1cf46cd43e9993a2afc61f842b1af50f9e32184ee878f0a5c02543c387521964149919904160ffc69f85f70dba373a1e0c2190f590efe1468ffc87031cf43a18d4286e728f457b8ae308562cb21a8c63b1ca90cd65ba828916c10c560e683e685830a5c7894271873e196414a83ff21da3c4c36c823f867a373a11cc20b0752196414983ff233208e434585f7039a0c5210dc659047e0ea41499199175e0ffc38a837104e20b8a08fc11f126503b614b832081970cac2de40bf8bea0f1a008c4990151003600690a90021003619a80cb017e03b4291817504361944006856b0581003619a873911c20cd406580bf0a8200441d6800d0e1e101446f421b817e032c242821b066b0034513800d01961cf4516421b819602fc2a0821b00220eb400680ed0a4605d41e183bf07820e7c1278a270e1e1f5c27f8a0b0eb61e6c202847711be190c3f9800f1311086e2c485870022003419a8375043627f41a8863d0bb50d4607680cb0a461a3c0b484a312e10cd6065856b0aca16242c38011001a03b4291817507860efc1e08a27017e1c3c39e84a90fae28b4089875b08ee190c3e681d70a1614042ac859f0966045c25a40bf801a27aa045c60f0cfd004600689af0022003406580ed0a4605d41e183bf07821d0c3a08a27145a27ac2a0856b0116190c32c847712ae200c404838708b21f4c3e088df066a02fc40e80c705160972198c533020a1c8205fc0270ca21954065856b001a0efc2cf83c70a66041477686630e41022e065856b001a1d0451687390a25004600680cb067200443a182e7144d00464d7800d801a0044045833114661c3c07680cb0a4605d41e183c106560d4449e87ef017e1e121a8c0ed0196148c0ba83c3078206d41a088e50ae62572198c08b0196004407683c307821cf482783310f261e3c1959041127206d41a088e1054a256a05fc0bf0fa90cc607680cb0a4605d41e183c10e22150c27f40bf8a8a13b2045d0a90023003400880cb13761c442a1873d136a022c8558594811703b4065852307820f0c0ba87d50f0a022c07680cb0a46207c1a88961022639da045c99f163a06944b0400d8022032c006853f0a8a150428c88c902722352006c08b00220fa41b9800d0e1e004425d81a70b190036008872b01160fa41b9870f0e8a21e48fb80cb017e0cc400688c911c23e742cb433181da268c20b8a0f0f263e7413c87790701003606585810fe60cc42b5879708b21d6c0068574817f032c4cc89ed1f3a02fa1b9c72b01da032c291817507860f0427f879b08f20dcc30686110196105c3f9859a88f304e414088c913320ea42d1437381da05d4065852306e6200c1e083c309fe1e6c3ea8785082e1fcc4688485208215d445d84e90c8639fc465441791aa188c4f143e98e56058c01381f10db218341e383e9080b03b40ba80cb0a460dcc40187390c8615ac2ba81b513310fa62bf8579077e1c3c3a2887b106e17fc77943c7a39a099403f83e88663032c29f83c3077e1522045c08b05b70c8c36e90ed074a0ffc32a865106620b6c054438193e62c744b443318c1a1c2a16dc4751d023c2206ac2190e0a18342d980a8811703b4008808b0e1e032c2918175077e0f044bb813912fe25ec29f8373100615ac23c84770c861ce406788c48117032c0458977131a04e47ce897f09ca25f2045c3bf07821b7417a86c721da43bc29e86430116056c4f683ff12b6204406a833082b71b7417a850b01b643bc87686550ca206b474a80a881b70aac3cf408b919223847de86651f81004606587430e82022c1c4838500220e0447086c7131900461c28387071200441c283870712036c46280991285036e36386dd07fe1222008c8e512ba263c00890ab082d00460ad80db06a60044426408b81961d040458918834b3ab422b86a9065206b436f87068117022c0d281a7878e0a020d2c0cb0e86160c1c0408b81961d0c202808b14021394507408b880a032c3a080ed0a46105c045856b034e06944f9892f163a06a43c4868f101a0b6a0d2c0cb09d213944e2892d0c2218e431f87f703e2253c2cb81a5017d022e04581a684f31c4c27b845706f61aa428185010c62189c13c81d106861a3439986550359069e06581a713e6259c27483290d5207744e241a78196)) (q (ReplayFast.packedGroup 6 0x25e1408371096e0a041b88597012e166c1dd8345124a3c3a04bc59705020dc42cd83bb06860d1404b860d0c1208041e685950c5610946ea824484030a0404b86110272167a04bc28106a2025a0c3c0cd0b19025e140859706e215d42cd81b50e16080421280e30cfe19dc1dd8345048a1124056864300a61b0c1c18349068e0d0c09c8453017a11540a384d10b3e124c1e684b30b4a044c0b5853d0ad2168404b80b30e7a1cbc4398779030e2acc521822f14f102ce05980cd0ae502ce59a80d115fd025e04b80b31e8d16862bf85a10e7a35541178b288b4332f42d08aad1656067c9248e768b43355c0688c7e8b3f05bc27585768b3b37b4122459b86560a02042c717039a02122cbc2970501165617982190e0d163e1ec84328b1b033c644458995be1cf456e458395fe1cf457e458196561cf459440af9fee02ba2bfcc7f0e7a31f22bccc930e7a32522bbcbbb0e7a2ee22bac1b9050115ce0678c8a85030a045d48401050215963a18bde8abb03440668b308a9b0d9c1b28aa285031004140849f8ac20942140c5610ab2058c36d8281068a127a2a4c41d08263de22a3cab51aea0bdc68045418712150224fc49f037d054610c8150893f0524411816d093d150614588f5054913762a084dd162d150606780d115dd14ee2ac8fb88a4b182405445078cfa19ec30481cc841f083c18944ff8bea17a421c41518db61c0c3088150867f0e2c1c28b1285eb031c40e428f8ab20bd20a8c4930ab21b6c19f8151051d13760668c6689b313740a8c4d902a223ba27ecfed02e513e668d8a97163a32ba258c14d0ab643e425884da89ef0c441f8447788ee02f401844ef9f963e54074903c89db0d0c0f644d39912033c57e44979f86409c0748f7486ab21348f5835488f3187c054447788ee00c215fc2bf01c504b6221812c88ef043c856414782a2051a218c4930a62116a20bcb230e7a2c820a3c147006110465a7873d1699101614b839987323f521f4cbd302f606a404782970c720dd44928f13068a2b0a1dfc1b5011d0e060dc808e866b1b0c1ff425f83a219540eb408f82f6023c3e78637091a06ac173837b066a0e0412f83cb007642e405683d7157a0efc55e8d9b1af22d0403587930ef213546c443bf89de2fec61887930ef206321b9ca6500d5097e0bd808f0a5e18dc390848d0f9e0f2c85c80550b92212c3508373050a097c1dbc1c50cf50dce0bd808f0796158c29e80ad00760cd41c083b71af20dcc6b084830202033c5a0437386e61dca1dbcb1b1a52350c68e80cf072e2c9a1c0c52f0c6e1c8424687cf1d3e42ac34d83cb217201544258e550c2219d40e2829886e71e442834335836e023a15dc37f1dc5023e0478bd084570dfc31c83b70351023e0bd840105ce06ac1ac837b0456023c5d2874105760bec6bd8abf187e13e45a280b7051a0b0a15dc507187a144c55e408f86e6097c15d808f071215140cf87410f261e441c083350ef21f6c82083b1157e2a0c188815b151d08ae29b86370e421a3c173837b067606ac1df809904561d046cd8abf19a63a7c855869b1b1a071417b82131a160c8c0e5422b877e14dc31b87211a7e3a7c855869b1a660714275822b1a390efe0d58401011e1d041c08e9f03e20fa2047ca9d182a023c63542fb8cb20bec7dc850107fe1b6436982a1035a3a521c0cabd082e32621bec63f03a10cd627b8c3f17d6309c5718bfb02b620441ad8f17180d00fe695803f005a007c21842a183a2429a11cc2850ced023e2158d2880030004047411f892e047a10dc099043505ee5ea838102f608e40de8b61051a2e9212fc3bf09f908e60bd81bd047205ec12f83330e7e2f5a12fc17b047234a41998d43036e2c6c03581bb0f262a743bc842d015a104211cc381174a0a2c5ba417b86fa365c1be8381050a05ec11c8335187606e455d82a1036a36643f78b3f09da097a1becbd3070205ec11c8335050a1cf45eb82a182320cf4195865907fe134c0a0423997a21cf40bd837107020a145e9832b0b7a2f5a0bdc405037e0e040bd8ba5051a1d0c61d417b88ee05ec202820b06fa0a8423c873f1b321c541d4823888f31d0c150c2a108ef11e41c04405870211e427f809908ee101227fc4771a7913f65f5828b182911e65d2828b0e86325a22cc365031508e611c83568703006c5ea410383e218341948e2a8037040c0de810300360ccc1c0873f036e158c24684f9037611e455f43c5891a0b721c0cd430a5a06dc58d8d290ac612341cb850d0376218454e87930ef21fbc2168c15015a0f1200dc1030036116401d8381036e12342b1873f08f313fc3c98779085a1fbc0568c3f0c760b7222cc1030376295a00dc4790206116454e8d4318d634a42b1848d036e2c6c10b801b0f2630543bc863b085a02b416e44798076040a22cc1bb0207040c5e844058e7e36621c0c38b08f1040e3a181030702101422c8c3b03722aec3f787850f22365c0da8b3f09da0b7c1388d9889db033c6bb4459880a0dc408c8d96880b11640dc8405090a35e420284850e7a09c46bd440589da101455e8c3d013241545a080cf1af113b60da873d04e22afc5a28c3f016e128c0678d7a89a743b426986d91b4911661b88119036a086c20243f78a8a0fda1e1c291064a1bb21c0cd3f1a7a040c23b8b1b07020ffc7dc865908b243b436c86d319ce) (q (ReplayFast.packedGroup 6 0x2bec854832506de11542ddc5bd06f632240dc828517e2033c24285ba8b9b121482a41038206174440f85cd193117460b4851f8ba231ba140c5230a3e29c212ac5d30501040e12a8c6e81931214633409f813e032408181b51899040e0da8c6f020617ac6394103820631ba2f8ca7720822fba2f5cac10e7a31c204fc09f019206d45bf45e5971a1cf45c5409f836a032404f81031751178630789e88117122c045409f8192027c0da85610bc2002406986b51cf917862f0854d085634b204fc1b50192027c5d6424f89fe1be204fc0c90bc21794047809f06ee249415384e5049d027e39e809f0856384c60d409f8522304422b82090512027a2f2c009034a15d421582908bc306d42f081af154117860d78ac10a2d177e27284e91a35170614485c0813f188404f43e187c2137a2edc4e51991175e54184e914fd17562ea8a828ba71d043a18ca88ba31d0465342558e863292106c20d2159032612a80c918a6095406487431c2632922e6c4e51921095606482550b9a1d0466e818f19822a1c215840117fd173612a80c90b971d0c66d42559c26095212ecc3509d6308212ac1af05160e1c06483ad02fa1584069874305761ce401383ab0c86195419f80d10856311c11e800906ee18ec12a820704ba1efc3ec82c509ca35ac04e8d90879b30b48208ab285771d0c56340c98b960f3411e8925057603243a084e51999172e1e685cb0b9a0f341d6874118aa058c003808f09ca313a2e6c6a9065209e40ee881f0e8231fc2758c948b970f341d685cb0e8217342e9808f0ba2063c00385d589ca2a022e9c1630ba306bc54545cd879a172c3a083ad0ba2023c2e680070ba613945fc45d38856139465f45d182c61736601842b1989172e19481af0d521d0440f84570b96173455c81dd09d62ab22e5c4570c42207c3a086a906520a2c2e085cb0b9b36e439c45cb987207742e3c4eb18491706104809e8b77415453c43cd879a16ea2d9c6d70b6516ee3a18b8a879b040c87a42a786521abc1e690af0e0e1c3415386090df116e604c80d283c743ac0f145b78c420b722a4c32302e50df62db854906f916de207841908363dea2dacf9108123e122d8cc3b09ce30ca2d6c5e70c2516ae2f780a881cf0ffc32c80e70bee09f22d4c5370c6e1c8434d82e706723a7c1de81d10dd602a2181c5330e4219ec35886a10389041e08390f085530cec181411d855204743b345a78f96003a1e8c2dd07a2045c39b4331877a009c39c85ef066107261de82cd03910bb65c3829d172d07a609b82ed0fe5078e0f481e308cd16961e8846507ba110c01842f99e524282073c3bd07fe3ee428080e683930ef419881050c6207240d6416985f205a20f7ce3719b107260f785ba838f071c0e482c68b3b18240e6859c8b4719641ff86d91b9d12d629584b48b37166c3f945a18c1a18d433f45978d4606b21a7c29d069d126e364830c8767126c3c9437da28210547c841078be247ac13e400d820e0032166c5870caa003a0ecc2950cb207620d4c925059903261de81a3035218fc1be85010b2d00ae87680c9076600aa1bdc371126107660a0882903b10b361bd86a908ae0c7415182cc8b3f2b1c39e8ac88b371e6443b82c889371de4433849a8b2f1a6c399865501510b8e32c90ed05c516363f98c048b17326c6468f9d19310c163858307060a182474045758aea30743a18c4a8aeb1d0439e8c1a80af0e5c3c8886f0e520b7c09980c70fd6015c32191231e021cba24cc4990f3d15a628b8743159515366248741183114d6624873d188d0d5e32b8356871707ec13e402587162d3a005c00b0049105e20b87410e862d4228bcaa30e7a2a9224dc36d216210b408980ad05a63c14122447782ea1e347fd444582ea3fec1b4878c87d3290c599842b15d10f0e1ca87110a690ece2f98e8086af182c33e433f86ae34b217fc71505fd097e2c8825e85570e2419f422b924a08aa11ec00907d1036e36b80da84770e8411d41eb86ba07aa04fc369013d05a61de837b055605a428187230c6206b411e8e2e86af1d0c6c1415182a2026a155c37b02d21c92148cd310e7a34ba0a8c56f0ca20542140cc710e7a31ca127cd3b0e7a34e210ac42b183108061bd81690e4507de8358c72821f3ab435680a8812f111410a4045a03e153465c402584160092004c281012e043c0308009036a421c03f834102ce0dc4148839907860e6c10584df008a02e40fb400986820e6c148820b06e21fac02b85f3001202141e183990a36448c26f802103ef0ab428b835682371944127410f8556165c04b828106e20ecc087863b091619fc33d8429085e0f4406080bd080a15a40a381f6821f0ecc2cb828106e218ec24582e50cfe030405e860b080a07fc0a3820108ee126c08d8db3084a09040b6810e8ad30dc40b885bc8767165c04b828106e210041d985bd00b90ece1d9816d080201742ac91df0ca2093c2b484930ae714c41ed84b28ad32f2c2758bb683ef07dc26f455d83fe1db42f68676896f05940b58fbf08ed1156653873d19490d261a484de862b157464380cf15f50aae14081b501c5093e1cf824e83ef464c2f79208804b07dc155802506ad0aae15581f9062911260688ad686971404909410f8696044408743ef8b16465a1ddd023224a03bc7b9434989321bc21a3c07500f21692100c3ef010d) (ReplayFast.packedGroup 6 0x5c84f83bd07560b441e881170916191c258433588f61ce401385ef04660ee425d86f50d0a0b42186c335061911ee119856108f50ee62d4823280870344104828900860ee226cc60f0916163a119c2330aca2ea21f6c29323310c4636d870a846708cc0048ff102c6026c36d864300221c2c1878ff507da0c445b78ba102ba2d62188c74306b615045bd4011813619442b785590c22183400884d884670b6c2b98311046607c482f83d38b0e122c2f0431182f614fc3a184df0132009c39c86c30c862f0c5bd8b9b090a0344145831107a612643ed84c30ec115ce0d784df02f6139482f83371745137e3a1817b09be0ffc36183ed061a2e6a26fc3ed0e86137c3a18b9a89bf008c1458b7a89330d6c39843ed95a61d0c56e42a1856a088c15041038ae60fd434e810285e7302c39e8c0c83eb3a7c17984df07da07d4054833b093117fe60984eb181d17f63878f228bf7291439e8a428bf32a5439e8a928b97297c39e8a5c8b4f172c65b43a5874a0ef48ef85a7001e14043188720817f02fc01345f783220b722f9c74117c117ae69087431ad5174e31b8e548a9312bc2a445a5871233aa26cc6db09b2026a073c2fb01cd085630682148a9f14c42d2431787420c5a15dc2bb154109fe2a7827e83ef41940fb443f8a5610fa045c633011505161c481448b870dd48fd412f897604ba166c5910599126636a849884bf161c12f420d80363142033c2af00cd00d605e820c800300d4000455b86fe3c3a26dc3d71cee116408980ad09b61eb42e1817c89b71eb449984950d71110651e84e5147509a61348cd085ab031c321841e84d313946654145872e0e4c639411d828a0472073c65907520b9c16881c901ce0cf435082690505050614e82d50fe5039e0a0833d01cd08ee3bc823a82fb191c8e741258926156c0a684db23c217d40be871308d611040828783217612c413a812506721c8a2e8d0a30986453a111c2230c3d144e02a82dc838f311c3a18c18833f144c6be400d90ca21ac3c89169033a1e443878177033e071c00645cd89d22aa22ddcc1309ca30522c6c58d182915a61b7832523f51486290852314d114e62728c348a3313945e54517a24647cc2f6843887bf448c1ef91f2847708ec5b242cf859e07947f944ed89d213946ad423ba082296a0e5c1c505460c7411d81cb03221226111877c8863384c6c84417948a3fec57543f7a0822ac21f4c53f07ed0f7e2fb84de84d309a41ef4103838a040a1e6c5690e82145a148c2910e861d046c341f384761ab434f81f3044606440e2877c878f140c43843b789160d5c0c8808b076d0e2e32b838a86930d2426d428796261cf45884067825e019c854817a825f04bc033801b013e0f1c0048325072615140dc90a907d210c414384170e7a03340cf87930ef241041e68c37045e13ac361877b1845105e05983250372002485483e908620a1c2a28393033e1e4c3bc904116d10a1e00490a907d20e4c2a28585019a1e4c3cb87790f7a0a1c39e8a6909120f32143cab914d613ac14490a1155a190c308848b050e1dea1f4c5450b3e146429a43c780120c941b781390ab21f342de81b90c860a141e383930a8a161406687930f2e1de43de875b2082096c61584850586016423e80b504c10f1e558815d148d0ece68a873d1a250bfe6c8873d1b250a1e102867485030a24850412f80ce006c04f812e842b1824334866f03ab1df4054412f825e002409c81b915820fa439e8aeb148a10ac59a412f801206e45738a4108562cc2081c67b0cfa03b6304819080cf023c033801b01da04bc3a087430206384c203823d1b0e15a42158c4a825f03b47098103080e0a4411e8517085615d2081ce13047a040c3a182bb188e10ac19f41039c260cfc10a8aa081db03b411e853906f2384c20381030ae903b61bc8e130ac2034c2ac823d01da0cfc40887910fb604bc3a18c47050e38b40ae830f0c8604848ef84ed0e6504be29c8c1906f2040e2b58121032a02b412340ed85fe04ba033c09f1c26019c58d87431685019e709802b080e105a015cb1f0e862d3200dcb6b00ce0ca404f810306de006c015892501da0a5c1e38009047a06e41a183450706422c153828120fa1cf457f8c6314f61fcc09b83b2805700ac38d85bb03aa15e22ddc02b0b761cf45f945bb80561cf401585bb0e361fbc3c7886d09d615fc1b68521216a1a3c38f86211caa0a1405985cd191516ee0dc858b8e7a29ea015c02b0b76148c2c58bf119523fec3c2879100d632222c5c6a91f3a069485a85d10b1613a463b45d189ca13ac63c45bb837229e45aa86a9034a174485a8a7309ce29ba015cafd0d523e7457a84eb216a2bc200dc10300ce0e7c1e3810300ce0e7c0258285037204e404f85bb0036174c06c802b0bd617cc5f48c8118b602dc1c782c28be7139400d45eb89ca29c22e9c0d909ca2bd22ddc10300ce027c2dd827915f9174653c8f9d14e116ee1b7832904f216ea081c06702061d0c39e8c7301b2101c63484e518d5101e194856f080e026c328810e8207019c04f8561020606fc5aa80d90ba631c2081c09f0ac206fc033832916aa31c42e98c9309d641f463e86db0ef5019e08185d1013e2bec192871b00ce0dec22a4067864a0dbc38d8bef037229dc05b84550b7a321c14280cf090a128a006c067001a06222e8c09f0206))))) (q (q (q (ReplayFast.packedGroup 6 0x167c1d985230fe61e4c3bc845900c302b403040c9801e127c064817b007e003c02e8295073604641958515067a0d54080860d0c1216543298dce82031c343858ff70d5608140e2844e819302fc19584bb001e010c2748576817f003c02e40438916075a01fc03f0802072201fc00f008600fc3a08b7c807f003c01f804304aa06ac01f804314da003c01f804304e6148c7fd878b0eee1e143c880b704aa02fc31b872721560ce463484e509d6023c63282cb0ba6315c1428c670192188c08082f515dd047e308848b09f60f5c08f843300f202ec7ee812d182d010e02181ab039300fc0aac00f093d0536272808e808700fc0aa8741008629840078575017e18dc393853721560ce46098b1d09ca1e140478791054a13ac5708c0f029a207424581f5002e427c7b84043807e003c0e483cd06c605541ca87410e2202fc8558a9b1532121432484e50086023c14e82cb15190726104836302aa0e543a087110a4610ac2e084770c420a7405f803f039239bc6938ce309ca077a0e4c03f001e0a420aac00f02aa0724535803f001e307405f82d121561a3c61c82f709ca30340efc2cb011d07260e4800f14bd072600780bf007e07dc0aa818705a21a3c855842b166a00fc0078d310a8e35d416584e5077d061e168869b05ce0cf474f90ab0c6e0a940d687930c861de4316904101522ae430484eb0cea122c5564155801e00fc2ba83cd08560a4205fc03f001e147c007803f0ac2034c0d5800f007e153405f842b02aa003c6c241558e8234b205fcaa10e822b22026c5f3175100fe0dc81b5009a42a4007803f02f608f405f8583030e05541658bf318c641041c787850f22218464540bf8596003c05f85fb0bf205dc1c982a5053a1e4c0e4873d078629a20e4cacb0bfa29aa05fc2cb001e05d42918365017e0724388873d039e1e143c882a5050e08cc57441cf9ff62c7461b41c986ca148c0ba800f02ba1e143c882a515d60a1c5a88209039105767fd8b1d187102fe1b285230596003c05f87110e7a0e540e7828715d20a740ae41cf8a861cf4249853106ca148c165800f054a03343c987970ef21d6c7fd84591cee0bcc0568113053a269c25981df18460f74103848701c630b4856822f0c92051c36183e108f902fe1b2852302ea0b2c00780bf15d6105c1438b5104121e140e4c70f081902fe291800f054a1e4c3bc8ffb16d100fe854800f017e00fc0c3c58b14f100fe854800f017e061c01f84e50af1061e02690a9001e0d44274857e807f42a400780bf0b060134195803f02ab1cf45f890410f0a1e440c382de807f2fcc82087850f221fcc2748c630afe035401f40bf809a42a400780bf02aa17ec6be879309d207241a88aab0e7a2ab20e4c86702ee42a400781c90e7a29a45558289035a0f0c2b386110916190c2fc81cf0ce907265658a6b15722ab42548289035a184424583e682ab42a455b800f039212ec007823b0e7a41ec0cf8d7d02aa30da11dc23b033e139459e423b89ca30e205fd0a9001e172c02690a9001e148c05f81c986e20a5c01e83510c760d1412280ad08b21e143c882a509d2160205fc3652152003c11d87110e7a0e5411f8ae91afa1e6443b825b05e60b2405f86c904a6072212dd0a9009a0cac06a803f09d2308a11fc19f0b82188401f84e9165108ee0078b69033e1704310803f09d22caa026d0a9001e167c22a804d036a1042026c523001e0a943c987791ff62c7429a82ff047a148c00782af054a1e4c3bc84db09d20132119c209081907a619181d983861c2a06ac629039e3ac406a41d78c220f5c23f877a835b0a94066839305f105761048476828340f4260902e817f05dc0a040278fe633f2007c00f036a009a007c0272152003a05ac29501960cf42d1403d86e20b02007c027007a02d408b80bf052a07647eb8399213e0cf47dc850d0a020ffc3738659059a0644189844f08ce16fc00740bf804e00f405f80b5022e063c3c0817b02ba06b45bc415d822e063c3c0817b059a2ac453b8a67090a0a24123815d015a190c3e681d70dce064416e848b0b99063e5988a4115f610ac573411786e2101205ac117017e00f401380b50a76086c0c7817a83930a741c781e8831f2e643f9823b0f25046e1fb8c2a816b009c08b8545017e00f438a818f046605ec7d985590c86046c0e48585072603343c987970ef21ef43ad828118561484533848504fe11f41b2818b087a02b405a823f0b0a1e5c3de80cd0c860a1402c826104b507266308c870392188a11fc08b006e11ac12e423394b606b463087f303931e4c3bc85f0835b148c2a282af0b0a067c3c987790a7213a426d8c20831f045c05f803d047a296c5bc85230a8a0abc2c287930ef213a428c84db176d045e56d80bf85b6009c12f839f017e196414a823f019502fe013832b017e009c1bd813902f600f408b8b5316da1fcc3c987792082292208bc37b02720fa412f85850f261de408b8285051216f42908a4716ae0cf47f78e7709d22d7c0898b5b06260f0208bc13907d216143c9839302ee0dec08b819f14ba1c3c791829d1499045e5ae848500b213a4272808916b613ec5af40bf807a009c1bd8acf15ae2b342158a36807b06e4013c47b0466009c1de803d077207243c080bf011e13642764027846611ec0c78335011e1ce401385ef0dca06b42b6823d0132) (ReplayFast.packedGroup 6 0x45838cb501620d8477b802a813b06e404e801b00de000465a80b10e7e0b6c66c40b1800206ac66b409f808e083204ec01b00de026e0008cd480df0004023401b835e06ec00d804d80022b6200dc1bb00022ddc026801b0e3643cc157801b009a0eb403383670056000416d8ef680cf06ec02c405d83fa1f6a02cc00117b101360dd81b90085012e0008694808700045d3403f80023512019c75908e6132200dc1bb003500ae145838711ea35f200dc00103562f6a007c20904b1002e0c880a90c1a19e2004c20b074212b40e2829304160e8425683ed03f2002c0e68240800f134c06880cd16650006003801b0e820024000800f0d520ca40ee8043034a023c40f84e50135006e007800900021aa440f8043065206940ee85df011d003e003804c8003001c00081af000e012c003800f008601740048001013e08ac02c801b051a1d041d390ab00de333424284e520aa0bd4047401b801e010c5bf40018002010c0078b0b0e822c02004c009000f000401f801b000e09e40b4881f2049001e0078001007e006c0218b09000e069c0a68b048037006c0008743007e2b7200dc00f008600fc0008b01003609e458f401b807e0004021802b006614ec047800f00362c02019c03f0002010c0078b0100ce00ac00dc0d920e90006000801b090a01bc7098032809b010c026409b89d2357a00dc0331c260004007804300ba00cc00d822b00b206ac31b82d11d3e012c34d81c500de084c06780a920aa182411c40598086003c02c406f8086003c66287411961012e021800f14fa1d04545401b801e012c00d405d996e1d0466e404b80660004021800f0802012c02ccc030e822fd2025c001054a1e4c3bc8033035610040258043001e0a2482081870e8229f2025c00f01fe4104543403380020026021849e800300047dc850d00120ffc36982b50cb2017419481910f660a82000c56b00ba00241948001041e1ecc0e887070e161a7c2924001801e006c021805d0012101c047832901b209e42a280010e860a2c02c808909ca358c61b86110916077421c843b00961c2c01986430c5237c2000c2a50f2603341c9804300ba0024203808f01b209e42a2817709d213942dd8d4105b633944cd8289048e08241b580b10e1e3a3c3a8829f0001017600485a90012010c007805d02f608f47f8809b0036190c0258c010e862fd202ec05d090a010c0078cc30e8632c202ec4bb001e017404e8043001e1394659405d801e002402e82e3003618ec0cb806f0e86052c0568d2b09d232ea037c043001e15842748caf023e06fa02ec4bb0012003c02e801b07fe19647dc82b50da614042868191054218340f186750916173c037809d8e8609a2037c0430bbd0176021800f09ca017466587431965017627480cd0012003c02e87430516300465d9055023e2a2202ec0090086003c5fa8caf033e047c53e4009801210040048e1301fe010c037853b011e1964004800f0356027482087850f221fcc02e8481090a0e94655405d808601bc29d808f001e01742ed409d801e2a1a02ec06f001206ac07f800f01ce031c02e8a4a80df0024709800f00360a943c98779001203fc82081ab150d012e14481ac8013012c11e800f0086169c27484e50bd60024021863b013a10c43a18e7c8097012c29d8043001e169c19f8485019e01bc7dc850106f204840ca80ad011e142c1ff86c30a8a04ac05a80bf061e0c6c0b38b0d201a46f40f280bb20220b5c3b5829b050a0bac2d28070817f0de409081ed05462c3416740b5808601bc047833709d217aa037c04309ad01760219055051a2ea2025c0430096121419f404b8086003c00d85a700960aec0908379164a010c123814b1831012e021800f0036169c033819f038d010e854804b06de003c19291fb025e010c02e82a7025a019a02ec04300b9012e021800f0bc9010e0dc90a9073e02fc09c825f007a05ec021806f0096036470b8285016a13945af40b5801e006c0bd803f016a11042158ad6816b0e4c0cf81ad0c861f3427485010a1a294c16180ad09ca2a9c0c8848b08c9010e05f813902f60e7c01e832b001e02d427284e917f2010c5fb40b5801e02fc138801b007e02d451c842b160502d600780bf04e2006c09c817b016a067c2ea40b5817e04e40bd832b073e003c126811b016a006a08dc19f0086175a05fc03f001e02fc1b783250ad216f41bd80670036063c14282a507261e4c3bc811b058602b40aa84e90a7230840948c6c82ab02dc52d40ff801e2ffa05fc00f171100fe0078099013d003e007816f007e02fc0aa822b01fe18dc16890ab1d3e1a6c0e282130152182433a848b0bfe1d042e38c3882df02fc0d5803f017e055407f800f0c6e1c9c16890ab1d3e0cec19c833d0d36071410980a90c1219dc33a82850902122c0ae90730e82177c047816f152e13ac54d416fa08241543c280c70f220a0c40e81fb07be0f24569415d8646070c3d1415581fe003c02641018c4605e467640ffa15202fe05f81548193033c07f8622817f02fc01f82950736032415781b902320cac080833b067a06d40b7817b1b96072428a800f0b1215140638ab7001e0abc05c8fd7026206640b9813303361e4c3bc85cb001e073c39e815c8393146c722808109f905be064800f025b13940b74101807e0dc4149823d001e06d408c83990822)) (q (ReplayFast.packedGroup 6 0x15c14c40618c6e41c402b864100c2000433f87cf05310186000852f0ae21844855805c80031c6c000848d00950006246815b0cd63f0416880570cc639d473784570cce190c20085d3064604bc0c3870b0d861b8c255808f001e0a3c000806101a2139c109406189ce066a000c089025e00040f1819f033602dc29382668003023c09783e3058a3aa475290131006202400084e701c61f0410981eb044d003e0a5813d025a0534068800e80af1a94263405380a633840de823c80a708f40298cf70076434a029c05700a633e202bc5a919e9014e11e852d00a61cfc67a8cf7215601742b84053891a08f2023c375073100f6065803d0436073a01ec0cb035a01bc0618371052e011c1958119007a054c08a84370c76109408f805303cd011e03780c306e20a5c1cc804b036a011c04d80d902aa0d042a8830f069e081c02b878500c210b20d6c371052e0e6411f81190471032e02c81b5007a0d141a1832b019601bc061829706e20654026812b045e045436181ae81970dc414b80cb00b1030e03780c3034d04561b882970732012c0da806f0382045404d81fd023200f40d6820c838306d41b882970732012c1078233023200f410981ad868a18ec225411586e20a5c1cc804b06da06d458e81ad022a1a443c287890c421e443e281c10656046421281d305720a741028217047d070658e87850f2208e4023829d042e0adc26780d8835f1c2c197859c817f06d405f804a835b2c748ca84a882670cf419d839b0aa20e5c3c8886f033a0b7c09980c7060e36f420f4187830e07bc1af81ae830f0d6c1b281c0825306e4008404b813e42a4139809f009642a40df404ba15201bc008818700960b4434781a703a206b417b81c6824b098414f404b830e42a40378261002218dc8558331024a0cb412d804b0de6001476b8ed50802052409481e1076243143ed81d7043e09bc1634187a152010a094c12903820d940f7416f830e094c068816e8577023c00d81be856b16840e28506829305240214187819a033c0c342a7802206fa152cbdf17961a445c442a38c12183409142a1851207220c7c20d031e2c74109429f8086071c0d381d1035a096458e878709310a6e29590cd1b0d0a5614a841b0832100c7c342958b6a107420591468523498c0419048851f3dac205841d22550a1e14a81ce8507123433f42818de638ba13fc0e3006909e60df827380de0042138c42f009e212a000c0010b6109be00082ec84d30004137405b8002016a130c0011ded097e00087ba84bb0004793425b80023b0212cc001112d09560008bbc84a7000457c424780023282122c00109e1090600084f2847f000462f423d800233ca11dc00119d108e60008d0c8467000459b422b8002340a113c0011a69084e0008c8e841f00046c742078002365a102c001161d07f60008b0683f700046a341f98002347a0fbc00117f907d60008cc683df000465a41ed800230220f2c0011885078e0008c2883bf000461941d7800231020e8c001170d073e0008b76839300045b141c780022e5a0e0c001153d06be0008a84835b00045e441a7800229620d2c0011afd067e0008aae833700046b8419580022efa0c7c00114e9061e0008c8482df000459741558002367a0a9c001194505460008c44829b00046b4414b8002354a09ec00118f504b60008c1e82471c5c38c80a8823f0ce409e40ff838a11e2033c591064607a437081f90bce0c5a02ec63705a20d2c22f82dc802306ec0218001035606bc0dd80670186006c1c08011024605444d383550259004600081ab035e06ec00d838100ce030c07f86db1fe20a3c008805c81ff000407f80010f7643dc0a68155051a18340a9811f11ea052a0b4c00101fd054e371832302a60b2c1d0870708ea1afa096cdb502590176385812f177a0c3c02e415580021eec1a9812d823e05342af87db0f2204b40a58b48829b000417e411f8002047c39f81ee8297000409681790e7e35fa0a4c0011bbd04b6000812c828703c4807412f8002050a096cb4b02023602095c00117b904a60008f9a824300045da411b877603cc07d8f42818706e406188050235030e00d8381018600443fe831080bb2b64000805d06c20ec43ed879102f22efa08fc0010fbd046e0dd825081ff2d245a540e78fea02a2061c1bb0002006c1c081af100a1ff4061822702920afc13786bb02d6034c3c08ecf092d01760008cd71a1e35fc02e849881b3000464f404780022d1a00dc001003606ec02340b18e7e2f1204ec6d7064d006e0dd80010036027406c80b1195a06e465a80ff19b21cfc66b8805035e039a07fc001196a32b4171809901cf2ff45838ef71cda37da058c001016239cc0dc8af281b3000466a809d8372000400d809d0086036439f80e701fe1dc4000809915b103fe000838901fe0ffc77b86c31fa630241ea8cfa81ff000468884bf1889039e04e80590e36006c171825081b3006c02c809d1ce602fe38d825081770004587817919f502d630883d3015d027604e809f80022f6a04ec001013e02740d78ad900022e5c0008ef7069d027604e80b18bba39d40e086a50c4e18240f4409f8002027400d809f0162368440080011ce60c3468740b18036000417d8bdc813f00046a382fb1a9102760d5802b8002367200dc1bb0002006c04f81b9035e000400d809d008e) (ReplayFast.packedGroup 6 0x45433d85bf0b590216024819880eb019c08c81bb01a602140b880490dee0254246807502860ccc3e780b083c734b40678b1e8163073c06780b11741073e569817595be1cfc56e407580f2041c03a807702ae3f9481781ad098640ac047821f0335055e0d781d11fc6400c81082e11725041e0839039035e40c2083c1a3037e40ba042c17501e603bc03381190376034c1428143020e007c1c5808502ae03748804157891a371c02e8f85035a3de40ab85bf089a086c309808f0ac6130c2858f5502be040a083c14301e603bc1428107039e12346e38dc900ba3e140d68f7902ae113410d808f024213042618d2d1f2a3d5437d815f01fd073e1428143020e03cc0778333091a371c6e48f85035a3de402a81570416146c226833904360b9c0478121016302c45e1417580ce05d407d848d02fb07040d4902f2072037484c417580ce36ac6d4848d1e9206bc0ad81a31e8e3d147a58055089a40a410d909882a33e8c0e98fa882673f140e98fc8823306f403340ffa16e416425a4067847a06e402c813304ea03fc0258067022608f401e82850656046419e81a702ea3ad410e878503da1e4431181e2826708f401e82a1039d03fe099828904ea0a1411e81b9008e073c0d3809f0fde1e1407f812b05b60162099c23d007a072207fc31f050a04cc190805880cf0164139827500de08f401e8285065600040dc825d05b60c84138833b067a073c0338755034e09bc0fb815102661e142168b1d015a077c06a811d0b6605f42a783db088e03fa137c2850fde04ac099878484bb09cc0e7804b047a0a140dc832b04ea00f408c833d02ea069c0e4821d8a520974387806f050a02dc3f7826f02561de42228279043a1b0c40386c084f3154443987930e5e0b5416f427581a60132139c23d007a0a82138c1e50512091c2e1809e84cf006c1c042598b2e2952122c2a517521f3c1468b6484831f3c60c423d81a609e2108c3331fe9082e108820b0189034e0db81b504b206dc069423597321b245f040d3846a06d403782850292082c04c855b01a508d604c8233836a0004128422f802e154c13a422184423da40e09128844306bc0e38f66843f154c1a3421b8aa611aa078c0f701e237d40c2421789421b348d481d4842701b417490b2841b07444134209837a03360da8297039208340268287019a082414283b50372084c51f81a684271e4457282df02550836854809e840f110c06241fd8e1a1c2c0c0867c83f3194c0b141f383e607e458c41f383e62cec0008b3883e71c6c11981f300762cf20fcc1bd046507ce39f8b3a83d70db41b58a4683cf14b486641818d0a16aa07ec0fd05160a345bc8b6506661f3c061c0c317c103f60448bc102f2033c3cb8777007603f45f080ad0e7e0f2c5ef417f830205fc12441e1a08a130c83341d99f8e130c7da41d787f609120eac3fb0481014e20a805283a7104c02941d18906014a0e3c41b00a5070e27380528383102c02941bf8812014a0d7c40300a506b61fe80528353107402941a38832014a033c58700cd04060358100833f0a4c15a412f8a6604ba0cdc5bf04e10036294800c82eb0ea42d14123824608820b1c123046905766c2873f1b0504e606e813882b7103c029413982c604e40df840702720042014d1b700521c820abc05300aa114c42585bf052905560478fbd02f5054e26184c12135053684984c52261050e0a18449159d050e06680cf16e5046e08d83bb02863d8a0a5c0f31e7904f600c867c825f1a8442e412d86fa10ec029412187c6014a06dc0db202d04360f9831d002e1ecc04e81ca81b7420c75c91cc81b32f845d480c38e7e2f7a030c1b7036a012c38d85b8805f00bc121405d88720a54029c0c301b6014c692803b03f1014e06d80c300ba0434347805301b6030c0fc806114a234642b1850b0aae0fd406c8113094d043606180db021a017602e8d22823f123431b8302821b0184528852906da036c06181f91a32158c246855701b21e4c3bc8867085a1c7c05685b680a7036c06181f900a606dc58a405381b6030c0298d1d0186036c06e81f880a7036c061819700a61e4c06c8d1880a7036c0618d1b021a014c0308a510a4e1de47fd8c0f176e018406180db0ef213e41bb831b03f229447388d231d6a044c3268157022b18ec24690b8821b12442a8806114a2036c06185270e2205d436487f3026e166c3c987950fa61d6426484731a31036e0de812081b3030c0358b148187030c01d81208187030c5dd40d19fee0712065c63b0505030e02e873f177101860dd812080bb00045db40579096144c2b140178a063562007c553084d0006000871b002e012c855848d00ba158a000c71b002e012c24780010c6e003c33a40178c6e0c8c00080170c7e015c0d185050fea02a430481d8802f015c00b800121523a7c173833b06720cf43be80a902ba0a6202bc69b01b6140c3904017800219dc007c6090c1a000416882e70d360cf40ea400180021c6c030804b05a20b9c38080570df60cec19c830480031c6c030804b000218c431381e88003030c38d8061009606a40ad80010e2619fc73a828506a60c8c386870b0d4a015c36184ab0386003c30e8295019600f41bf81a30a0206fc1d1810d002e0662065c00100c21c6c025867f06461c3402b90a90531003e200800e818742a420085d305a2))) (q (q (ReplayFast.packedGroup 6 0x2c205ac153029902c60d88010814f06ec0378128814b178c109409381263de40e0913a8127014c0d68f84812313442554027804e35e2045c23517a5020e1af835d148d02060ac805880ff1b1c02c40758412011a039c209036a00f403481b90002065404f804d0392069c0678529041901a62458611216a159c33e81db01160602032c05900020b6c1284061839a039a02bc14901ba016c02b80d31ffe05241088065175a0e5c0dd8a4f0fde01843c2406580b6015c0698fff029208447fa8285183a06ec52381eb0a5201942468c1100d61e4c3bc81890226005c0818c1880cb052402d8057011e3fd40078c190646304c38d848d021a02d40e140618f2221845d0405b80ae0a340a4821100e9015e02d828d00ad016e02d81491fea0a145d1811f1755016e0698fff029208445ac8bad0376293c1b98ba080af2d9c0008b64806b04840e88f84805f0064079801d8ba21314260909c803300d426284c11fc5003e03380190996007403380d300320a1402d802f003a003c03380190de6154c02b80d300c9015e379807300f601fc27f8348805f019c2478018803b019c00c848f00ce0064142802f02e200747fa80810449007600c802f012602440bf8171003a003c03381bb050a082c19980570a361bcc1f783430aa6018413e85ef0ca614b40348207024501a60498091096d018618083de801f018400780d300f60196843801c80c30064033848f001e0594017400f8106003c1124035a06e130c7f5400f80ce00642478083001e00d4017400f80ce0064247800f050a0d5c041801d0376034c0508fd7210e02e484a80c507ca0f4c105807300ca01a4030813a8107019c00c848f0c22020c3858171005d020e00c806701a60a1402dc01d210e01cc02d4065803210d422e8067050a0cb48b7846900c901a6288806920c5018627d83d7086a01fc050806101c1020630883f903ba1c2c2d081db030101d639f8b6880c3018406f406984ee07e202bc00106660fe430881dd06ae035c32982031fee043c10c8fce805f015c14282e5015a01a4079806701a6006401782850c22035c14282e508ba04b2034c0a500ba015c7a5912300ea1764142808102363d240d1907710661f8c25e8069010620e43b7812d05ca075c25d845d01b5029614280810236006430883af175102160e8864a81030214142805705ca019c00c81bb02ce18443058069065a02040528661044a0ccc329820101b10296142867b04fa18ec7fa4085850a0b94096845d0cfd020689191f31e8e007c26187cf01ba05ea03acf3f01e63d7a034c14b1ea9015e033828501120b9407780fb02fa016c02b81190449015e142808905ca006402d80ef00ae04b422e828280b70acc22e80d680af0a1419980fb00320d5c02b903b1d4240f402d902f2246108413e86612171015e00e80ad01a601a402b80ef01e600ba034c119006a1a3c00e801900ce034c843807b00fe10d41eb824500cb08941428333002e0edc053828080af0464033828500ae2ea414680cb16c9015e01a8119044a0074056801900ce034c02b802f1c46085c815805524c616fc817852d00b640f427f83330de61bc42a985990692048c052814680af04641128067037603ec0328015041601a479e805722463d1c26180dd011d01a6347801900ce0464142815f02ce02043d6834306720b4c122406581f61a3c00c806701a6145c02b8f3d02be03fc79d84a51795015e07d82850232089413e86611e9a16bc79f801900ae046c0b6832d1e760abc25281d5102e20548d98851200a0f3c34b8f450afa1a0434192630b7e04fc0b0903680af0b845cc40358232034c56d806701fa2ea2017cb991782032456d401d81a6019c08c81bb0032123c142803b079600740178fff006a2e845278bab16b237a40804035851a2da439f8b66805f18ec01790e8803b019c06982851fea038c31d82e5006a43a412183c7012205940b58249108a0074088401980ae03cc058801900ca05c4069918b0fce05940ab405781620064042807500ce0464069801702ca1f9c053808f03b203ac8c58037a05e130c7f240198162021403a811900ce034c14282e501f2006401b80571f0a06b47bc85bf0c2617a47ca84c1011e154c0858fd72051015e3d782e4806f03d402981c11f8a498c7e3401980ea02141428067016203e417280370546006407a805303823f1409e8fc6803302c4306806700ea021414280f905ca01a433080191f0a06b47bc8057078a0faa034c0b10546019c03a8085050a03e417280370232034c33d81511f0a06b47bc822f011e130c05c80691ea90546142860905b20b9207cc28505ca00dc07d80f91b4e06bc0ad8f371e6a04f613d8019045e19ea058c08500ea0a1405882e5027a0172099cf3903523f22058c08500ea034c0998079012a013c058918b02a203e481581d3207104ce042807501a604cc8c58106826703cc0758fc7037e3f22058c0f301d604ca042c48d00cd01d603a80d31fae019c246807500ce06ec84f828520c60a140338075023206ec84f80d3210e01fc042805d016201ec00b80a7011e14b42b885550a7a144420080e3018e02b432182770cc2179c32990b9033e1834814869d02c6040c21f8def02261c1c1ac86c3039e06145c781a117590616155882b0f261e643bc8877030a1cbc52f40b18c76) (ReplayFast.packedGroup 6 0x117401d805500ba40a4001826700d2014c20082d10452031400285e7008619ea002c05300ba041404b8669044203ec07981af1e8d000e00980c904ce002c049803f00ba117402a9029000a031417780a300fe11bc02e803b00ce0324000817b00d2015c11082150d0216cc34e809b000600d4007c0eb15ae2e845c184bf1725000e0e38003038244dc8a6871d0071002e03380690026035c31d80bd0182003402e9029008a19a4110800f0016038a007c013001a088402e902900d2013c01b8031023a003a027c01304420174034800b801616cc007403781920034110805d0c12019c000817b00d2013c2ae8e810646050c08d8085006d013e043814f001d011602e860d0c1201fc2868067002e418c1c680610526086404e80e303fe0fd40af8087024d004e064826709c218ec0648d09213219d2008c25900210036034804f02e200340cd91790e1900360b8816b00ea0324047807f0a1a005c027816507b611bc1fa869d03320254422808d00ee0034184870b0c1203b4009800f016900360b8816b002e0fd434e868f00fe11bc24e80a70192023c037853d0002013404f86fb007a041c142807900be02cc0cf81c5008a297c33a862101aa0aac04885290e3e21ac43691690ebe3ad41d882b1001a2c2a048c0bb019e2d4202fc0010e7e001c0e280dd17860484238909d228e44dc884805f03c101e6053806f000213740cf81c50126293c33a80dd0c4201e40ec86c108e234ba03cc0b716b101d603c80c9202d01b624a868507e9014e0e880ee80971b24672873f1a09001602581c10096001403281c72291012e03280051f1206bc7c94005800a01940ad80531f25004e33480a900c20a62002c0a501ee03d407c804b23d6447c0268013038e45542238091000a01b415e8155098a4292036c5e3002612ec03a851d099a4294174806d0f5643ec3ff906f032641a46a8915a809703e405280f7002642643d2801520520334223804a81f3019407a81c7228503de78a8ee50b7e08da07ac0a51efa3e5c02685bf1ba2004c84c87a500ea005442580cd088e018a052c01303523df46e881a31f2602947cc8d511e9e0134223809123d600147b080f5097601d428e84cd0a123d5a052c1a31f26374400980a5000a02460268447012102960d18f931ba2004c026844723d63d8407a84bb00ea147426680a51ead03d60aa82bd098a3d5a077c15d1a5903ae6088c2d0e7e30ba073c2dd00fd029634180a4817f00fc055c07f01ae143405f8093814e1bda01fc03f0125022e034808e808717a41048673002e010c047808b015600748a781c102ca3e52055c08b041217a433980170086023c304866f02b606bc0e3913f1f1e04d40b2807f05ba006405380670dee0a4c18a408b8bd219cc00b80430bce02ac30485ed01ce05c40b283090115039e10485e90ce6005c021808f0bce02ac30484c101ce3e147c5872d03a23612073c1c724a6452a054c0a9038a088a072c0e703460392073c0e7035e056c89e40e7a28206b48a340e5837e074c89d40e18bd2184a06fd03903523d2206ec0dd034606fc8a540dda2a206bc8ab4011a372004206dc2410021035e08a801081a7079c00840cd84360042065c10d0021032606e8010817f46ec0084017802e004205dc29b002102e62718010815702ac00840b18616004204fd0cd0021026e21f8010807700ec008409987960042040d0b9002101fe2b1801080eb154c00840738a560042037c557002101a60de801080cf06dc0084065891a0042031c571002101662978010809b14b4008404b80c60042021c0e5002100ae0088563091a17da00dc0792105002e306860901da0714244800a80230164008806700e5004602c804300de00440cb82a6802301940088001017e05a2008c011049a006c03780110096003c130836107621f743bc802b016207c40d386ab1d6a044c1ed84b88057000409c817b001e012c1b0801b00de09841d887db0f2202ec3f9804c8037006c1c48387070a00ac04c8e730409006e12f801b04b5011e5ff8c35031a291a01fc1c7035e056c7bb403d83b607f2015c253047e006e03f823300b10046008812b0086006c000805880371cfc04f4011807a00ac245801b0e3600fc008820900de099c0338069034e09a435d809b22663ee432c83570a02143433d867d0c421b0405680f708c215ec7b6403d807e004415d402b80361c6c01f817b0022070c0f9820f04ce019c16d81a7045601bc3f981f50f26008c3bc82270fde00f40ef401b8056012c00d880500ea020200dc04b003600ac08b81fa8057012c16d80b9009600ac1d280470c6e19fc73a80cd0101011e33486611cea011c04040b980960b3401f80110916440405c802b215206ac04040b98916012c0008e7321da05ec0f281a5048e001c071866b05120484809401b809600fc1d680810036023a01fc03f0f02012a01fc06f0e3600fc09c85591f72082435d82690022026e071806702de406a01fc781027204a401f81a6802301bc0da80110172069c0408139009600fe01f8239041e13dc04d40b9836a01bc008808104c206d403780110102012c0d380b9044e08ec1f881ee817306d4037808f00ce0044040804b00b207c404c8187034e09541d887dd0ef2063c3f783d30172070c0ef40b9807a060c040824b00de0492058c1b300de)) (q (ReplayFast.packedGroup 5 0x306c6168c0b02f2126c3c98c010ef2116c8218527186d004602680111a9e361c68b828d02f2008c3c98cdf0ef2116c26a8d94802301340088d2f19fe1fcc24d879319861de422d84d51ae500461cb854b019e04043c987950f321de43ac88771ff6114426a84f51a72012c682828d08c604dc038846d0991003e0048001014e2972006c003019200241e9807f0a1a00ec005861100020014053848b015a0b747ee86290c7607a452e854b02ee02dc6258c2d186e302c388806b0922149c09b86c90b361e4c3ca80330fa5002e004800100ce01a4590803b02e9002601d800900ce000c03480a709162c7c6a68aa1072e002c6a5836d0a5200343f7818b183202b431d80e6801b01a40338b1f000a1e143c881e3105d002e0018069000a029c5508067163e122c05c80db03c60da441787930ef2114426a8d368013019c0018069014e030c200808300b6004c0068009061e05b41d887dd0ef218dc709802d0015003605680988013004400180c3001e05940048067000a100402c80a7019200543dc863705a20b9c70983d300520cec19c800d0d0a0c1c00c8adb019e009a00ac09901850046001800f02d6122c00b8932801f0024001848b086a0f5c06180030012122c02e860b0022019c0098401017214f4053809905ce02b40288109001d004e1c48024801f00340ce8ada801b1e4c3bc800b808e296c26a8bca8013030c00180a700ce002456d8be114b62f0403587931c260f5c3bc8b89163a2f2a004c0030916030c05c850d080201a405380c9001204b418c90490c1e0bc414880110042005400f82e502e619bc14c8131025e02a2004c0030916030c0648429003618dc33a40058192022a001c065000a000c00680aa800701a400180c90012426403f82dd0cde18ec02b8220801300140338001019201a4047800300ba04b480b84ab0162342415e826b002a1c0c33a863b0b8a1abc2a4800903a2003a004c13309de037c26280e91ea900160348003013200ec06c40038012004c0648267000a039403387b9020e012422e8003012a007c18a82930cfd002600280490026002481480be8013001400180c900760074004816b00150076009845d017d002600281650026000c00e8069019201cc0aa8009016900760219261010100260648013000a019c3dc802f011d001600280c9002600fc026845d02aa00ec02a805d2052019c2df844d000600c4004801d0016050418a80350b26184a01ac1c5015217b4021827c803b16fc0af80e10039002601d80670b7e032413380a10452421c03d801d0de601f41a682a90012038a018c16d02ce0074005c06d008100160648013007e) (q (ReplayFast.packedGroup 4 0x36b406480d309f600042c99095001a4734010804d00c61444287850d06520c8c1878611014e0ab400284650cea007c90c826d24150016003806700d20014053863b001e2b4c5d68b8f069e2dfa007c73f16d2297c1ce8b9c801b0024001848b1caa1174172400180120ca4191800302e2000424580c90d7e093c131400b8012000c24581dd0b921844006804d00c614f428680d31b5a0594044803d050a1a3c7fb8007002e00040338069014e0f5c057900d0492003c0658293038a19d4310845d04ae031c0058069014e001c0f580c90a5208b438f88650f220044415858c8023001c033806915d61cfc570400f84fe0a62006c0090006122c30881dd0b9200f4142870b0d863fdc003806700d2029c06483f3084617d41328de3239a05cc069804d0042044c25786f900c604c40c8802b039614f47538675015a050c1c1864300160db42518eb51d161e14078886f0e5e2b7a005ca5f0e7e293a003c00b00060024308800100ce01a400280a709160324026803b00fe14341e9800d001e39542328e4b0cea00441498007028a20bc3c9877917562f341188a5c8023000c004861100d2029c24580c9003e420c6d6817101a20a62007c00d0006032400483d300fe00ec026800b0916005c3088001000a01a4314863b03d2003c40c80111896) (ReplayFast.packedGroup 2 0xc004861109160324000843b08fe0e42000c00307b2002400583290006122c0b88dad06460c3c06480d3009a13ec00085930b3242548e6800d000e098c34380050012000c24580630a22143c2868611014e119433a801f243209b432f40078006002c0b8848b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31983 : (runProg 6 (evenMask 217) (s31983,get4 s31983 0) p31983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h64 h72 h76 h80 h84 h102 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,Z7097,(R u1 Z3 1)⟩,⟨(R Z985 u84 84),Z4667,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨(R (R Z2651 u20 20) u56 56),Z6092,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z128 65),Z4123,Z7320,(R u65 Z128 65)⟩,⟨Z1199,Z5120,Z1199,Z1199⟩,⟨Z2030,(R Z5559 u103 103),Z2030,Z2030⟩,⟨Z2893,Z6386,Z2893,Z2893⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4291 u20 20) u84 84),Z7591,(R (R u8 Z377 8) u16 16)⟩,⟨Z1406,Z5236,Z1406,Z1406⟩,⟨(R u109 Z2313 109),(R Z5686 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3093,Z6606,Z3093,Z3093⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4494,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),(R (R Z5342 u20 20) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2500 49),(R Z5831 u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3427,Z6845,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,Z7119,(R u65 Z25 65)⟩,⟨Z1107,Z4707,Z1107,Z1107⟩,⟨Z1847,(R Z5470 u60 60),Z1847,Z1847⟩,⟨Z2734,Z6136,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z4163,Z7368,(R u65 Z221 65)⟩,⟨(R u29 Z1267 29),(R Z5145 u60 60),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2150 44),Z5579,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2978,Z6454,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z497 76),Z4322,Z7625,(R u76 Z497 76)⟩,⟨Z1446,Z5266,Z1446,Z1446⟩,⟨(R u45 Z2332 45),(R Z5714 u60 60),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3205 u128 128),Z6676,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z750,Z4528,Z750,Z750⟩,⟨(R u93 Z1590 93),(R (R (R Z5365 u20 20) u84 84) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2520 113),Z5868,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3493,Z6889,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,Z7165,(R u1 Z42 1)⟩,⟨Z1143,(R Z5070 u60 60),Z1143,Z1143⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5500 u60 60),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u102 Z2780 102),Z6196,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u102 Z292 102),Z4202,Z7514,(R u102 Z292 102)⟩,⟨Z1344,(R Z5184 u60 60),Z1344,Z1344⟩,⟨(R u44 Z2197 44),(R (R Z5629 u60 60) u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2998,Z6486,Z2998,Z2998⟩⟩,⟨⟨Z538,Z4374,Z7742,Z538⟩,⟨(R u93 Z1488 93),(R Z5300 u60 60),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2384 45),Z5741,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3274 64),Z6736,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z830,(R Z4559 u103 103),Z830,Z830⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z5394 u20 20) u60 60) u84 84) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),Z5992,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3543,Z6974,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,Z7229,(R u1 Z90 1)⟩,⟨Z1175,Z5091,Z1175,Z1175⟩,⟨(R u102 Z1972 102),(R Z5529 u60 60),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u120 Z2867 120),Z6264,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4247,Z7555,(R (R Z349 u72 72) u103 103)⟩,⟨Z1368,Z5211,Z1368,Z1368⟩,⟨(R Z2240 u108 108),Z5653,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3034,Z6548,Z3034,Z3034⟩⟩,⟨⟨(R u76 Z593 76),Z4427,Z7846,(R u76 Z593 76)⟩,⟨(R u29 Z1504 29),(R (R Z5321 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R Z5776 u60 60),Z2435,Z2435⟩,⟨Z3341,Z6813,Z3341,Z3341⟩⟩,⟨⟨(R Z930 u84 84),(R Z4623 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,(R (R (R Z5416 u20 20) u60 60) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6038,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3617,Z7058,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3688,Z7102,(R u1 Z8 1)⟩,⟨(R u29 Z1044 29),Z4676,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1826 44),Z5449,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2659 120),Z6113,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z141,Z4134,Z7326,Z141⟩,⟨(R u8 Z1204 8),Z5125,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u102 Z2067 102),(R Z5564 u103 103),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u113 Z2933 113),Z6412,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4295 u20 20) u84 84),Z7597,(R u65 Z434 65)⟩,⟨Z1410,(R Z5244 u60 60),Z1410,Z1410⟩,⟨(R u109 Z2317 109),(R Z5695 u60 60),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3102 u108 108),Z6614,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4503 u60 60),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z5349 u20 20) u60 60) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R Z5840 u60 60),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,Z6851,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z7128,(R u65 Z29 65)⟩,⟨Z1116,(R Z4724 u60 60),Z1116,Z1116⟩,⟨Z1854,(R Z5483 u103 103),Z1854,Z1854⟩,⟨(R u120 (R u102 Z2763 102) 120),Z6148,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4172,Z7491,(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),(R Z5154 u60 60),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,Z5586,Z2161,Z2161⟩,⟨Z2985,Z6459,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z501 76),(R Z4339 u103 103),Z7652,(R u76 Z501 76)⟩,⟨(R u76 Z1455 76),Z5275,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2339 45),(R Z5726 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3209,Z6684,Z3209,Z3209⟩⟩,⟨⟨Z767,Z4534,Z767,Z767⟩,⟨(R u93 Z1594 93),(R (R (R Z5370 u20 20) u60 60) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z5958,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,Z6895,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,Z7203,(R u65 Z62 65)⟩,⟨Z1147,(R (R Z5074 u20 20) u84 84),Z1147,Z1147⟩,⟨(R u102 Z1954 102),(R Z5507 u60 60),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2807,Z6212,Z2807,Z2807⟩⟩,⟨⟨(R u8 Z302 8),Z4211,Z7523,(R u8 Z302 8)⟩,⟨Z1350,(R Z5191 u60 60),Z1350,Z1350⟩,⟨Z2215,(R Z5635 u60 60),Z2215,Z2215⟩,⟨Z3018,Z6502,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z543 76),(R Z4390 u103 103),Z7771,(R u76 Z543 76)⟩,⟨(R u93 Z1492 93),Z5305,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z5746,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,Z6740,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4565,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5398 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),Z6000,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3581,Z7010,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,Z7278,(R u1 Z100 1)⟩,⟨Z1181,Z5100,Z1181,Z1181⟩,⟨(R u102 Z1976 102),Z5535,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u120 Z2873 120),Z6284,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4256 u20 20) u84 84),Z7569,(R u8 Z354 8)⟩,⟨Z1380,Z5220,Z1380,Z1380⟩,⟨(R u44 Z2247 44),Z5658,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3042,Z6560,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z599 76),Z4447,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1508 29),(R (R Z5326 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z5782,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3357,Z6821,Z3357,Z3357⟩⟩,⟨⟨Z934,(R (R Z4637 u60 60) u103 103),Z934,Z934⟩,⟨Z1788,Z5424,Z1788,Z1788⟩,⟨(R u113 Z2603 113),Z6054,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3633,Z7064,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,Z7108,(R u1 Z15 1)⟩,⟨(R u93 Z1082 93),Z4691,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R Z5456 u103 103),Z1830,Z1830⟩,⟨(R u120 Z2671 120),Z6121,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u76 Z176 76),Z4143,Z7333,(R u76 Z176 76)⟩,⟨Z1229,Z5133,Z1229,Z1229⟩,⟨(R u45 Z2084 45),(R Z5569 u60 60),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,Z6420,Z2965,Z2965⟩⟩,⟨⟨Z455,(R (R Z4306 u20 20) u84 84),Z7602,Z455⟩,⟨Z1414,Z5256,Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z5701,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6624,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z711 80),Z4514,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1566 29),(R (R Z5353 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R Z5850 u60 60),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,Z6857,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,Z7139,(R u65 Z34 65)⟩,⟨Z1127,Z4730,Z1127,Z1127⟩,⟨Z1863,Z5488,Z1863,Z1863⟩,⟨(R u120 Z2771 120),Z6160,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u8 Z250 8),Z4186,Z7496,(R u8 Z250 8)⟩,⟨Z1321,(R (R Z5169 u60 60) u103 103),Z1321,Z1321⟩,⟨(R Z2183 u108 108),(R Z5600 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2989,Z6470,Z2989,Z2989⟩⟩,⟨⟨Z510,Z4350,Z7658,Z510⟩,⟨(R u29 Z1476 29),(R (R Z5289 u60 60) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z5731 u103 103),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3255,Z6713,Z3255,Z3255⟩⟩,⟨⟨(R u80 Z806 80),(R Z4544 u60 60),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1627 u16 16),(R (R Z5375 u20 20) u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2528 49),Z5966,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3527,Z6911,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3843,Z7207,(R u65 Z66 65)⟩,⟨Z1158,(R (R Z5078 u20 20) u84 84),Z1158,Z1158⟩,⟨(R u102 Z1962 102),Z5516,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u120 Z2815 120),Z6224,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4223 u103 103),Z7534,(R u8 Z310 8)⟩,⟨Z1355,(R (R Z5196 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2232,Z5641,Z2232,Z2232⟩,⟨(R Z3024 u60 60),Z6520,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u76 Z547 76),Z4403,Z7783,(R u76 Z547 76)⟩,⟨(R u93 Z1496 93),Z5312,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),(R Z5762 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3323,Z6769,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1734 u38 38),(R (R Z5403 u20 20) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2575,Z6012,Z2575,Z2575⟩,⟨Z3589,Z7040,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,Z7309,(R u1 Z104 1)⟩,⟨Z1186,Z5108,Z1186,Z1186⟩,⟨Z1987,Z5540,Z1987,Z1987⟩,⟨(R u120 Z2882 120),Z6365,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4270 u20 20) u84 84),Z7576,(R u8 Z360 8)⟩,⟨Z1394,Z5225,Z1394,Z1394⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z5666,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨Z3047,Z6578,Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4459 u60 60),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5818 u103 103),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3385,Z6830,Z3385,Z3385⟩⟩,⟨⟨(R Z959 u20 20),(R Z4647 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1812 u103 103),Z5429,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),Z6066,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3641,Z7084,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7113,(R u65 Z21 65)⟩,⟨Z1095,Z4702,Z1095,Z1095⟩,⟨(R u44 Z1835 44),(R Z5461 u60 60),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2708 113),Z6128,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4151,Z7339,(R u1 Z195 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5140 u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2121 109),(R Z5574 u60 60),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2972 u60 60),Z6436,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4311 u20 20) u84 84),Z7608,(R Z483 u12 12)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5261,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2325 109),(R Z5709 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6660,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4523 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),(R (R (R Z5360 u20 20) u60 60) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),Z5856,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,Z6875,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,Z7146,(R u1 Z38 1)⟩,⟨Z1135,Z5060,Z1135,Z1135⟩,⟨(R Z1869 u108 108),Z5493,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2775 120),Z6184,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z272 u38 38),Z4194,Z7506,(R Z272 u38 38)⟩,⟨Z1332,Z5177,Z1332,Z1332⟩,⟨(R Z2188 u108 108),Z5606,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2994,Z6478,Z2994,Z2994⟩⟩,⟨⟨(R Z533 u12 12),Z4363,Z7725,(R Z533 u12 12)⟩,⟨(R u93 Z1484 93),(R Z5295 u60 60),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z5736,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨(R Z3261 u128 128),Z6723,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4550,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u80 Z1649 80),(R (R Z5380 u20 20) u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2532 49),Z5982,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3536,Z6947,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,Z7218,(R u65 Z70 65)⟩,⟨Z1170,(R (R Z5083 u20 20) u84 84),Z1170,Z1170⟩,⟨(R u102 Z1967 102),(R Z5524 u103 103),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u120 Z2822 120),Z6246,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z340,Z4235,Z7541,Z340⟩,⟨Z1359,(R (R Z5203 u20 20) u84 84),Z1359,Z1359⟩,⟨(R Z2236 u108 108),Z5646,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3030,Z6534,Z3030,Z3030⟩⟩,⟨⟨Z554,Z4414,Z7810,Z554⟩,⟨Z1500,(R (R Z5316 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u109 Z2420 109),Z5768,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,Z6796,Z3333,Z3333⟩⟩,⟨⟨(R Z907 u20 20),Z4584,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u102 Z1750 102),(R (R (R Z5409 u20 20) u60 60) u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2579 49),Z6029,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,Z7045,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3887,Z7314,(R u65 Z118 65)⟩,⟨Z1195,Z5113,Z1195,Z1195⟩,⟨Z1999,Z5545,Z1999,Z1999⟩,⟨(R u120 Z2889 120),Z6370,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u8 Z369 8),(R (R (R Z4282 u20 20) u84 84) u103 103),Z7582,(R u8 Z369 8)⟩,⟨Z1401,Z5230,Z1401,Z1401⟩,⟨(R u45 Z2305 45),Z5671,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3051,Z6584,Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4482 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1532 93),(R (R (R Z5337 u20 20) u60 60) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2493 49),(R (R Z5825 u60 60) u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3397,Z6840,Z3397,Z3397⟩⟩,⟨⟨Z980,Z4655,Z980,Z980⟩,⟨(R Z1817 u103 103),Z5436,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z6080,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3647,Z7089,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,Z7098,(R u1 Z4 1)⟩,⟨(R Z986 u84 84),Z4668,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z1823 44),Z5442,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6102,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z4126 u20 20) u84 84),Z7322,(R u65 Z129 65)⟩,⟨Z1200,Z5121,Z1200,Z1200⟩,⟨(R u8 Z2037 8),(R Z5560 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u49 Z2895 49),Z6402,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4292 u20 20) u84 84),Z7592,(R (R u8 Z378 8) u16 16)⟩,⟨Z1407,(R Z5239 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z5688,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6608,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z671,Z4495,Z671,Z671⟩,⟨Z1553,(R (R (R Z5344 u20 20) u84 84) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2502 49),(R (R Z5835 u60 60) u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3430,Z6846,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,Z7120,(R u65 Z26 65)⟩,⟨Z1108,Z4708,Z1108,Z1108⟩,⟨Z1848,Z5471,Z1848,Z1848⟩,⟨Z2752,Z6138,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z226 65),Z4167,Z7375,(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),Z5146,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2151 44),Z5580,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2979,Z6456,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z498 76),Z4326,Z7634,(R u76 Z498 76)⟩,⟨(R u76 Z1449 76),Z5267,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2333 45),Z5715,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3206 u128 128),Z6678,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4531,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1591 93),(R (R Z5366 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),(R Z5872 u60 60),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,Z6891,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,Z7174,(R u1 Z43 1)⟩,⟨Z1144,Z5071,Z1144,Z1144⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5501,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2787,Z6200,Z2787,Z2787⟩⟩,⟨⟨(R u102 Z293 102),Z4206,Z7516,(R u102 Z293 102)⟩,⟨Z1347,Z5185,Z1347,Z1347⟩,⟨(R u44 Z2198 44),(R Z5630 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2999,Z6488,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z539 76),Z4375,Z7743,(R u76 Z539 76)⟩,⟨(R u93 Z1489 93),Z5301,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z5742,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3280 64),Z6737,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4560 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5395 u20 20) u84 84) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z5994,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3547,Z6989,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,Z7230,(R u1 Z91 1)⟩,⟨Z1177,Z5096,Z1177,Z1177⟩,⟨(R u102 Z1973 102),Z5531,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u120 Z2869 120),Z6272,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4250,Z7557,(R (R Z350 u72 72) u103 103)⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨Z2241,(R Z5655 u103 103),Z2241,Z2241⟩,⟨Z3035,Z6550,Z3035,Z3035⟩⟩,⟨⟨(R u76 Z594 76),Z4432,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1505 29),(R (R Z5322 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u44 Z2440 44),Z5777,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3351,Z6818,Z3351,Z3351⟩⟩,⟨⟨(R Z931 u84 84),(R Z4627 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1770,(R (R Z5417 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2590 49),Z6046,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3619,Z7059,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3707,Z7103,(R u1 Z9 1)⟩,⟨(R u93 Z1070 93),(R Z4683 u60 60),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1827 44),Z5452,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 Z2660 120),Z6115,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u8 Z148 8),Z4135,Z7327,(R u8 Z148 8)⟩,⟨(R u8 Z1209 8),Z5126,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u120 (R u102 Z2068 102) 120),(R Z5565 u103 103),(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u113 Z2934 113),Z6414,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4296 u20 20) u84 84),Z7599,(R u65 Z441 65)⟩,⟨Z1411,Z5246,Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z5697,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6616,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4506,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5350 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z5841,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3455,Z6852,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,Z7129,(R u65 Z30 65)⟩,⟨Z1119,(R Z4726 u60 60),Z1119,Z1119⟩,⟨Z1856,(R (R Z5485 u60 60) u103 103),Z1856,Z1856⟩,⟨(R u120 Z2764 120),Z6150,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z244,(R Z4178 u60 60),Z7492,Z244⟩,⟨(R u93 Z1293 93),Z5155,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,(R Z5590 u103 103),Z2170,Z2170⟩,⟨Z2986,Z6460,Z2986,Z2986⟩⟩,⟨⟨Z502,Z4342,Z7654,Z502⟩,⟨(R u76 Z1458 76),Z5276,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2356 109),(R Z5727 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3211,Z6692,Z3211,Z3211⟩⟩,⟨⟨Z768,Z4535,Z768,Z768⟩,⟨(R u93 Z1595 93),(R (R Z5371 u20 20) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z5960,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3503,Z6903,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,Z7204,(R u65 Z63 65)⟩,⟨Z1148,(R (R Z5075 u20 20) u84 84),Z1148,Z1148⟩,⟨(R u102 Z1956 102),Z5508,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2809 u56 56),Z6214,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u8 Z303 8),Z4215,Z7525,(R u8 Z303 8)⟩,⟨Z1351,Z5192,Z1351,Z1351⟩,⟨Z2229,Z5636,Z2229,Z2229⟩,⟨(R Z3020 u60 60),Z6504,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4391 u103 103),Z7772,(R u76 Z544 76)⟩,⟨(R u93 Z1493 93),Z5306,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R Z5750 u60 60),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,Z6742,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4567,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5400 u20 20) u60 60) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6006,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3582,Z7014,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,Z7285,(R u1 Z101 1)⟩,⟨Z1182,Z5101,Z1182,Z1182⟩,⟨Z1980,Z5536,Z1980,Z1980⟩,⟨(R u120 Z2876 120),Z6288,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4258 u20 20) u84 84),Z7570,(R u8 Z356 8)⟩,⟨Z1383,Z5221,Z1383,Z1383⟩,⟨(R u44 Z2253 44),(R Z5660 u60 60),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3043,Z6564,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4450,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5327 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z5786 u60 60),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3359,Z6823,Z3359,Z3359⟩⟩,⟨⟨Z936,(R (R Z4639 u60 60) u103 103),Z936,Z936⟩,⟨Z1789,Z5425,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6056,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3635,Z7066,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7109,(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),(R Z4698 u60 60),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1832 44),Z5457,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2678 u84 84),Z6122,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u76 Z182 76),Z4146,Z7334,(R u76 Z182 76)⟩,⟨(R u120 Z1231 120),Z5136,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z2110 109),Z5570,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2968 u60 60),Z6428,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z459,(R (R Z4307 u20 20) u84 84),Z7603,Z459⟩,⟨(R (R Z1436 u12 12) u60 60),Z5257,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u109 Z2322 109),(R Z5705 u60 60),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6654,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z714,Z4515,Z714,Z714⟩,⟨(R u29 Z1567 29),(R (R (R Z5355 u20 20) u84 84) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R Z5851 u60 60),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,Z6858,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3793,Z7140,Z35⟩,⟨Z1132,Z4731,Z1132,Z1132⟩,⟨(R Z1865 u108 108),Z5489,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 (R u102 Z2772 102) 120),Z6164,(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨Z255,Z4187,Z7497,Z255⟩,⟨Z1322,(R Z5170 u103 103),Z1322,Z1322⟩,⟨(R Z2184 u108 108),Z5601,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2990,Z6472,Z2990,Z2990⟩⟩,⟨⟨Z512,Z4352,Z7664,Z512⟩,⟨(R u29 Z1477 29),(R Z5290 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z5732,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3258 u128 128),Z6719,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 Z807 80),Z4546,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1638 80),(R (R Z5376 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2529 49),Z5974,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3528,Z6918,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,Z7209,(R u65 Z67 65)⟩,⟨Z1161,(R (R (R Z5080 u20 20) u84 84) u103 103),Z1161,Z1161⟩,⟨(R u102 Z1963 102),(R Z5518 u60 60),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u120 Z2817 120),Z6228,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z314,Z4227,Z7535,Z314⟩,⟨Z1356,(R (R Z5197 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2233,Z5642,Z2233,Z2233⟩,⟨Z3026,Z6524,Z3026,Z3026⟩⟩,⟨⟨(R u76 Z548 76),Z4404,Z7789,(R u76 Z548 76)⟩,⟨(R u93 Z1497 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),(R Z5763 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3324,Z6770,Z3324,Z3324⟩⟩,⟨⟨Z883,(R Z4579 u60 60),Z883,Z883⟩,⟨(R Z1735 u38 38),(R (R (R Z5405 u20 20) u60 60) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2576 49),Z6016,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,Z7041,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,Z7310,(R u65 Z115 65)⟩,⟨Z1191,Z5109,Z1191,Z1191⟩,⟨Z1989,Z5541,Z1989,Z1989⟩,⟨(R u120 Z2885 120),Z6366,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4272 u20 20) u84 84),Z7578,(R u8 Z363 8)⟩,⟨Z1395,(R Z5227 u103 103),Z1395,Z1395⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z5667,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨Z3048,Z6579,Z3048,Z3048⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4462,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1529 93),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),(R Z5821 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3392,Z6831,Z3392,Z3392⟩⟩,⟨⟨(R Z960 u20 20),Z4651,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1813 u103 103),Z5430,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),Z6068,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3642,Z7085,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,Z7115,(R u65 Z22 65)⟩,⟨Z1096,Z4703,Z1096,Z1096⟩,⟨(R u44 Z1836 44),Z5462,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2719 113),Z6130,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4152,Z7341,(R u1 Z201 1)⟩,⟨Z1254,Z5141,Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z5575,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2973,Z6440,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4312 u20 20) u84 84),Z7609,(R u76 Z488 76)⟩,⟨(R u76 Z1442 76),Z5262,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2326 109),Z5710,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z6664,Z3158,Z3158⟩⟩,⟨⟨(R Z746 u16 16),Z4525,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5361 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R Z5861 u60 60),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,Z6876,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,Z7149,(R u1 Z39 1)⟩,⟨Z1137,Z5066,Z1137,Z1137⟩,⟨(R Z1870 u108 108),Z5494,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 (R u102 Z2776 102) 120),Z6186,(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨(R u102 Z282 102),Z4195,Z7507,(R u102 Z282 102)⟩,⟨Z1335,Z5178,Z1335,Z1335⟩,⟨Z2189,Z5615,Z2189,Z2189⟩,⟨Z2995,Z6480,Z2995,Z2995⟩⟩,⟨⟨(R Z534 u12 12),Z4366,Z7733,(R Z534 u12 12)⟩,⟨(R u93 Z1485 93),Z5296,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),Z5737,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3263,Z6731,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4551,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R Z1654 u128 128),(R (R Z5381 u20 20) u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2549 113),Z5984,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3538,Z6950,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3856,Z7219,(R u65 Z71 65)⟩,⟨Z1171,(R (R (R Z5085 u20 20) u60 60) u84 84),Z1171,Z1171⟩,⟨(R u102 Z1968 102),Z5525,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2828,Z6248,Z2828,Z2828⟩⟩,⟨⟨Z343,Z4236,Z7542,Z343⟩,⟨Z1360,(R (R (R Z5205 u20 20) u60 60) u84 84),Z1360,Z1360⟩,⟨(R Z2237 u108 108),(R Z5650 u60 60),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3031,Z6536,Z3031,Z3031⟩⟩,⟨⟨Z557,Z4415,Z7834,Z557⟩,⟨(R u29 Z1501 29),(R (R Z5317 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R Z5771 u60 60),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3335,Z6797,Z3335,Z3335⟩⟩,⟨⟨Z926,Z4587,Z926,Z926⟩,⟨(R u102 Z1755 102),(R (R Z5410 u20 20) u84 84),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2586 49),Z6030,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3614,Z7054,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3889,Z7315,(R u65 Z125 65)⟩,⟨Z1196,Z5114,Z1196,Z1196⟩,⟨Z2001,Z5546,Z2001,Z2001⟩,⟨(R (R u120 Z2890 120) u128 128),Z6372,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u8 Z372 8),(R (R (R Z4284 u20 20) u84 84) u103 103),Z7584,(R u8 Z372 8)⟩,⟨Z1402,(R Z5232 u60 60),Z1402,Z1402⟩,⟨(R u45 Z2306 45),(R Z5682 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3080,Z6588,Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4483 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5338 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),(R Z5827 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3413,Z6842,Z3413,Z3413⟩⟩,⟨⟨Z981,Z4656,Z981,Z981⟩,⟨Z1818,Z5437,Z1818,Z1818⟩,⟨Z2628,Z6082,Z2628,Z2628⟩,⟨Z3649,Z7091,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,Z7099,(R u1 Z5 1)⟩,⟨Z988,Z4671,Z988,Z988⟩,⟨Z1824,Z5443,Z1824,Z1824⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6106,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z4128 u20 20) u84 84),Z7323,(R u65 Z130 65)⟩,⟨Z1201,Z5122,Z1201,Z1201⟩,⟨(R u8 Z2039 8),(R Z5561 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2921 113),Z6404,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,(R (R Z4293 u20 20) u84 84),Z7593,Z406⟩,⟨Z1408,Z5240,Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z5691,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3100 u128 128),Z6610,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4496,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5345 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),(R (R Z5836 u60 60) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,Z6848,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,Z7122,(R u65 Z27 65)⟩,⟨Z1111,(R Z4722 u60 60),Z1111,Z1111⟩,⟨Z1850,Z5472,Z1850,Z1850⟩,⟨(R (R Z2757 u38 38) u56 56),Z6140,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4170,Z7383,(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),Z5147,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2152 44),(R Z5584 u60 60),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2983,Z6457,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z499 76),Z4330,Z7635,(R u76 Z499 76)⟩,⟨(R u76 Z1451 76),Z5271,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2335 45),Z5716,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3207 u128 128),Z6680,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4532,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1592 93),(R (R Z5367 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z5954,Z2522,Z2522⟩,⟨Z3496,Z6892,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,Z7180,(R u1 Z44 1)⟩,⟨Z1145,Z5072,Z1145,Z1145⟩,⟨(R u109 Z1917 109),Z5502,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2801,Z6202,Z2801,Z2801⟩⟩,⟨⟨(R Z294 u72 72),Z4207,Z7520,(R Z294 u72 72)⟩,⟨Z1348,Z5186,Z1348,Z1348⟩,⟨(R u44 Z2199 44),(R Z5631 u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3012,Z6496,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z541 76),Z4379,Z7761,(R u76 Z541 76)⟩,⟨(R u93 Z1490 93),Z5302,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R Z5744 u60 60),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),Z6738,(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4563,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5396 u20 20) u84 84) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z5996,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3566,Z6993,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,Z7232,(R u1 Z92 1)⟩,⟨Z1179,Z5097,Z1179,Z1179⟩,⟨(R u102 Z1974 102),Z5532,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u120 Z2870 120),Z6274,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4251,Z7559,(R (R Z351 u72 72) u103 103)⟩,⟨Z1370,Z5217,Z1370,Z1370⟩,⟨(R u44 Z2243 44),Z5656,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3037,Z6552,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4438 u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z5324 u20 20) u60 60) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z5778,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨Z3352,Z6819,Z3352,Z3352⟩⟩,⟨⟨(R Z932 u84 84),(R Z4631 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1786,Z5420,Z1786,Z1786⟩,⟨(R u49 Z2591 49),Z6050,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3620,Z7060,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3710,Z7105,(R u1 Z10 1)⟩,⟨(R u93 Z1076 93),(R Z4684 u60 60),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z5453,Z1828,Z1828⟩,⟨(R u120 Z2665 120),Z6118,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u8 Z154 8),Z4138,Z7328,(R u8 Z154 8)⟩,⟨(R u8 Z1215 8),Z5127,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u120 (R u102 Z2070 102) 120),Z5566,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z2942,Z6416,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4302 u20 20) u60 60) u84 84),Z7600,(R u65 Z446 65)⟩,⟨Z1412,Z5252,Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R Z5699 u60 60),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6620,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z696,Z4507,Z696,Z696⟩,⟨(R u29 Z1564 29),(R (R Z5351 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z5842,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3456,Z6853,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,Z7135,(R u65 Z31 65)⟩,⟨Z1122,(R Z4727 u60 60),Z1122,Z1122⟩,⟨Z1857,(R Z5486 u103 103),Z1857,Z1857⟩,⟨(R u102 Z2768 102),Z6154,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z247,(R Z4179 u60 60),Z7493,Z247⟩,⟨Z1304,Z5156,Z1304,Z1304⟩,⟨Z2179,Z5593,Z2179,Z2179⟩,⟨Z2987,Z6462,Z2987,Z2987⟩⟩,⟨⟨Z503,Z4343,Z7655,Z503⟩,⟨(R Z1461 u84 84),(R Z5286 u103 103),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z5729 u60 60) u103 103),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u64 Z3216 64),Z6696,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z776,(R Z4542 u60 60),Z776,Z776⟩,⟨Z1606,(R (R Z5372 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z5962,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,Z6905,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,Z7205,(R u65 Z64 65)⟩,⟨Z1154,(R (R Z5076 u20 20) u84 84),Z1154,Z1154⟩,⟨(R u102 Z1957 102),Z5510,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2810 u56 56),Z6216,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u8 Z308 8),Z4216,Z7531,(R u8 Z308 8)⟩,⟨Z1353,(R (R Z5193 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2230,Z5637,Z2230,Z2230⟩,⟨(R Z3022 u60 60),Z6512,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u76 Z545 76),Z4394,Z7773,(R u76 Z545 76)⟩,⟨(R u93 Z1494 93),(R Z5310 u60 60),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2396 45),(R Z5751 u60 60),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3320,Z6743,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R (R Z5401 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z6008,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3585,Z7029,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,Z7307,(R u1 Z102 1)⟩,⟨Z1183,Z5104,Z1183,Z1183⟩,⟨Z1983,Z5537,Z1983,Z1983⟩,⟨(R u120 Z2878 120),Z6354,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4260 u20 20) u84 84),Z7572,(R u8 Z357 8)⟩,⟨Z1386,Z5223,Z1386,Z1386⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5662,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3044,Z6571,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4451,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1510 29),(R (R Z5328 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2470 80),(R Z5787 u60 60),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3361,Z6826,Z3361,Z3361⟩⟩,⟨⟨Z953,(R Z4643 u103 103),Z953,Z953⟩,⟨Z1799,Z5426,Z1799,Z1799⟩,⟨(R u113 Z2605 113),Z6058,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3637,Z7082,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,Z7110,(R u65 Z19 65)⟩,⟨(R u93 Z1088 93),(R Z4699 u60 60),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1833 44),Z5458,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2682 49),Z6124,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4147,Z7335,(R (R Z190 u72 72) u84 84)⟩,⟨(R u120 Z1236 120),Z5137,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u109 Z2115 109),Z5571,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2969 u60 60),Z6430,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z478,(R (R Z4308 u20 20) u84 84),Z7606,Z478⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5258,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2323 109),(R Z5706 u60 60),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6656,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z722,Z4516,Z722,Z722⟩,⟨(R u29 Z1568 29),(R (R Z5357 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z5852,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,Z6861,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,Z7141,(R u1 Z36 1)⟩,⟨Z1133,Z4732,Z1133,Z1133⟩,⟨(R Z1866 u108 108),(R Z5491 u60 60),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2773 120),Z6172,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u8 Z258 8),(R (R Z4190 u20 20) u84 84),Z7503,(R u8 Z258 8)⟩,⟨Z1323,(R Z5171 u103 103),Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z5603,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2991,Z6474,Z2991,Z2991⟩⟩,⟨⟨Z528,(R Z4358 u60 60),Z7680,Z528⟩,⟨(R u29 Z1481 29),(R Z5291 u103 103),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2362 109),Z5733,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3259 u128 128),Z6721,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4547,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1640 80),(R (R Z5377 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2530 49),Z5978,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3531,Z6924,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3850,Z7215,(R u65 Z68 65)⟩,⟨Z1167,(R (R Z5081 u20 20) u84 84),Z1167,Z1167⟩,⟨(R u102 Z1965 102),Z5520,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u120 Z2818 120),Z6242,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z320,Z4231,Z7537,Z320⟩,⟨Z1357,(R (R Z5198 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2234,(R Z5644 u60 60),Z2234,Z2234⟩,⟨Z3028,Z6525,Z3028,Z3028⟩⟩,⟨⟨Z550,(R Z4410 u60 60),Z7803,Z550⟩,⟨(R u93 Z1498 93),(R (R Z5314 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),(R Z5766 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3325,Z6771,Z3325,Z3325⟩⟩,⟨⟨(R Z904 u20 20),(R Z4580 u60 60),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1736,(R (R Z5406 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u49 Z2577 49),Z6018,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3594,Z7042,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,Z7311,(R u65 Z116 65)⟩,⟨Z1193,Z5110,Z1193,Z1193⟩,⟨Z1996,(R Z5543 u103 103),Z1996,Z1996⟩,⟨(R (R u120 Z2887 120) u128 128),Z6367,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4274 u20 20) u84 84),Z7579,(R u8 Z365 8)⟩,⟨Z1396,Z5228,Z1396,Z1396⟩,⟨(R u45 Z2298 45),(R Z5669 u60 60),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3049,Z6580,Z3049,Z3049⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4467,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2491 49),(R Z5822 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3393,Z6836,Z3393,Z3393⟩⟩,⟨⟨Z962,Z4652,Z962,Z962⟩,⟨(R Z1814 u103 103),Z5432,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),Z6070,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3644,Z7086,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,Z7116,(R u65 Z23 65)⟩,⟨Z1099,Z4704,Z1099,Z1099⟩,⟨(R u44 Z1838 44),Z5463,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2720 113),Z6133,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4158 u103 103),Z7362,(R u1 Z207 1)⟩,⟨(R u29 Z1255 29),Z5142,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z5576,Z2136,Z2136⟩,⟨Z2975,Z6444,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z489 76),Z4314,Z7610,(R u76 Z489 76)⟩,⟨Z1443,Z5263,Z1443,Z1443⟩,⟨(R u109 Z2328 109),Z5711,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3169 64),Z6668,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4526,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5362 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),(R Z5866 u60 60),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,Z6884,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,Z7150,(R u1 Z40 1)⟩,⟨Z1140,Z5067,Z1140,Z1140⟩,⟨Z1871,(R Z5496 u60 60),Z1871,Z1871⟩,⟨(R u102 Z2777 102),Z6192,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u102 Z283 102),Z4198,Z7512,(R u102 Z283 102)⟩,⟨Z1341,(R Z5180 u60 60),Z1341,Z1341⟩,⟨(R u44 Z2193 44),Z5616,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2996,Z6482,Z2996,Z2996⟩⟩,⟨⟨(R Z536 u12 12),Z4367,Z7735,(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),Z5297,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z5738,Z2382,Z2382⟩,⟨(R u64 Z3267 64),Z6732,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4552,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5391 u20 20) u84 84) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),Z5986,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3540,Z6951,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3857,Z7221,Z88⟩,⟨Z1172,(R (R Z5086 u20 20) u84 84),Z1172,Z1172⟩,⟨(R u102 Z1969 102),Z5526,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2831,Z6256,Z2831,Z2831⟩⟩,⟨⟨(R Z347 u72 72),(R Z4242 u60 60),Z7543,(R Z347 u72 72)⟩,⟨Z1362,(R (R Z5206 u20 20) u84 84),Z1362,Z1362⟩,⟨(R Z2238 u108 108),(R Z5651 u60 60),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3032,Z6538,Z3032,Z3032⟩⟩,⟨⟨Z564,Z4419,Z7835,Z564⟩,⟨(R u29 Z1502 29),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),Z5772,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3337,Z6798,Z3337,Z3337⟩⟩,⟨⟨Z927,Z4588,Z927,Z927⟩,⟨(R u102 Z1756 102),(R (R Z5411 u20 20) u84 84),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2587 49),Z6031,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3615,Z7055,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3911 u20 20) u84 84),Z7316,(R u65 Z126 65)⟩,⟨Z1197,Z5116,Z1197,Z1197⟩,⟨Z2002,Z5549,Z2002,Z2002⟩,⟨(R (R u120 Z2891 120) u128 128),Z6378,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4288 u20 20) u84 84),Z7588,(R (R u8 Z374 8) u16 16)⟩,⟨Z1403,Z5233,Z1403,Z1403⟩,⟨(R u45 Z2310 45),(R (R Z5684 u60 60) u103 103),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3082,Z6592,Z3082,Z3082⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4487,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5339 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),(R (R Z5829 u60 60) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3417,Z6843,Z3417,Z3417⟩⟩,⟨⟨(R Z983 u84 84),(R Z4663 u60 60),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u44 Z1820 44),Z5438,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6084,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3651,Z7093,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3686,Z7101,(R u1 Z7 1)⟩,⟨Z1042,Z4675,Z1042,Z1042⟩,⟨Z1825,Z5448,Z1825,Z1825⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6108,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z139,Z4130,Z7324,Z139⟩,⟨Z1203,(R Z5124 u60 60),Z1203,Z1203⟩,⟨(R u8 Z2048 8),(R (R Z5563 u60 60) u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2928 113),Z6408,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4294 u20 20) u84 84),Z7595,(R u1 Z408 1)⟩,⟨Z1409,Z5242,Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z5693,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6612,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4502 u60 60),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R Z5837 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,Z6850,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,Z7125,(R u65 Z28 65)⟩,⟨Z1114,(R Z4723 u60 60),Z1114,Z1114⟩,⟨Z1851,(R Z5482 u103 103),Z1851,Z1851⟩,⟨(R u120 Z2762 120),Z6146,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4171,Z7390,(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),Z5150,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,(R Z5585 u60 60),Z2156,Z2156⟩,⟨Z2984,Z6458,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z500 76),Z4332,Z7643,(R u76 Z500 76)⟩,⟨Z1452,Z5272,Z1452,Z1452⟩,⟨(R u45 Z2336 45),(R Z5725 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3208 u128 128),Z6682,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z759 80),Z4533,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1593 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z5956,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,Z6893,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,Z7202,(R u1 Z45 1)⟩,⟨Z1146,(R (R Z5073 u20 20) u84 84),Z1146,Z1146⟩,⟨(R u102 Z1951 102),(R Z5506 u60 60),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2803,Z6204,Z2803,Z2803⟩⟩,⟨⟨Z300,Z4210,Z7522,Z300⟩,⟨Z1349,(R Z5190 u60 60),Z1349,Z1349⟩,⟨Z2209,Z5633,Z2209,Z2209⟩,⟨Z3017,Z6500,Z3017,Z3017⟩⟩,⟨⟨(R u76 Z542 76),Z4384,Z7770,(R u76 Z542 76)⟩,⟨(R u93 Z1491 93),(R Z5304 u60 60),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),Z5745,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3317,Z6739,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4564,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5397 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z5998,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3575,Z7001,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,Z7257,(R u1 Z99 1)⟩,⟨Z1180,(R Z5099 u60 60),Z1180,Z1180⟩,⟨(R u102 Z1975 102),(R Z5534 u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u120 Z2872 120),Z6280,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4254 u20 20) u84 84),Z7568,(R Z352 u103 103)⟩,⟨Z1374,(R Z5219 u60 60),Z1374,Z1374⟩,⟨(R u44 Z2244 44),Z5657,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3038,Z6556,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4443,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5325 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u44 Z2446 44),(R Z5780 u60 60),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3355,Z6820,Z3355,Z3355⟩⟩,⟨⟨(R Z933 u84 84),(R Z4632 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1787,(R Z5423 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2602 113),Z6052,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3632,Z7062,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3715,Z7107,(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),Z4687,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1829 44),Z5454,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u120 Z2666 120),Z6120,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4142,Z7330,(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5132,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u120 Z2073 120),Z5567,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2946,Z6418,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4304 u20 20) u60 60) u84 84),Z7601,(R u65 Z447 65)⟩,⟨Z1413,Z5253,Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z5700,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6622,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z708 80),Z4511,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1565 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R Z5844 u60 60),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,Z6854,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,Z7137,(R u65 Z32 65)⟩,⟨Z1124,(R Z4728 u60 60),Z1124,Z1124⟩,⟨Z1860,(R Z5487 u103 103),Z1860,Z1860⟩,⟨(R u102 Z2770 102),Z6156,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u8 Z249 8),Z4183,Z7495,(R u8 Z249 8)⟩,⟨Z1307,(R Z5167 u103 103),Z1307,Z1307⟩,⟨Z2182,Z5598,Z2182,Z2182⟩,⟨Z2988,Z6464,Z2988,Z2988⟩⟩,⟨⟨Z504,Z4347,Z7656,Z504⟩,⟨(R u29 Z1474 29),(R Z5287 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),(R Z5730 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,Z6704,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4543 u60 60),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u64 Z1624 64),(R (R (R Z5374 u20 20) u84 84) u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2527 49),Z5964,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3506,Z6909,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z7206,(R u65 Z65 65)⟩,⟨Z1155,(R (R Z5077 u20 20) u84 84),Z1155,Z1155⟩,⟨(R u102 Z1961 102),Z5514,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2813,Z6220,Z2813,Z2813⟩⟩,⟨⟨(R u8 Z309 8),(R Z4222 u103 103),Z7533,(R u8 Z309 8)⟩,⟨Z1354,(R (R Z5194 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2231,Z5638,Z2231,Z2231⟩,⟨(R Z3023 u60 60),Z6514,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4395,Z7774,(R u76 Z546 76)⟩,⟨(R u93 Z1495 93),(R Z5311 u60 60),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2397 45),Z5752,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3322,Z6759,Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4571,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1733 u38 38),(R (R Z5402 u20 20) u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2574,Z6010,Z2574,Z2574⟩,⟨Z3586,Z7039,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,Z7308,(R u1 Z103 1)⟩,⟨Z1184,Z5105,Z1184,Z1184⟩,⟨Z1984,(R Z5539 u60 60),Z1984,Z1984⟩,⟨(R u120 Z2879 120),Z6362,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4266 u20 20) u84 84),Z7574,(R u8 Z359 8)⟩,⟨Z1391,Z5224,Z1391,Z1391⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R Z5664 u103 103),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨Z3046,Z6572,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z605 76),(R Z4458 u60 60),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1527 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2476 80),Z5788,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3375,Z6829,Z3375,Z3375⟩⟩,⟨⟨(R Z957 u20 20),(R Z4646 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1800,(R Z5428 u60 60),Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z6062,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3639,Z7083,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,Z7112,(R u65 Z20 65)⟩,⟨Z1091,(R Z4700 u60 60),Z1091,Z1091⟩,⟨Z1834,Z5459,Z1834,Z1834⟩,⟨(R u49 Z2693 49),Z6126,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z194,Z4150,Z7337,Z194⟩,⟨(R u120 Z1242 120),Z5138,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z2116 109),Z5572,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2970 u60 60),Z6432,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4310 u20 20) u84 84),Z7607,(R Z481 u12 12)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z5260 u103 103),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2324 109),Z5707,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6658,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z724,(R Z4522 u103 103),Z724,Z724⟩,⟨(R u29 Z1569 29),(R (R Z5358 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),(R Z5854 u60 60),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3464,Z6869,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,Z7143,(R u1 Z37 1)⟩,⟨Z1134,(R (R Z5057 u20 20) u84 84),Z1134,Z1134⟩,⟨(R Z1868 u108 108),Z5492,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 (R u102 Z2774 102) 120),Z6178,(R u120 (R u102 Z2774 102) 120),(R u120 (R u102 Z2774 102) 120)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4192 u20 20) u84 84),Z7504,(R u8 Z261 8)⟩,⟨Z1330,Z5176,Z1330,Z1330⟩,⟨Z2187,(R Z5605 u60 60),Z2187,Z2187⟩,⟨Z2993,Z6476,Z2993,Z2993⟩⟩,⟨⟨Z531,Z4362,Z7697,Z531⟩,⟨(R u29 Z1483 29),Z5293,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z5735 u60 60),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3260 u128 128),Z6722,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4548,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1646 80),(R (R (R Z5379 u20 20) u60 60) u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2531 49),Z5980,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3533,Z6946,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,Z7217,(R u65 Z69 65)⟩,⟨Z1169,(R (R Z5082 u20 20) u84 84),Z1169,Z1169⟩,⟨(R u102 Z1966 102),Z5521,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u120 Z2820 120),Z6244,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z326,Z4234,Z7540,Z326⟩,⟨Z1358,(R (R (R Z5200 u20 20) u84 84) u103 103),Z1358,Z1358⟩,⟨Z2235,Z5645,Z2235,Z2235⟩,⟨Z3029,Z6527,Z3029,Z3029⟩⟩,⟨⟨Z551,(R Z4411 u60 60),Z7804,Z551⟩,⟨(R u93 Z1499 93),(R (R Z5315 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),(R Z5767 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3328,Z6774,Z3328,Z3328⟩⟩,⟨⟨(R Z906 u20 20),Z4583,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u102 Z1749 102),(R (R Z5407 u20 20) u84 84),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2578 49),Z6020,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3595,Z7044,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,Z7312,(R u65 Z117 65)⟩,⟨Z1194,(R Z5112 u60 60),Z1194,Z1194⟩,⟨Z1998,Z5544,Z1998,Z1998⟩,⟨(R (R u120 Z2888 120) u128 128),Z6368,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4276 u20 20) u84 84),Z7580,(R u8 Z366 8)⟩,⟨Z1400,Z5229,Z1400,Z1400⟩,⟨(R u45 Z2304 45),Z5670,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3050,Z6582,Z3050,Z3050⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4471,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),(R Z5823 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3395,Z6839,Z3395,Z3395⟩⟩,⟨⟨Z979,Z4654,Z979,Z979⟩,⟨Z1815,Z5433,Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6078,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3645,Z7087,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7118,(R u65 Z24 65)⟩,⟨Z1102,Z4706,Z1102,Z1102⟩,⟨Z1845,Z5468,Z1845,Z1845⟩,⟨Z2731,Z6134,Z2731,Z2731⟩⟩,⟨⟨Z218,(R Z4159 u103 103),Z7366,Z218⟩,⟨(R u29 Z1266 29),Z5143,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 Z2140 44),(R Z5578 u60 60),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2976,Z6450,Z2976,Z2976⟩⟩,⟨⟨Z492,Z4318,Z7618,Z492⟩,⟨(R u76 Z1445 76),(R Z5265 u60 60),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2330 45),Z5712,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3183,Z6674,Z3183,Z3183⟩⟩,⟨⟨(R Z748 u16 16),Z4527,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5363 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),(R Z5867 u60 60),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,Z6887,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,Z7161,(R u1 Z41 1)⟩,⟨Z1142,Z5068,Z1142,Z1142⟩,⟨(R Z1894 u38 38),Z5498,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2778,Z6194,Z2778,Z2778⟩⟩,⟨⟨(R u102 Z291 102),Z4199,Z7513,(R u102 Z291 102)⟩,⟨Z1342,Z5182,Z1342,Z1342⟩,⟨(R u44 Z2196 44),(R Z5625 u103 103),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2997,Z6484,Z2997,Z2997⟩⟩,⟨⟨(R Z537 u12 12),Z4370,Z7739,(R Z537 u12 12)⟩,⟨(R u93 Z1487 93),Z5298,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R Z5740 u60 60),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3268 64),Z6735,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4558 u103 103),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),Z5990,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3542,Z6955,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,Z7223,(R u1 Z89 1)⟩,⟨Z1173,(R (R Z5087 u20 20) u84 84),Z1173,Z1173⟩,⟨(R u102 Z1971 102),Z5527,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2839 u103 103),Z6260,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4243 u60 60),Z7544,(R (R Z348 u72 72) u103 103)⟩,⟨Z1366,(R (R Z5207 u20 20) u84 84),Z1366,Z1366⟩,⟨(R Z2239 u108 108),Z5652,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3033,Z6540,Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4426,Z7844,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1503 29),(R (R Z5320 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2433 u103 103),Z5773,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3339,Z6810,Z3339,Z3339⟩⟩,⟨⟨Z928,(R Z4622 u103 103),Z928,Z928⟩,⟨Z1762,(R (R (R Z5415 u20 20) u60 60) u84 84),Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z6034,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3616,Z7056,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,Z7318,(R u65 Z127 65)⟩,⟨Z1198,Z5117,Z1198,Z1198⟩,⟨Z2003,Z5550,Z2003,Z2003⟩,⟨(R (R u120 Z2892 120) u128 128),Z6382,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4289 u20 20) u84 84),Z7589,(R (R u8 Z375 8) u16 16)⟩,⟨Z1404,Z5234,Z1404,Z1404⟩,⟨(R u45 Z2312 45),(R Z5685 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3087,Z6596,Z3087,Z3087⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4491,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),(R (R Z5341 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),(R Z5830 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3422,Z6844,Z3422,Z3422⟩⟩,⟨⟨(R Z984 u84 84),(R Z4664 u60 60),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1821,(R Z5440 u60 60),Z1821,Z1821⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6088,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3661,Z7095,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31983 ok31983)
