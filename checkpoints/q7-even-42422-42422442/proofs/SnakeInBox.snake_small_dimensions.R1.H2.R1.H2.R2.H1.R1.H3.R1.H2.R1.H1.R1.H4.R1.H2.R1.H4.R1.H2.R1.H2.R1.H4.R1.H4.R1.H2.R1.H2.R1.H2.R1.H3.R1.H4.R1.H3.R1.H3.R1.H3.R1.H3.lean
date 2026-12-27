import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s34349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309881) (lf 57349) (lf 57349)) (node (lf 532511) (lf 8265096191712208519192) (lf 532511) (lf 532511)) (node (lf 1548349) (lf 1130534358286712852) (lf 1548349) (lf 1548349)) (node (lf 794705) (lf 7231862345302922264590) (lf 794705) (lf 794705))) (node (node (lf 4899151881) (lf 3416479) (lf 4899151881) (lf 4899151881)) (node (lf 828759099600830600) (lf 8264952079822667284510) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295834821) (lf 1130538757541249062) (lf 14295834821) (lf 14295834821)) (node (lf 15638257863) (lf 1153029266813255702) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 864780749256523806) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 8265042163909842763828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 129757137731780) (lf 1044949473161969744) (lf 129757137731780) (lf 129757137731780)) (node (lf 9224480056519836713138) (lf 6789194543922755797030) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551489900678) (lf 1144019869408149568) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104703966975552176150) (lf 698136016963354636) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 999917328870719638) (lf 9002893888271801679880) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304358772929) (lf 8781587028970692018232) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 6715389547731715719196) (lf 1466531) (lf 1466531)) (node (lf 864795044384964764) (lf 1130512368188047382) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990885) (lf 1153018271159943182) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888523) (lf 711652308504789016) (lf 24740957888523) (lf 24740957888523)) (node (lf 1417261) (lf 9371954882630858309662) (lf 1417261) (lf 1417261)) (node (lf 14430036103) (lf 1130533260654116912) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 9002758795676143108132) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 878297596391964716) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 9371846814931498893376) (lf 11879702701) (lf 11879702701)) (node (lf 130856783577230) (lf 1130538761970434152) (lf 130856783577230) (lf 130856783577230)) (node (lf 13798700558169410289718) (lf 1153035864956862502) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1677893641) (lf 1008923977362178134) (lf 1677893641) (lf 1677893641)) (node (lf 31339772813337) (lf 1044920335097200652) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549285556453179416) (lf 1153056753664835592) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3244301) (lf 1153035866970128452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199943) (lf 7379517370382741323804) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292335) (lf 1130504672546062372) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 6789140490831622602772) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 963853888912908312) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318390243469) (lf 9371846803936382615596) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028805) (lf 1062950677531951160) (lf 7047028805) (lf 7047028805)) (node (lf 8523735087) (lf 8560118002699601379364) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957885309060) (lf 900827139535339566) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638579221) (lf 698136016694919176) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 6493884492663606050824) (lf 1744981) (lf 1744981)) (node (lf 16577798329) (lf 8707746005082144538672) (lf 16577798329) (lf 16577798329))) (node (node (lf 253979) (lf 6420178589958019465240) (lf 253979) (lf 253979)) (node (lf 12953526453) (lf 1130494775464869902) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 1153011673955860492) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 1153051260267364422) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (node (lf 12416589991) (lf 7084324430306089467934) (lf 12416589991) (lf 12416589991)) (node (lf 1153027620231151792) (lf 1130500274633703462) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547813) (lf 1153055654958497812) (lf 16443547813) (lf 16443547813))) (node (node (lf 663567) (lf 900809546141335580) (lf 663567) (lf 663567)) (node (lf 61026049810471) (lf 7896107279136445759534) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035209) (lf 1071964473856475204) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449747505) (lf 1153030367264423972) (lf 7449747505) (lf 7449747505))) (node (node (lf 118207768879251) (lf 900819991971561526) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 891797947497889800) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 7231871349203642138632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 208914457788476) (lf 8781695110963702595632) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1302559) (lf 6715425574329711493144) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 140747891392526) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 8560172032700990390284) (lf 6510338079) (lf 6510338079)) (node (lf 3506477) (lf 1153052362329145452) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548871) (lf 3522875) (lf 548871) (lf 548871)) (node (lf 532509) (lf 9371954879332323426328) (lf 532509) (lf 532509)) (node (lf 4094074925) (lf 140747891441684) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095056) (lf 8781388847497343172622) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13490004103) (lf 3539325) (lf 13490004103) (lf 13490004103)) (node (lf 1044936280432230536) (lf 7379562407478526738462) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14295801989) (lf 828759098861748272) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 9076861016248450646038) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 900806791725080606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 8265105214304626065460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966988999) (lf 1071971070926241872) (lf 14966988999) (lf 14966988999)) (node (lf 7852564533) (lf 8560081975002093977638) (lf 7852564533) (lf 7852564533))) (node (node (lf 31337759301653) (lf 963880284506996808) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669479) (lf 1130493675819008012) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 8560181037701221892104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3285391) (lf 1153051259327840312) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 8264916049926136627228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592287) (lf 1130533258909286422) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 1153029266276384782) (lf 1990887) (lf 1990887))) (node (node (lf 10537246859) (lf 783715955561054232) (lf 10537246859) (lf 10537246859)) (node (lf 26941055082509) (lf 8264925065921484406828) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 1098975076504469552) (lf 4899528773) (lf 4899528773)) (node (lf 1126030764565946538) (lf 7231916400593078714404) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 117108525703317) (lf 864785690951942188) (lf 117108525703317) (lf 117108525703317)) (node (lf 105564995961004) (lf 9371954901322555981888) (lf 105564995961004) (lf 105564995961004)) (node (lf 663625) (lf 1130534364192292972) (lf 663625) (lf 663625)) (node (lf 17114783975) (lf 1153055656166457382) (lf 17114783975) (lf 17114783975))) (node (node (lf 466969) (lf 1144037463741677664) (lf 466969) (lf 466969)) (node (lf 1405154423445291032) (lf 1071941932861472780) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761931) (lf 1152999579327774732) (lf 761931) (lf 761931)) (node (lf 3277077) (lf 9076861041537218084932) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 7822284264148849655836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325167) (lf 936838892849070116) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 6789194534027151147028) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480967) (lf 1008913529116033048) (lf 10671480967) (lf 10671480967)) (node (lf 130303739076749) (lf 7084360467899201519662) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416009) (lf 1107986673805738040) (lf 5436416009) (lf 5436416009)) (node (lf 140203773485231) (lf 1153022670682914852) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47830836387863) (lf 864790095440904244) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864357) (lf 698140414741495816) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852433429) (lf 1152998479547695112) (lf 7852433429) (lf 7852433429)) (node (lf 17248886969) (lf 1153029268558086192) (lf 17248886969) (lf 17248886969))) (node (node (lf 1269899) (lf 7895918115857467949080) (lf 1269899) (lf 1269899)) (node (lf 1515701) (lf 882790748645785614) (lf 1515701) (lf 1515701)) (node (lf 761941) (lf 6789194529629104635916) (lf 761941) (lf 761941)) (node (lf 3260709) (lf 8781695128555888640080) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3195253) (lf 4765048839) (lf 4765048839)) (node (lf 15637880999) (lf 8264916051025648255006) (lf 15637880999) (lf 15637880999)) (node (lf 581699) (lf 1130511269750145062) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 7674584207470803320854) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435924489) (lf 963856087936163868) (lf 5435924489) (lf 5435924489)) (node (lf 91277957880799342247591950) (lf 8265105211006091182126) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044949476249747592) (lf 140754334285892) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047094321) (lf 9002947946860493013028) (lf 7047094321) (lf 7047094321))) (node (node (lf 100615582834823) (lf 1008906378532118582) (lf 100615582834823) (lf 100615582834823)) (node (lf 1499191) (lf 1044920334828765192) (lf 1499191) (lf 1499191)) (node (lf 7986667591) (lf 7674638242969750470664) (lf 7986667591) (lf 7986667591)) (node (lf 1720444884563509310) (lf 1153051258790969392) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 122606218043535) (lf 8264952076524132401176) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056381) (lf 747682760227078164) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 8707800028486463782924) (lf 15101321431) (lf 15101321431)) (lf 3457327)))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1204357) (lf 1204357)) (node (lf 794649) (lf 7084261378811794538524) (lf 794649) (lf 794649)) (node (lf 499757) (lf 1130494776001740822) (lf 499757) (lf 499757)) (node (lf 843877) (lf 1153012773601722382) (lf 843877) (lf 843877))) (node (node (lf 13490135177) (lf 3441023) (lf 13490135177) (lf 13490135177)) (node (lf 7181017131) (lf 9371810767442782191646) (lf 7181017131) (lf 7181017131)) (node (lf 12027736542807803314182) (lf 891809493645049904) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 6494001601647080685604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465157) (lf 1008893184392323102) (lf 29139004465157) (lf 29139004465157)) (node (lf 3288719405) (lf 7896107283534492270646) (lf 3288719405) (lf 3288719405)) (node (lf 16040730767) (lf 1107999867945271376) (lf 16040730767) (lf 16040730767)) (node (lf 16443662517) (lf 1153022670817132582) (lf 16443662517) (lf 16443662517))) (node (node (lf 204823) (lf 1144024269602144328) (lf 204823) (lf 204823)) (node (lf 7010591510958326464662) (lf 1130500272888872972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272585) (lf 1153030365385375752) (lf 6510272585) (lf 6510272585)) (node (lf 3482023) (lf 8560181070686570725444) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 7822203199355556839452) (lf 15369347237) (lf 15369347237)) (node (lf 8523341879) (lf 1130538756467507222) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 8707800029585975410702) (lf 1925315) (lf 1925315))) (node (node (lf 11610988677) (lf 864780748853870616) (lf 11610988677) (lf 11610988677)) (node (lf 90671650296583557193433100) (lf 8264952087519248678956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874311) (lf 140749299908635) (lf 57729796874311) (lf 57729796874311)) (node (lf 892973) (lf 8707655926492527198244) (lf 892973) (lf 892973))) (node (node (lf 99516339626117) (lf 963877534184423468) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 9371954905720602493000) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 140754334613612) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 8707691961886615994416) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 6641530511643681980440) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 1130538755796418572) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 1153002877862707212) (lf 1827037) (lf 1827037)) (node (lf 3326231) (lf 8560226107782356140102) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 12282290311) (lf 8265042150715703230492) (lf 12282290311) (lf 12282290311)) (node (lf 11806208975238779568176) (lf 1062939682415673380) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1153022669609173012) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739465) (lf 878288799225069596) (lf 1006739465) (lf 1006739465)) (node (lf 8707709976289488486540) (lf 7379517380278345973806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 891820488761327684) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911023) (lf 8781532974780047196196) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832446984199) (lf 900827139937992756) (lf 47832446984199) (lf 47832446984199)) (node (lf 93091568025198314593337364) (lf 747682759421771784) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 6124994647185017716744) (lf 117112149942421) (lf 117112149942421)) (node (lf 135256306679992) (lf 8781541988576371720240) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 103914386137229) (lf 7379472332187444281368) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526425) (lf 1044920335231418382) (lf 12953526425) (lf 12953526425)) (node (lf 1843421) (lf 8781442889593360089100) (lf 1843421) (lf 1843421)) (node (lf 3211559) (lf 1153052360450097232) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3277175) (lf 13355786375) (lf 13355786375)) (node (lf 15637815461) (lf 7084333437505344225310) (lf 15637815461) (lf 15637815461)) (node (lf 1630403) (lf 1130517866820010022) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 1153012774138593302) (lf 7986864231) (lf 7986864231))) (node (node (lf 401417) (lf 1008892084880957468) (lf 401417) (lf 401417)) (node (lf 97318524477583) (lf 7896026217641687826484) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027366541) (lf 1130531063107223622) (lf 14027366541) (lf 14027366541)) (node (lf 1657384043480219696) (lf 8781695104366632828964) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 118208171532435) (lf 900827140743299136) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508503) (lf 1071941932593037320) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038389123694614) (lf 1153018270757289992) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358887615) (lf 7305793459875714990136) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999903581552459918) (lf 7379562404179991855128) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056383) (lf 1130500273425743892) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 1153051256375050252) (lf 1827031) (lf 1827031)) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 8264852999531353325596) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 1130504671606538262) (lf 12953559197) (lf 12953559197)) (node (lf 942183) (lf 7674638246268285353998) (lf 942183) (lf 942183))) (node (node (lf 9597722763) (lf 109962102112323) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 8265096195010743402526) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 1044931880975925296) (lf 15503794375) (lf 15503794375)) (node (lf 15638241481) (lf 7674593222366639472676) (lf 15638241481) (lf 15638241481))) (node (node (lf 83418980840616371656237060) (lf 1144003926154002462) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362477613) (lf 9371909859828724056118) (lf 4362477613) (lf 4362477613)) (node (lf 16040845455) (lf 1062977065811017832) (lf 16040845455) (lf 16040845455)) (node (lf 1103514964915290292) (lf 7674737338654227218470) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1677893641) (lf 1008922871206674499) (lf 1677893641) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 891797947766325260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256153) (lf 9076861008551869251592) (lf 6510256153) (lf 6510256153)) (node (lf 3211529) (lf 1153030369411907652) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3293529) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 7822230220953321111580) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 1130494776941264932) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 1153051256509267982) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080497675) (lf 900803493190197272) (lf 2080497675) (lf 2080497675)) (node (lf 90673421238059478307602444) (lf 7379562415175108132908) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259986953) (lf 1130512370469748792) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 1153018272636338212) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 819750800632234030) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16308953267) (lf 138004682096667) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 1130538762775740532) (lf 14295916691) (lf 14295916691)) (node (lf 16577896681) (lf 1153022671488221232) (lf 16577896681) (lf 16577896681))) (node (node (lf 828746454143238280) (lf 7895909108658213191704) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526455) (lf 1130485979371716622) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 6493992581253686394892) (lf 1827027) (lf 1827027)) (node (lf 3490077) (lf 8707908146763358076998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 1543577607) (lf 1543577607)) (node (lf 11879637157) (lf 9371909845535072895004) (lf 11879637157) (lf 11879637157)) (node (lf 141300197695665) (lf 1130538757407031332) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443613413) (lf 8560181044298291658772) (lf 16443613413) (lf 16443613413))) (node (node (lf 122889) (lf 819744752848519196) (lf 122889) (lf 122889)) (node (lf 26941189316623) (lf 7379562416274619760686) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 1044942876092203076) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976913) (lf 7674737337554715590692) (lf 7449976913) (lf 7449976913))) (node (node (lf 84023517546404981246148614) (lf 1008905279020490804) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 828747552714588168) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 7231862342004387381256) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056435) (lf 8781587024572645507120) (lf 2056435) (lf 2056435))) (node (node (lf 846763051944411276) (lf 7084333434206809341976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516139) (lf 1071941932995690510) (lf 516139) (lf 516139)) (node (lf 1810589) (lf 8560117989505461846028) (lf 1810589) (lf 1810589)) (node (lf 3326247) (lf 9076861061328427384936) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 12416589961) (lf 8264925058224903012382) (lf 12416589961) (lf 12416589961)) (node (lf 11953868501719538221060) (lf 1071947981182058534) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986798631) (lf 1153018271696814102) (lf 7986798631) (lf 7986798631))) (node (node (lf 10035389090457404407816) (lf 783715955963707422) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 131403519221903) (lf 7896071253637961613364) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906611397) (lf 1130537660177088582) (lf 15906611397) (lf 15906611397)) (node (lf 16443662547) (lf 9076861023945032040484) (lf 16443662547) (lf 16443662547))) (node (node (lf 6715326495144419672198) (lf 963877535526600768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 1107970729612066824) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 7305793433487435923464) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099197104318) (lf 7674737348549831868472) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6509813789) (lf 9371810764144247308312) (lf 6509813789) (lf 6509813789)) (node (lf 1400987) (lf 1130517865612050452) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 1153003977508569102) (lf 1826975) (lf 1826975)) (lf 3506487))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 794655) (lf 9371900836136794882072) (lf 794655) (lf 794655)) (node (lf 4362575925) (lf 1098963531162615828) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490641) (lf 7305649321597894688782) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9740205143286557491204) (lf 3441021) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936280432230564) (lf 7379517371482252951582) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15369576645) (lf 140748629696550) (lf 15369576645) (lf 15369576645)) (node (lf 15638257831) (lf 8560181045397803286550) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 864777994370547742) (lf 14161191059) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 9371846808334429126708) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 120960239304844) (lf 1130531063778312272) (lf 120960239304844) (lf 120960239304844)) (node (lf 2007157) (lf 7231916401692590342182) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551422750854) (lf 1144019866924638272) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407757334) (lf 698139315498287116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 9076680864566774104072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248821441) (lf 1153035866164822072) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 7084324429206577840156) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 936833944711200790) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1153022669206519822) (lf 1876163) (lf 1876163))) (node (node (lf 3020136461) (lf 878288798956634136) (lf 3020136461) (lf 3020136461)) (node (lf 26941055131661) (lf 6641611587432091074604) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466154191170060422) (lf 1071953478740197424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13355938164705535279146) (lf 9076545771971115532324) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 117108525670547) (lf 810742501865848876) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 7896161332227578953792) (lf 106114751783085) (lf 106114751783085)) (node (lf 130856783495310) (lf 140754334580840) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114783987) (lf 9076861025044543668262) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825410069) (lf 1144031961552699459) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558553) (lf 1130531059214909452) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054145536024) (lf 6493893502061884063756) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3244303) (lf 9003056050843736145988) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 8264961085922410414108) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292319) (lf 1130511269615927332) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 7305649324896429572116) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480971) (lf 963877532842246168) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577765) (lf 8265096202707324796972) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899512329) (lf 1130533261190987832) (lf 4899512329) (lf 4899512329)) (node (lf 69826438324271) (lf 8781478931584518651940) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 1237015) (lf 1237015)) (node (lf 64325255864371) (lf 1130481580922486792) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241820741) (lf 7231754255613330292744) (lf 6241820741) (lf 6241820741)) (node (lf 17248985321) (lf 8781532981377116962864) (lf 17248985321) (lf 17248985321))) (node (node (lf 1286299) (lf 6715326495137909162008) (lf 1286299) (lf 1286299)) (node (lf 106115288703129) (lf 792718756098211854) (lf 106115288703129) (lf 106115288703129)) (node (lf 1126021967398977690) (lf 8707610877302113878028) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3178789) (lf 1153052359779008582) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3408241) (lf 4764852231) (lf 4764852231)) (node (lf 11879637129) (lf 7379472335485979164702) (lf 11879637129) (lf 11879637129)) (node (lf 1153027620231119024) (lf 828753601303609382) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369543845) (lf 6125057705276382412822) (lf 15369543845) (lf 15369543845))) (node (node (lf 5436219407) (lf 900805692213452828) (lf 5436219407) (lf 5436219407)) (node (lf 61026049777679) (lf 8265042160611307880494) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747652) (lf 1130534361507938372) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315726417) (lf 8560226089090658467876) (lf 7315726417) (lf 7315726417))) (node (node (lf 87421443301511) (lf 900827140072210486) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002839869819446395028) (lf 1130512367248523272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 7305658325498614562824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711431637323710524) (lf 8781713125362212110384) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 2080563215) (lf 7084360455804573614104) (lf 2080563215) (lf 2080563215)) (node (lf 1548467) (lf 140754333843470) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 8560181039900245147660) (lf 8523604055) (lf 8523604055)) (node (lf 3359023) (lf 9076897092324469669996) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 794653) (lf 6346391615862070296604) (lf 794653) (lf 794653)) (node (lf 4094074909) (lf 140754333892628) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668572) (lf 9002749776382260445198) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10268778629) (lf 3359103) (lf 10268778629) (lf 10268778629)) (node (lf 1044936280432214152) (lf 7822284265248361283614) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8412670170696942895236) (lf 1130504673351368752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 1153051257046138902) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 954849988058832926) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 9371954894725486215220) (lf 1450033) (lf 1450033)) (node (lf 16040730823) (lf 1130534362313244752) (lf 16040730823) (lf 16040730823)) (node (lf 7852433461) (lf 8781442903887011250214) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910037) (lf 1008916274136809539) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669463) (lf 747682759690207244) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272597) (lf 8707754990291166740488) (lf 6510272597) (lf 6510272597)) (node (lf 3293443) (lf 1153052358839484472) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 6641611578635998052380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523358271) (lf 1130534358420930582) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 8560181040999756775438) (lf 1892547) (lf 1892547))) (node (node (lf 11610988683) (lf 810737553325326360) (lf 11610988683) (lf 11610988683)) (node (lf 59926672416805) (lf 7084360466799689891884) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 1130537658700693552) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 7305703376888051138596) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 878307491996762156) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 7896161336625625464904) (lf 1466419) (lf 1466419)) (node (lf 794705) (lf 1130537662727225452) (lf 794705) (lf 794705)) (node (lf 17114783959) (lf 7231952435987167510576) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410057) (lf 5829873772398985314328) (lf 3825410057) (lf 3825410057)) (node (lf 1405158271937331224) (lf 1130534357749841932) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761883) (lf 6124985642184786214924) (lf 761883) (lf 761883)) (node (lf 3162391) (lf 1153051260133146692) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3260771) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 7896071240443822080028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325151) (lf 1130517866685792292) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 9002803822876323872788) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222791) (lf 1143997876692082712) (lf 11745222791) (lf 11745222791)) (node (lf 6936768500368374268044) (lf 7822230230848925761582) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 1130538758749208632) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 7305793448880598712356) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447000599) (lf 864790088998453300) (lf 47832447000599) (lf 47832447000599)) (node (lf 64325255864341) (lf 1130485978969063432) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 9002650693891923230728) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753999134952) (lf 7674737344151785357360) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1286173) (lf 8264852997332330070040) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 1130511268139532302) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 7305703363693911605260) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 8781713142954398154832) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 15637733513) (lf 9371720695450234617886) (lf 15637733513) (lf 15637733513)) (node (lf 614467) (lf 891803996086911014) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1153011674626949142) (lf 7986815079) (lf 7986815079))) (node (node (lf 401421) (lf 963877533110681628) (lf 401421) (lf 401421)) (node (lf 91277957943850287122169870) (lf 9371954891426951331886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249731208) (lf 936857584546742342) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1657385143260479536) (lf 9076734923155465437220) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 118207768879239) (lf 1008913531129298998) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772796967) (lf 1130531058946473992) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839052823) (lf 8707655911099364409352) (lf 5839052823) (lf 5839052823)) (node (lf 1720444884026638398) (lf 1153052358302613552) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 855771350710796430) (lf 7379517368183718068248) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564851) (lf 1130494775867523092) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 1153035863212032012) (lf 1843423) (lf 1843423)) (lf 3506479)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 6510092313) (lf 7379409283991684235292) (lf 6510092313) (lf 6510092313)) (node (lf 499741) (lf 792718756635082774) (lf 499741) (lf 499741)) (node (lf 942181) (lf 6789194530728616263694) (lf 942181) (lf 942181))) (node (node (lf 900803497552822404) (lf 3473791) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3154468875) (lf 7896107270340352737310) (lf 3154468875) (lf 3154468875)) (node (lf 98531217821732469624815622) (lf 1130512369932877872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 6789149506826970382372) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 1008895937332641822) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477615) (lf 8265042165009354391606) (lf 4362477615) (lf 4362477615)) (node (lf 16040845511) (lf 1130538760359821392) (lf 16040845511) (lf 16040845511)) (node (lf 16443547861) (lf 7305793449980110340134) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759301641) (lf 963886874261880899) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 1130504670935449612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272537) (lf 8560226073697495678984) (lf 6510272537) (lf 6510272537)) (node (lf 3514795) (lf 8707755023276515573828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 7895990175650529263644) (lf 12148056197) (lf 12148056197)) (node (lf 4228243487) (lf 140747891458070) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 8781587005880947834894) (lf 1925283) (lf 1925283))) (node (node (lf 11611119757) (lf 864774695835664408) (lf 11611119757) (lf 11611119757)) (node (lf 90673421238059478307651620) (lf 7084369473998944649260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453641) (lf 140749300785200) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726061) (lf 8781442902787499622436) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525670533) (lf 1008900885470511148) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 9371954912317672259668) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 1130537662861443182) (lf 15101206729) (lf 15101206729)) (node (lf 16577650871) (lf 8781478938181588418608) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094446217) (lf 7084252369413516525592) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 140747891376140) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 9002686724887965515788) (lf 1810643) (lf 1810643)) (node (lf 3375389) (lf 9002947965552190685254) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 8265096193911231774748) (lf 15503646887) (lf 15503646887)) (node (lf 141300197744817) (lf 1130533259848810532) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443580645) (lf 7305793440084505690132) (lf 16443580645) (lf 16443580645))) (node (node (lf 122893) (lf 774708756574732316) (lf 122893) (lf 122893)) (node (lf 8707709974640019669132) (lf 7822239238048180518958) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 1130512371275055172) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718383) (lf 9002893903664964468772) (lf 17114718383) (lf 17114718383))) (node (node (lf 84022336846697872777953286) (lf 954870335466537012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702322573477) (lf 1130494775062216712) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319253) (lf 7305586267904576503816) (lf 134704470319253) (lf 134704470319253)) (node (lf 140753999036600) (lf 1153030368069730352) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 121506572181645) (lf 7895981166252251250712) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515673) (lf 1130531059349127182) (lf 1515673) (lf 1515673)) (node (lf 15101304989) (lf 9002803818478277361676) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 1153055658985029712) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134610055) (lf 3309943) (lf 10134610055) (lf 10134610055)) (node (lf 12416491657) (lf 7379481342685233922078) (lf 12416491657) (lf 12416491657)) (node (lf 1728707) (lf 1130531060959739942) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 6789194535126662774806) (lf 7449927751) (lf 7449927751))) (node (node (lf 663561) (lf 1008913529384468508) (lf 663561) (lf 663561)) (node (lf 131403519221927) (lf 8264961099116549947444) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906611409) (lf 1062958374113345606) (lf 15906611409) (lf 15906611409)) (node (lf 1990771) (lf 9003056033251550101540) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488007) (lf 954868679756505152) (lf 100615985488007) (lf 100615985488007)) (node (lf 30239992635415) (lf 1130534357481406472) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 7231952413996934955016) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310388927) (lf 7674728341350577111096) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140077751713934) (lf 7822284261949826400280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466539) (lf 1130504671472320532) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 1153055654421626892) (lf 17114587351) (lf 17114587351)) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 9371657643955939688476) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 882790749182656534) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 8560081961807954444302) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 734172511369134104) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 9371900839435329765406) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 1130531061630828592) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908965) (lf 8560036937906308562980) (lf 1908965) (lf 1908965))) (node (node (lf 86321931657363) (lf 1144001175226966046) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362477613) (lf 9371954895824997842998) (lf 4362477613) (lf 4362477613)) (node (lf 130856783577286) (lf 1130533264412213352) (lf 130856783577286) (lf 130856783577286)) (node (lf 2023543) (lf 8560181054193896308774) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 1008922877850550356) (lf 3825410069) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 1130512367516958732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5704851481) (lf 1153051256106614792) (lf 5704851481) (lf 5704851481)) (node (lf 3260681) (lf 8560226106682844512324) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3342681) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 8264952078723155656732) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 792723704772952100) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 1153055654555844622) (lf 1876069) (lf 1876069))) (node (node (lf 3154239495) (lf 954852741401444376) (lf 3154239495) (lf 3154239495)) (node (lf 97318390292645) (lf 7896071249239915102252) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416069) (lf 936849887965347896) (lf 5436416069) (lf 5436416069)) (node (lf 7449960495) (lf 7231952429390097743908) (lf 7449960495) (lf 7449960495))) (node (node (lf 7822230220957885309074) (lf 819750794189783086) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8929043885775664726162) (lf 138005084799003) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 140753864188020) (lf 16309215443) (lf 16309215443)) (node (lf 16577896633) (lf 7305793455477668479024) (lf 16577896633) (lf 16577896633))) (node (node (lf 101165338640520) (lf 8264843990133075312664) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416639129) (lf 738675560569667598) (lf 12416639129) (lf 12416639129)) (node (lf 2056415) (lf 6789140486433576091660) (lf 2056415) (lf 2056415)) (node (lf 3359007) (lf 9003056051943247773766) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3457387) (lf 2617319431) (lf 2617319431)) (node (lf 12416508069) (lf 9371954881531346681884) (lf 12416508069) (lf 12416508069)) (node (lf 869299194305118384) (lf 140748495478820) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 1153030366190682132) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288457225) (lf 864780749122306076) (lf 3288457225) (lf 3288457225)) (node (lf 61026184060967) (lf 7822284274044454305838) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035269) (lf 1130531062973005892) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976881) (lf 8560181053094384680996) (lf 7449976881) (lf 7449976881))) (node (node (lf 84023517546408279848181766) (lf 1008913530995081268) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702322458773) (lf 1130504670667014152) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 7305649318299359805448) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056427) (lf 9002947953457562779696) (lf 2056427) (lf 2056427))) (node (node (lf 990878240020267148) (lf 7379481339386699038744) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516123) (lf 1130534357884059662) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 8707691942095406694412) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 1153051262549065832) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 15637881009) (lf 6715425577628246376478) (lf 15637881009) (lf 15637881009)) (node (lf 11953940559313576148996) (lf 1130534359494672422) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 1153022669743390742) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 810737553727979550) (lf 1204243) (lf 1204243)) (node (lf 131403384971407) (lf 8265006135112823734324) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832672909) (lf 1130538759688732742) (lf 14832672909) (lf 14832672909)) (node (lf 16443662515) (lf 1153051257985663012) (lf 16443662515) (lf 16443662515))) (node (node (lf 7895918115861830975622) (lf 1008911880586788928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93694038668630720082395158) (lf 1130538755527983112) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068439) (lf 7674728314962298044424) (lf 135804653068439) (lf 135804653068439)) (node (lf 9408965512754617893054) (lf 8560181064089500958776) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 253977) (lf 7896107267041817853976) (lf 253977) (lf 253977)) (node (lf 2056363) (lf 1130531059751780372) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 6125057700878335901710) (lf 17114587295) (lf 17114587295)) (lf 3178809))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 548869) (lf 548869)) (node (lf 6510092319) (lf 8265105198911463276568) (lf 6510092319) (lf 6510092319)) (node (lf 4362575917) (lf 1130537656821645332) (lf 4362575917) (lf 4362575917)) (node (lf 141302345474257) (lf 7674584203072756809742) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10268778631) (lf 3473789) (lf 10268778631) (lf 10268778631)) (node (lf 1044931881714614408) (lf 7822239229252087496734) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13490495621) (lf 140754334040102) (lf 13490495621) (lf 13490495621)) (node (lf 16577847527) (lf 1153030366324899862) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 878307491057238046) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651726) (lf 8265096207105371308084) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 129757137731724) (lf 1062963871671484496) (lf 129757137731724) (lf 129757137731724)) (node (lf 7852679253) (lf 7305703377987562766374) (lf 7852679253) (lf 7852679253))) (node (node (lf 1253401) (lf 954873077803057219) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 1130484879725854732) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108003719927611542) (lf 1153029265873731592) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304291655872) (lf 8781695115361749106744) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 7822194192156302082076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592311) (lf 1130517865746268182) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 7305793436785970806798) (lf 1876131) (lf 1876131))) (node (node (lf 9887652997285959254020) (lf 774708756306296856) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 24741897609229) (lf 7084333445201925619756) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 1130534360165761072) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1153012775078117412) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 819749701120606252) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460911) (lf 8265096213702441074752) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 1071986461069115419) (lf 1712209) (lf 1712209)) (node (lf 16577880279) (lf 1153051258119880742) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825410057) (lf 1144037461594194016) (lf 3825410057) (lf 3825410057)) (node (lf 11511056563710617616408) (lf 1062934733606715404) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1549291054011318296) (lf 7674485122781442850828) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3457297) (lf 9076843027138708570180) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 9371765730346996776988) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114325175) (lf 891802896575283236) (lf 17114325175) (lf 17114325175)) (node (lf 7852630117) (lf 7674584206371291693076) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745222795) (lf 1008895936929988632) (lf 11745222795) (lf 11745222795)) (node (lf 103915728511117) (lf 8265105209906579554348) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 1130534360702631992) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538450182190) (lf 9002839860469435924516) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 17044108140563) (lf 1008913530592428078) (lf 17044108140563) (lf 17044108140563)) (node (lf 64324987412517) (lf 698139315229851656) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433477) (lf 7674476113383164837896) (lf 7852433477) (lf 7852433477)) (node (lf 17248985273) (lf 9002893910262034235440) (lf 17248985273) (lf 17248985273))) (node (node (lf 1302683) (lf 7084261376612771282968) (lf 1302683) (lf 1302683)) (node (lf 12953526453) (lf 1130500273023090702) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 9002758782482003574796) (lf 6510321749) (lf 6510321749)) (node (lf 3195173) (lf 1153055658313941062) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 2617434119) (lf 2617434119)) (node (lf 15637815463) (lf 7822194193255813709854) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620096901296) (lf 1130504672680280102) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9003074085041038983332) (lf 6493992586751244533782) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 106505) (lf 900827138327379996) (lf 106505) (lf 106505)) (node (lf 91276186993368266130636814) (lf 9371846805035894243374) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 936859236700815496) (lf 1130537660042870852) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315726385) (lf 8707800041680603316260) (lf 7315726385) (lf 7315726385))) (node (node (lf 100615985504407) (lf 954870335600754742) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 936833943771676680) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 1153012773199069192) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089087) (lf 9003074054247129382960) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572064459407374) (lf 7379508360984463310872) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548459) (lf 1130485979774369812) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1153030365653811212) (lf 6376054815) (lf 6376054815)) (lf 3408175)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 6510092317) (lf 6420178592157042720796) (lf 6510092317) (lf 6510092317)) (node (lf 499765) (lf 1130493676490096662) (lf 499765) (lf 499765)) (node (lf 140752589668560) (lf 9076536752677232869390) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110511187370117) (lf 3383707) (lf 110511187370117) (lf 110511187370117)) (node (lf 1400875) (lf 7896071241543333707806) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 882802294390292528) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1153052356557783062) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465171) (lf 954870333990141982) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622125) (lf 7379562420672666271798) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027382927) (lf 1098992668690514000) (lf 14027382927) (lf 14027382927)) (node (lf 13724904574675183108148) (lf 9076590809066900946982) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1677910025) (lf 1008916280780783688) (lf 1677910025) (lf 1677910025)) (node (lf 135801968418967) (lf 1130494775330652172) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839167561) (lf 9002902895471056437256) (lf 5839167561) (lf 5839167561)) (node (lf 3326211) (lf 1153055657374416952) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 6715398554930970476572) (lf 12148121765) (lf 12148121765)) (node (lf 4228309039) (lf 1130537656955863062) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 1153030365788028942) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049477) (lf 810731500307120152) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926672416781) (lf 7379508371979579588652) (lf 59926672416781) (lf 59926672416781)) (node (lf 40136939708425) (lf 1107982275759226928) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 7674638258362913259556) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108257235077) (lf 900814494413422636) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691421747) (lf 8265096218100487585864) (lf 3691421747) (lf 3691421747)) (node (lf 1712329) (lf 1108015261108060268) (lf 1712329) (lf 1712329)) (node (lf 17114783927) (lf 7674674293757002055728) (lf 17114783927) (lf 17114783927))) (node (node (lf 84122774184073) (lf 6346382606463792283672) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405158271937314840) (lf 1098963530625744908) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 778267) (lf 7674512144379207122956) (lf 778267) (lf 778267)) (node (lf 3277079) (lf 1153052359644790852) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (node (lf 12282355879) (lf 8265006121918684200988) (lf 12282355879) (lf 12282355879)) (node (lf 1581121) (lf 1044925283906158628) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1153018271562596372) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745353871) (lf 734173611149213724) (lf 11745353871) (lf 11745353871)) (node (lf 8707709976289488486564) (lf 8264952088618760306734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028745) (lf 140749837656120) (lf 7047028745) (lf 7047028745)) (node (lf 17114718439) (lf 7674728330355460833316) (lf 17114718439) (lf 17114718439))) (node (node (lf 47830836371475) (lf 900818892459933748) (lf 47830836371475) (lf 47830836371475)) (node (lf 64324987297813) (lf 738675560167014408) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 1152999579059339272) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153056760913526968) (lf 8560181059691454447664) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1946329101) (lf 9371657641756916432920) (lf 1946329101) (lf 1946329101)) (node (lf 12953526425) (lf 1130512367651176462) (lf 12953526425) (lf 12953526425)) (node (lf 761885) (lf 7674638245168773726220) (lf 761885) (lf 761885)) (node (lf 3326245) (lf 9076861048134287851600) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3162487) (lf 10134560903) (lf 10134560903)) (node (lf 12416589989) (lf 6641611579735509680158) (lf 12416589989) (lf 12416589989)) (node (lf 680003) (lf 1130512369261789222) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 6494001593950499291158) (lf 7047274567) (lf 7047274567))) (node (node (lf 663565) (lf 1008892084880695324) (lf 663565) (lf 663565)) (node (lf 91277957943850287122137102) (lf 7379517383576880857140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832771269) (lf 1130517868967493702) (lf 14832771269) (lf 14832771269)) (node (lf 1657385143260282928) (lf 1153035864822644772) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 118209782161559) (lf 900825489529700416) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 1062934733338279944) (lf 31339772698647) (lf 31339772698647)) (node (lf 7986667543) (lf 8781442887394336833544) (lf 7986667543) (lf 7986667543)) (node (lf 14093884494345342271550) (lf 1153055656837546032) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 999886538786652302) (lf 7896026202248525037592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564843) (lf 792714901499109396) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 8781713105571002810380) (lf 17114603743) (lf 17114603743)) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 794689) (lf 7822131141761518780444) (lf 794689) (lf 794689)) (node (lf 12953559221) (lf 1130500273559961622) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 7231916388498450808846) (lf 827459) (lf 827459))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 7181033515) (lf 8265042151815214858270) (lf 7181033515) (lf 7181033515)) (node (lf 12027736550504384708614) (lf 936845489918836784) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621353597059760200) (lf 7231871364596804927524) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83418980840616371656237074) (lf 1008893184392585246) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362477615) (lf 9371846809433940754486) (lf 4362477615) (lf 4362477615)) (node (lf 14966907023) (lf 140751448268880) (lf 14966907023) (lf 14966907023)) (node (lf 16443547829) (lf 7674728331454972461094) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677910025) (lf 963886881576763476) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651925142) (lf 882790748511567884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839069209) (lf 1153035862943596552) (lf 5839069209) (lf 5839069209)) (node (lf 3547567) (lf 8781541999571487998020) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 8264925057125391384604) (lf 15369412773) (lf 15369412773)) (node (lf 8523341871) (lf 140754333909014) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 1153035863346249742) (lf 1990851) (lf 1990851))) (node (node (lf 774704907278172292) (lf 878307490654584856) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90673421184014633310388236) (lf 7379517379178834346028) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047028807) (lf 140754334122032) (lf 7047028807) (lf 7047028807)) (node (lf 15906676909) (lf 9002803831672416895012) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136348821) (lf 1008900880973979692) (lf 117110136348821) (lf 117110136348821)) (node (lf 16308936883) (lf 9371954913417183887446) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 1130538762373087342) (lf 14430150867) (lf 14430150867)) (node (lf 9372058511608756486326) (lf 9002839867066505691184) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84122707067016) (lf 7379400274593406222360) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526455) (lf 140754333827084) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 1153003977374351372) (lf 2056413) (lf 2056413)) (node (lf 3391773) (lf 9076734941847163109446) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3260777) (lf 1105927) (lf 1105927)) (node (lf 15503515783) (lf 9371900838335818137628) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728441) (lf 1130534359360454692) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 8560172037099036901396) (lf 15638241477) (lf 15638241477))) (node (node (lf 3288457229) (lf 783715955829489692) (lf 3288457229) (lf 3288457229)) (node (lf 8707709976289488437388) (lf 7896026214343152943150) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 936856485035114564) (lf 128107132035271) (lf 128107132035271)) (node (lf 1144045712696983726) (lf 9076680879959936892964) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517438318590189256710) (lf 963869282075697204) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 792718755695558664) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 1153003977105915912) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753864818872) (lf 8560226095687728234544) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 121508719730837) (lf 8264916047727113371672) (lf 121508719730837) (lf 121508719730837)) (node (lf 499755) (lf 1062934733740933134) (lf 499755) (lf 499755)) (node (lf 1810645) (lf 1153018271025725452) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 1153056758496673872) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3342711) (lf 11208351879) (lf 11208351879)) (node (lf 15637880997) (lf 7822203200455068467230) (lf 15637880997) (lf 15637880997)) (node (lf 1613893) (lf 1062940781927301158) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 7674638250666331865110) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436219401) (lf 1144003926019784732) (lf 5436219401) (lf 5436219401)) (node (lf 105015240155279) (lf 7379562419573154644020) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832771213) (lf 1130533262130511942) (lf 14832771213) (lf 14832771213)) (node (lf 7986913395) (lf 9076843009546522525732) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 954870336271843392) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424633258023) (lf 1098963530357309448) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 7305739390291907379208) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106334) (lf 8560172056890246201400) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 253981) (lf 7896071238244798824472) (lf 253981) (lf 253981)) (node (lf 1466523) (lf 1130511268542185492) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 6051198666989325418510) (lf 14967038111) (lf 14967038111)) (lf 3408183)))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 6420241642551826022428) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 1130511268676403222) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 8707655914397899292686) (lf 1892581) (lf 1892581))) (node (node (lf 765696608578928779) (lf 702645109250031640) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 15772016811) (lf 8265105202209998159902) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 1062946276330831899) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908937) (lf 8707610890496253411364) (lf 1908937) (lf 1908937))) (node (node (lf 99516071190675) (lf 1144021518340046878) (lf 99516071190675) (lf 99516071190675)) (node (lf 401453) (lf 7896107289032050409536) (lf 401453) (lf 401453)) (node (lf 122059750949006) (lf 1130534363923857512) (lf 122059750949006) (lf 122059750949006)) (node (lf 69826975260727) (lf 1153030367398641702) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 204821) (lf 1144030862041055299) (lf 204821) (lf 204821)) (node (lf 1515577) (lf 936833944040112140) (lf 1515577) (lf 1515577)) (node (lf 6510157849) (lf 1153052355618258952) (lf 6510157849) (lf 6510157849)) (node (lf 3293449) (lf 9002947964452679057476) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 9371756723147742019612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 1130500274499485732) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 6125057704176870785044) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154370575) (lf 954846689523949592) (lf 3154370575) (lf 3154370575)) (node (lf 97318390292621) (lf 8265006130714777223212) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 1130517868027969592) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735143) (lf 7305739405685070168100) (lf 8523735143) (lf 8523735143))) (node (node (lf 7822230218758660702340) (lf 864786796906020910) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 138005219033115) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 140754334679156) (lf 14430134419) (lf 14430134419)) (node (lf 17249001705) (lf 7674728336952530599984) (lf 17249001705) (lf 17249001705))) (node (node (lf 101165338624136) (lf 9371648634557661675544) (lf 101165338624136) (lf 101165338624136)) (node (lf 1515703) (lf 1130493675953225742) (lf 1515703) (lf 1515703)) (node (lf 1826971) (lf 7305649320498383061004) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 1153049061244076102) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3211631) (lf 4764803079) (lf 4764803079)) (node (lf 11208532105) (lf 6420241643651337650206) (lf 11208532105) (lf 11208532105)) (node (lf 9445602264933595545776) (lf 140754334023716) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676901) (lf 1153035863748902932) (lf 15906676901) (lf 15906676901))) (node (node (lf 5435940873) (lf 864776894858919964) (lf 5435940873) (lf 5435940873)) (node (lf 61026184060943) (lf 7896071250339426730030) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455598217) (lf 1062957274601717828) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944145) (lf 8707755005684329529380) (lf 7449944145) (lf 7449944145))) (node (node (lf 87421443301523) (lf 864791194952532022) (lf 87421443301523) (lf 87421443301523)) (node (lf 6936804533563976614036) (lf 882790748243132424) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 7674584199774221926408) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 208914994790460) (lf 1153035865627951152) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 990895282651873428) (lf 7895990173451506008088) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 417835) (lf 1130537656418992142) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 8781478918390379118604) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 1153052362060709992) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 15637815433) (lf 7084360459103108497438) (lf 15637815433) (lf 15637815433)) (node (lf 97926681115941660810297348) (lf 1130537658029604902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 7305793441184017317910) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 810734798842003486) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 7822320306140008218676) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906414733) (lf 140750777180230) (lf 15906414733) (lf 15906414733)) (node (lf 16577880275) (lf 1153052357497307172) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900690) (lf 1008911876090257472) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407855654) (lf 140747891343368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 8560172030501967134728) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067233) (lf 1153030368606601272) (lf 17249067233) (lf 17249067233))) (node (node (lf 4362330137) (lf 8265042148516679974936) (lf 4362330137) (lf 4362330137)) (node (lf 2056347) (lf 1062934734143586324) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 6493992582353198022670) (lf 1843297) (lf 1843297)) (lf 3211577))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 155655) (lf 155655)) (node (lf 237593) (lf 9371909843336049639448) (lf 237593) (lf 237593)) (node (lf 532541) (lf 1130538756333289492) (lf 532541) (lf 532541)) (node (lf 1153045214564942032) (lf 8560027918612425900046) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187370119) (lf 3506557) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044936279761125512) (lf 8264961087021922041886) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15369674949) (lf 828759092217905179) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 1153035863883120662) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 900809546275553310) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715618958) (lf 9371900851529957670964) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 129757137633420) (lf 1130533262801600592) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852679221) (lf 7674638259462424887334) (lf 7852679221) (lf 7852679221))) (node (node (lf 13745439023113) (lf 954873085252239432) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 738675560435449868) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 7674737322161552801800) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3187075) (lf 9076861034940148318264) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 10773348927599370608674) (lf 7895981168451274506268) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592303) (lf 1130531059885998102) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 8560172033800502018062) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 774702703288090648) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403964965) (lf 7895990184446622285868) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 1098975073886666779) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 6789194542823244169252) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339658901) (lf 864785697394393132) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460909) (lf 8265105220901695832128) (lf 12953460909) (lf 12953460909)) (node (lf 6510223433) (lf 1071986464089030764) (lf 6510223433) (lf 6510223433)) (node (lf 16577880247) (lf 1153052357631524902) (lf 16577880247) (lf 16577880247))) (node (node (lf 204809) (lf 1144037459110920259) (lf 204809) (lf 204809)) (node (lf 1405158271937331252) (lf 1130533258238197772) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778333) (lf 8707502790911056789516) (lf 778333) (lf 778333)) (node (lf 3195157) (lf 1153049061109858372) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109418018) (lf 7379562406379015110684) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819226783) (lf 1130512369127571492) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 1153011674492731412) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 1008889885857701912) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304007577741) (lf 9371954890327439704108) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094345) (lf 1130537659237564472) (lf 7047094345) (lf 7047094345)) (node (lf 17114718443) (lf 9076626836764408348708) (lf 17114718443) (lf 17114718443))) (node (node (lf 30238650343447) (lf 819754099167117364) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638464533) (lf 1130484879457419272) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704818709) (lf 8707493781512778776584) (lf 5704818709) (lf 5704818709)) (node (lf 16443580601) (lf 9076680886557006659632) (lf 16443580601) (lf 16443580601))) (node (node (lf 1269907) (lf 7822131139562495524888) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 1130504671069667342) (lf 12416622745) (lf 12416622745)) (node (lf 794717) (lf 1153012773467504652) (lf 794717) (lf 794717)) (node (lf 3227941) (lf 8707908152260916215888) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (node (lf 12416508041) (lf 7895981169550786134046) (lf 12416508041) (lf 12416508041)) (node (lf 565315) (lf 882796796832153638) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 7305649325995941199894) (lf 1892455) (lf 1892455))) (node (node (lf 3288440841) (lf 954848888547205148) (lf 3288440841) (lf 3288440841)) (node (lf 91277957943850287122169894) (lf 8265096203806836424750) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044945627757707400) (lf 1130538759554515012) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315529777) (lf 8781587017975575740452) (lf 7315529777) (lf 7315529777))) (node (node (lf 118208171548823) (lf 1008906383028650038) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 1130517864806744072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 7231916385199915925512) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640382) (lf 9076861030542101807152) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 105014031999119) (lf 7822230218754297856024) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548443) (lf 1130493676355878932) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 8560226075896518934540) (lf 8523603999) (lf 8523603999)) (lf 3440943)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 532505) (lf 6641539521041959993372) (lf 532505) (lf 532505)) (node (lf 4094009373) (lf 747682760361295894) (lf 4094009373) (lf 4094009373)) (node (lf 140752589652176) (lf 1153011674090078222) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13490004101) (lf 3408255) (lf 13490004101) (lf 13490004101)) (node (lf 3154485291) (lf 8265006123018195828766) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504451858498) (lf 1130511270421233712) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 1153055655092715542) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801155093) (lf 963857187447791646) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719405) (lf 8265006136212335362102) (lf 3288719405) (lf 3288719405)) (node (lf 14966988943) (lf 1130537660848177232) (lf 14966988943) (lf 14966988943)) (node (lf 16443662549) (lf 1153018272770555942) (lf 16443662549) (lf 16443662549))) (node (node (lf 3825410071) (lf 1144024264971190339) (lf 3825410071) (lf 3825410071)) (node (lf 135801968320663) (lf 792718755963994124) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167513) (lf 9076689871766028861448) (lf 5839167513) (lf 5839167513)) (node (lf 3350935) (lf 7674737355146901635140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 7084333436405832597532) (lf 11611185285) (lf 11611185285)) (node (lf 4228309023) (lf 1107970730551590934) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 8560226076996030562318) (lf 1990891) (lf 1990891))) (node (node (lf 10537246853) (lf 819738699561877528) (lf 10537246853) (lf 10537246853)) (node (lf 59926403915789) (lf 7822230229749414133804) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416071) (lf 1130538758212337712) (lf 5436416071) (lf 5436416071)) (node (lf 893029) (lf 8560081973902582349860) (lf 893029) (lf 893029))) (node (node (lf 117110136316053) (lf 900827139401121836) (lf 117110136316053) (lf 117110136316053)) (node (lf 7717969971) (lf 8265105225299742343240) (lf 7717969971) (lf 7717969971)) (node (lf 1843409) (lf 1130538762238869612) (lf 1843409) (lf 1843409)) (node (lf 16577781975) (lf 8560118009296671146032) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462613) (lf 6420169582758764707864) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 1130537656284774412) (lf 106115288719541) (lf 106115288719541)) (node (lf 12765570287955020955674) (lf 9076464693983683182604) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3293463) (lf 1153055658179723332) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (node (lf 11745419399) (lf 9371810766343270563868) (lf 11745419399) (lf 11745419399)) (node (lf 4362543153) (lf 1130531060825522212) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 7674674278363839266836) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 711654507528044572) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707655931444491223180) (lf 7084369475098456277038) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 140754334187576) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773452463) (lf 8560172045895129923620) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 900818886352986164) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 1130493675550572552) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 1153002877594271752) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753999134904) (lf 8707755012281399296048) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 85837127663780156267462668) (lf 7084324427007554584600) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581241) (lf 936833944174329870) (lf 1581241) (lf 1581241)) (node (lf 15101305045) (lf 8707655913298387664908) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 1153051260938453072) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 11879620745) (lf 6715398556030482104350) (lf 11879620745) (lf 11879620745)) (node (lf 1614019) (lf 936839992360697894) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 7305658333195195957270) (lf 7047274535) (lf 7047274535))) (node (node (lf 5436219405) (lf 1008895937198424092) (lf 5436219405) (lf 5436219405)) (node (lf 97318524510351) (lf 7822239241346715402292) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906513093) (lf 1044943975603830854) (lf 15906513093) (lf 15906513093)) (node (lf 1657385142991847472) (lf 8707908128071660404772) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 100615985488019) (lf 900825483422752832) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508519) (lf 1130533257969762312) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 9002803816279254106120) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358953199) (lf 1153056756349190192) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 999903581552459926) (lf 8264961083723387158552) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564827) (lf 792718756500865044) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 9076861010750892507148) (lf 15101321375) (lf 15101321375)) (lf 3424565)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 7895918118056491204636) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 828747553654112278) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 7305703364793423233038) (lf 827427) (lf 827427))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 9371846796239801221150) (lf 11745468587) (lf 11745468587)) (node (lf 14430052551) (lf 1130517867491098672) (lf 14430052551) (lf 14430052551)) (node (lf 1908967) (lf 7305658340891777351716) (lf 1908967) (lf 1908967))) (node (node (lf 83418980840614172431630340) (lf 1008913529518686238) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 401455) (lf 8265096208204882935862) (lf 401455) (lf 401455)) (node (lf 16040648847) (lf 140754334384208) (lf 16040648847) (lf 16040648847)) (node (lf 16443416757) (lf 1153029267886997542) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825410071) (lf 1008922875703066708) (lf 3825410071) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 1130511268005314572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510256201) (lf 1153049057083326472) (lf 6510256201) (lf 6510256201)) (node (lf 3178761) (lf 9002902928456405270596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 7084360458003596869660) (lf 15369281669) (lf 15369281669)) (node (lf 8523341855) (lf 747687708499165220) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 9076861011850404134926) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 900809545872900120) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 8264961094718503436332) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528713) (lf 1130511270958104632) (lf 4899528713) (lf 4899528713)) (node (lf 130307833233580) (lf 9076590807967389319204) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6641530511650192507012) (lf 1008913530458210348) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 138000520839195) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 140754334629998) (lf 16309199059) (lf 16309199059)) (node (lf 17249001717) (lf 9076626843361478115376) (lf 17249001717) (lf 17249001717))) (node (node (lf 101165338640532) (lf 7822122132363240767512) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288719513) (lf 1130484879860072462) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 6125057699778824273932) (lf 1810587) (lf 1810587)) (node (lf 3473693) (lf 1153035867104346182) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 8265105201110486532124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197728433) (lf 1130537657895387172) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638241445) (lf 1153029266679037972) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435940877) (lf 810737553593761820) (lf 5435940877) (lf 5435940877)) (node (lf 1433647) (lf 8264961095818015064110) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 1130517868833275972) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976937) (lf 1153029267752779812) (lf 7449976937) (lf 7449976937))) (node (node (lf 84023517546408279848181778) (lf 1008905283517022260) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 134702591025317) (lf 1130500272620437512) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 6493992579054663139336) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089211) (lf 8707800048277673082928) (lf 2089211) (lf 2089211))) (node (node (lf 121508719730829) (lf 6715398552731947221016) (lf 121508719730829) (lf 121508719730829)) (node (lf 516147) (lf 1130533258372415502) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 7674674273965792755724) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 8781713156148537688168) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 15637717129) (lf 7895990176750040891422) (lf 15637717129) (lf 15637717129)) (node (lf 11953940565910847266882) (lf 1130533259983028262) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7986798663) (lf 9076590800270807924758) (lf 7986798663) (lf 7986798663))) (node (node (lf 663601) (lf 774708756708950046) (lf 663601) (lf 663601)) (node (lf 131404458762415) (lf 7822284277342989189172) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906513037) (lf 1130534361642156102) (lf 15906513037) (lf 15906513037)) (node (lf 16577896691) (lf 1153049058962374692) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 963875879145463872) (lf 118209782210711) (lf 118209782210711)) (node (lf 65425170161703) (lf 1130537656016338952) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068487) (lf 1153022668803866632) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099733975230) (lf 1153029269094957112) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4362330141) (lf 8265006119719660945432) (lf 4362330141) (lf 4362330141)) (node (lf 2056371) (lf 1130512368053829652) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 6051207674188580175886) (lf 2089183) (lf 2089183)) (lf 3424567)))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 6641602571436743295004) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 891797948437413910) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 8781442890692871716878) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 878287699444989976) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 9371909846634584522782) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503909063) (lf 1062946279485440048) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 8781397866791225835556) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235091) (lf 783720904101576748) (lf 117108257235091) (lf 117108257235091)) (node (lf 532529) (lf 8265042170506912530496) (lf 532529) (lf 532529)) (node (lf 130855843971214) (lf 1130537662458789992) (lf 130855843971214) (lf 130855843971214)) (node (lf 69826975031351) (lf 8781587019075087368230) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759285257) (lf 1008923970718318659) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 1130517865075179532) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054145634328) (lf 1153055654153191432) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3326217) (lf 9076734940747651481668) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 7084369465202851627036) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 828752501791981604) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 6493992585651732906004) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961448981879698046982) (lf 954870333587488792) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103915728511141) (lf 8265042159511796252716) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120437257) (lf 1130531062167699512) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927727) (lf 7674674287159932289060) (lf 7449927727) (lf 7449927727))) (node (node (lf 7822230220957683957892) (lf 900815593925050414) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638579237) (lf 698134917183275016) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929188018558074372242) (lf 140754334695542) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001657) (lf 8560172052492199690288) (lf 17249001657) (lf 17249001657))) (node (node (lf 237595) (lf 6346391613663047041048) (lf 237595) (lf 237595)) (node (lf 12416639129) (lf 747682759824424974) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 7674584201973245181964) (lf 2056403) (lf 2056403)) (node (lf 3473695) (lf 9076861042636729712710) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 15637733541) (lf 6641602572536254922782) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620231151800) (lf 792724804284579878) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 9076861015148939018260) (lf 16443547845) (lf 16443547845))) (node (node (lf 401423) (lf 878307490923020316) (lf 401423) (lf 401423)) (node (lf 25841409253391) (lf 8265006131814288850990) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 1130533261996294212) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944113) (lf 9076689887159191650340) (lf 7449944113) (lf 7449944113))) (node (node (lf 100615582834835) (lf 878307492667850806) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 1130511267736879112) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 1153011673687425032) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 208914994659388) (lf 8707908134668730171440) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 990895282651873420) (lf 8264925054926368129048) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11584834534455200006170) (lf 1130538755930636302) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8523620447) (lf 1153022669072302092) (lf 8523620447) (lf 8523620447)) (node (lf 3457325) (lf 9076870070726705397868) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 15637880969) (lf 7822230222052832739358) (lf 15637880969) (lf 15637880969)) (node (lf 11953940565910645915652) (lf 1107976778201088038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 8560172038198548529174) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 819744752982736926) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 7896107282434980642868) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906611341) (lf 140754334302278) (lf 15906611341) (lf 15906611341)) (node (lf 16577880243) (lf 1153055656032239652) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 1008913531800387648) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 140754333794312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 8707745983091911983112) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249067201) (lf 8560226100085774745656) (lf 17249067201) (lf 17249067201))) (node (node (lf 6509813785) (lf 9371846792941266337816) (lf 6509813785) (lf 6509813785)) (node (lf 9224227824150015983770) (lf 1130533258775068692) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794719) (lf 6789140487533087719438) (lf 794719) (lf 794719)) (lf 3277113))))))
set_option maxRecDepth 524288 in
private def p34349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44d40a04e75838a077e2ec81de9c6303fc09e4da5938a413c88b4da39b4643fc6d280eb1c3138be26984df09ba022404780912266450c1e78439087610f488b914109fa13ec7f390650a3a17c471780e101ee386c3718e1c9c5f38bc06f8f2d1e9639d40d481e30ad62722717ce191c621b94717514389f605047f380a9138a447c1f883ef08de00a408185f90b85450604c80cea27f17c42e151338112023c04891070282447c4e284fb08de44ec89e8099226600a289ec1c503d640b42378fe701fe02a4014513b838616d42dd8fe703de07c407f9139813200a284fc0b5222e007c0e4909ea26f40b41ff86ff067544be4ea81fb14d13d5e7ab8f590dae3d52885d10b064e105c8979135887a441a899c5f9204d43561ef90d510f944c6440888ea04f071481385c2a25f0244891912d9fd2445a895c21d22531a3412b512389ba448a893c5b10a3544962f5851aa247174485c5121879e118a88fd11f042a0844458511f92f6083c462511d8bf207ba88dcfe90281445e23291168c1f0c9c230460d8c1e16c430648978ba642e240ac89710130f7c40a8808a2330dfc43bc8910fef21dc3fb5117a22a26ec0fa89caa22b07ec1038a18a2171374048910b1fd24412889c62d05ee1b543ab902c938b444c88a82150406271288ad113139608044fb511383f608441078a8ea21702448855111888e4152887c54913cd43ae8758850a21b15a4234866b0d2a214443c88210929442e7f485d1028144260e181dea20f0f3c22d5105935644040a0c14122070854108820b136544062f78608935744041078201041226aa880d101136607d44e2510183f6081c50850ff81be034c6e6486990f621a26d1c0e101da03dc6d14299843e0a6401450fd86de092a87dc43b08b543e63cb87878f0e43de4108490a1eb006c31c47718cf61246234849085ef0bdc3b886d4a1e711a40348492a1e31f24435c85f10d543be10e86890c7143b68048796a1d71e1c41084908f8b1f14874c87b0f31439e8048850a1cb208443c8796852f0a5c17f50e3998e0d1c60250e180d6147286fc883105721dc41550dd808e122a86dc6390eb21bf42e150d980a2122a86bc3df101a43564468802a1a7109c22850d1880e1d72867c46708f54336234848ea19721e441050c9841608444d750c7842e08a2862c06d0125430e07280f301e23732860c06b00e2147285fc40d0eb91be63ac86f8a17b119c32084bd08f542ee0ce8547140142e62f586088df31be42e150b7868e190c01d822aa16b19042608694a1670864032836d049242c61d490af8f9e21e43fd50ad81fe04e2855c5fb08961de2807c443201d42a62ea84810a05429e21f87570e461dfc3bb50a5838a07ba851c43f0ef11196108820b040626aa0a0c141137608244fb4141840e083c526413b827600440a0446388ca0f8423150a18a7a14342c05035864640d284fc17f013207aa84ec4490ef5426e3218228a1330efc3a950978a9e15542e147898ff61ffc3c3878910da2154838c7210c261a52004c009000241c284ac7170ea1424e23884d50d02128a848c3310725423e028813ca11b01442ac813ca11741d43fe508990f22142843c789106e168208bc0070002045c1d4508585420ca2841c0ff02fd1dee3ab877aa103217c3ff507f88de086c0298028a0fb14d42e147a78c561874296848a822f045c3d387fca0f717542e15077a0ee1a523d3c87b0f4d41e65ed8bd90b8541de83a8852903b210c40e507590f61f12839c5670b411f3607f804f06b604f23c7c78f0f9902760e4809ca0e3190434a904108f941be42f8836a0db08bc014506b8a1a142c18250698eae095c344868d0ef5419e10e8256a0cb03fc0bc50638a6618223dcc5d30f71418620f81dca0bf04cc0918028a0bb047c0968028a0b732542868c9083bb175c0ee50598baa157282bc3cd082e0c9c22d50558bf2071406681f0a09f070c82750538eae17dc3698778a09b087434782568f4321bc3d047f1838641323d4c85f0f511e563ca87f0a0a321ec40c483191021f723fcc831108a1fe2827c5d9209b10640ef504b903a210c3e550498d3a13aa823c81910f620d27f4c5d91fd141161e7869d0ea5410e00480010c8211ec34a9041903221ec4295001851e1ac4800503f8d4a1ada81ec325206540ee43286ec8fdf1fbc43b8882a0730a5c180488b8dde2196445888d10c11e463c88864a043103c81050379fe221f281ac41708b540ce1e6845aa0630f0c7f5502f815e077a816c21f04420ffa809c42520251ed644087b4a05740742285029845a106c1655027820e07ba3f6c8810fd9409623985c29fef3fdc37850238d620ada810c5cd203f1ac43b0501d9fea203a80dc41d024e3f9a80cc41b045a0b4a80bc20f041226d280ac1df03b6107409e5013865a0dfa808c5cd0ebd403e0e2816503dd403632f848aa0171f0c804c8790f9d204e44b84510f2a204a423c787108e186a803d0030ed5401604281690375400e44987e990ce1fa2800c6ed05d621843f1c88d0fc53ffe07f80289ffb07140f84ffb8a6a157a7fcc6ed0ec23fde4318ff5910221fa3ddc88d0f753fce44a87c1908a1f027f8c88d11153fbe22d83e307253fb61e08feb882a116a7f4c1c301661ee620f81de8f271e4c3dc41dd838604a40ee4fe7838607727f2c0910379) (ReplayFast.packedGroup 6 0x16c87ec67921f9468e233803308f9420e0d79082a343113c1d5519f9d7e46763a48eeca33715f473450d98a8a152476690d91c8943a68748818a33300cc8b45197843219ec125519585b209228c9c82722fe09228c8c79f231f202c4148770a31b4624775518b88d219dc2b48492a3131cf47764e2f9c5e46246ae8071096a3b628c4c0d90972381403b8ed89c5f01548c48d5d00e201bc717518980aa0364702807500ee38be7178e751db1461e22585fb21494616858913c857b0b1415e83fea307414441150dda1ba1f628c0c3590279054e10c818f06da054c853824aa2ff210c3eb517d8c5e1b5223dc4fd1d9a00cc23d517b8c7a3b94320917989fa3b328bbc63d0d2945d60368d5d22e701cc8b8c0d91c0945be34a82f5a19621420f3c02f1c8a03fc0198ecd08de454c0158c4b189203c406c8ead1c0a02640148221043e45bc1ff81e705ea45028b7c2c503a244128b6c2db049145ae10c866f0c3545a6233864b22cf151423e51658dbe3ab286ec80b105212422c3c47109a643722c2c5850b72161a8b0c07d0d1e11c42698047094617c48b081ad0366160c29a848b0caa1d428b0c07d0d1e134c23884a31dd239148b081b104d61d428b0c5f10ace011c0c28eeb1cd2099c75f91611dc6195424591638a6a160a8b0c66b0dea0d2c1b8872110da21e43fd83a8a2bf037c702515d8dee197c31c5159830a1a4c2338641098242d4429885710f6210c40c879d22b206b4722803d22b7151c23e51599aba0a2c019808305e2015c702500d88de40328abc05902b2000c041515586f244f28a9c031005a36fa8a8c469092605541b38824a29f06542b589faa29b19dc2b78492a29744cc02e914990ae451e041914590861e721ccc68b00e2128a1cbc39707d60e628a1c05f03c6055285bc217216d44f610c9130a27705fc0088092a26b00440068178a1db086412490ed010544c633780650495442e10c80fd03120db41258159214f1f541b3c85f0f590d8e1b383e306c5427e2f884970afd414e2f48608a003059c2fa85829b6304a42eb855e83031124829417d830200640be4dab81fe04da3efc5cf0c11187e00f80a92029115644281df90ce1f7a0eac089011e024426e84df2216077c22a827904de075430684570c3d075618583e907ce10041f0846f03aa0c9420c8457082a445c89a913b03e236ac3bb8755214e1cac396865f0e3205fc2aa90269b5702dc898909f016a36ac1038a5b145228d447786c1086a00a480080ff01da06746d84dab9b5627a44628dc11bbe0d1c01480ff1b6144c6108820b226144ee2fc9116a26b447488b51338cda1a52891c7371dd9447e14782ea88ab077c88584df09ba02240478091224611540eac9c50bf20752889c6630479075e1c7838b050507560a0911f138a0fa41f383e108de42940f881d52226075c04c90270051444e0a085d903b537661578aae83ab03fc20e83e907ce075409e84838aa2170a22ad1210832445c20a83e708020f8422a877f09061d44381865f1bb2445c05b909f016a415488982070422296c5148a35086a1ac43ae831d10ff0a3c36082eb10fe22043f25113a262082c6d589df1412275446283170d821ac411e8dd11b9e0a0c3448ddb8d4a1b52241d1170e6e120c6d180b7019a444c898820b13be28244ea83170d8217343588ddb1ff144c64d789bb135a26f418b86c10a56171c8645113840e084452d8a29146a10d418e86c11bb6400284fc0c3222d120e88b80b50906008404c823d03d607c414185f5071e427a882c099016943fe0618028912f110c223825683bf13740ef809103de187e44b861ea1931ac47fc5007869242ca6ebc4410721369607f817a8c3f174488242ef8c3a187c36a41ef8f0618320efd10b09a6137c26e8089011e02446d2827904de098c0ef81ef016a050488b81c90132401a0f7c1df08de070c6eb81ef064a111c88f913b2192070c237809905de00a41ff84fb02023f9a0f7c1df08de43fc04c84fb0bf2146c7f381c3065210f422f81ef0eb6444c89d50ff838611bc27d80a91fce0ca421e81eb03e203fc2dd902d005143260f8913b0b6244f2803c43d1bb317e40f84dd78616271419291411bb2114c4e2843909fa13ec7f390651bae084489786b103523e226ebd0071bae3c847438f831c6a0db405e89c29bb3450427d8dd91fcd401e80381fb042229e2803c9df1bcf080c4e04dd9838611bc054851f03de16ec28e41efa05a07bc0144dd781c214ac89789cb13be14742fb851f051e10cc2ed8a090d7236b680382ea83df04041ff86a7053d077e0f791170386077a0f7c30b094a07140ef8141064a10f422f81ef1bb236b46eb81a9033a393a6ebc0d3028236ac10590c9135a1dfc4de86c1086a40026d6cdbf1bce375c6d682170c8638bc83b90b69bb3050421e8481038a42b488e4daf901621626d5c9bb014627520f7c141087a117c076852b1bb2376c0a0843d08be071423781a91376231424085f90a3a28040f780c3215a00a40b7810513de0d744f481130e6e36ac1b78dae9bb7376429580ed02821d443bf871b035226ec4ea89df1412103c14790230d8210d43b387dda2621f726ecc0ed1bb21b8c36e8ddb1bba196c81f4f198cde01a473ac6950f0f1e1c4284e2f8cda19bc78c4229842e00dc15782289b4b02447178da51cea)) (q (ReplayFast.packedGroup 6 0x984756520b8432092a8d6c2190cde46b2904c2d70aca19b42348d5d00ba124c41088790f2e020c001915322a2472e71781e1017a472a903c0e51b7d4816179917aa32708648dd82e32325480e179851ea1f319b487c517b80f208741c791289c5f15948bd8e2ea4031e7c40588290aca47fe3368490a3fb19bc10c824b0fb2202c43ac85910ea41c28fdc79f0f62455a8fac565216a47d476651a18f124682846d0b50d2a3b3431f8ee906b242328cec02f233947e677487451dd947de39f8eec818b031401451f58aca1b7c34a8ee70c7e1b2c8ae8ee8a3e7217c3ff91a0a3e303c46ae51ef8ad6124a8b6c21922d947963379194a37b18fc899519d8332020a6d7cdaf0f3d43a6369909c9dc743a404145659dc646742b251a981fa062c0ac51a78aee46f28cdc7d90c36202c42751898a2a170a338c47100f615f425145658ce23a648c48eeb0cf23afc8d48ee30d0215942528471234e01c4251919b0ace086477687431dd21bd4390887110be1f54125824700c2381428b8ee705b64792885c065221547b62ea855ea3d742bc1d54aef9dd23afc72283630ac20d2c57751a78ce23a6475f91a908e215942528ee31aba016c8d3800d00f639a41b691891dd619e42b684c310da442c7668ee91c8a19548e3c5590915469e6ae86711d323afc77191a90d0211c42b284a51896312425181ab0ace466c2f891a71dd221b4775857d0ae61ccc2618ecd0caa46c4722836303720d2c4f051b180a2122c2ab85c290db016c8d846719dc609ac8d48ee31aba19c413285171d5a036c70246719dc615948d484a50d0211c403e84a30be2148477191a91d7e35748d391890ce20da413286810aca1294238807d094617c410e825709863b346258c49018a471c6ae8ead01ce36fa338ceeb1dce19c48d48ee30d021594252847100fa128c2b38ee90dea1c8443688790ff63b8c0d5826523d3468475651a7a34e3b8a8f3c19f069647228d4ced90aca3b8c8d484b704fe35728d4ced90aca3b8c25b8d5d1d7e09ac74c80690cf64624775856906de43f43ec880b10ea46a28c4d1891dc5479613e8eaca3930dbc85890fca2e3035404980411b7d200e446880307bd15962b291c900e2357403b9170a3c71a6c31c51c99dc615948ce91c8a32b08648ca51e18296124a8e4ced908d2015475f91c900da01bc0358e691d3238141b6867b032e15ac249882510be1eb40f1815aa3933afc76c805523923a6489c91751cd144e62b59138a393357403a9170a27311a433d917f20e70db48cb45659dc641cc6ae856504fe1a0423884d90946159c75f91c90afa3bac89c809304d6011c0218e991d9a39148cd86790c27119c0d18612a2733afc8e4868108e21364251816d02c21a0423884d9094609ac13e808b1d323ab48cd80eb01be258489c51c99d7e1a0423884d90946159c734819704d6478474c80931172466c032804700863b3472291c90c22442a8f0cebf1cd2065c340847109b2128c2b3826b04fa022c74c8ead233639a474c8065043211c407580df1b7e381404c85171dce0b6c33a82490faa217c3d6815902b603ec0f08029228208846eb8960a27336fc89c8e04a31f01a48c79196a3bf010c04951b18cf243f437a872123621f628c6c733072d15968398d5d1dc609fc8c645618ac216cc2b246138a8e00f42d08835107221ec421881910e611f43098720a31b3b641358e99231a3afa8e9c06923a5463e8c787d8a31b463433d80690ad20dbc8c58827108621cc8d4c7210dea46a28eec73d08c5476e3998584a3b3067472251d788de122a8eac043033639128bfd17f092547462eb81daa2cf206443d806922cd472e8a08e04a39300f42a380fd08fa056440b917990f21eaa839cee318963124839863b22f211c434091cb03563afc3a38ee90342192c7228ecd00a2134424584a30aae47228e5d07323961d1c77486450c963b9476684fd1b7e039c13d8eaca3973afc8bc91cb0d0211c483986170c2203c475691d104ca3a64041879d10861f5c87e824b1dd6466c39c84a31dd213443258ecca373185c30891ad86da092a8bcc1a7233a3b648bc8dbf22a646e28bccebf1db2017483991791cd203c40f391aca2f3185477587391dd2191432591791dc946e607391ada3723ab230ac6150c2618442b7914d06e2209c8d68720a373467c8dc51d3a31645fc87e519f80ba46468c88082a0e741cc8cf51d180b646e61328e98a1fb086487e5073a3721a6c34e869704ca3a6410c805b23a23b6423881ab0946466c8e580830f321e7c3ce887b1016210c40c883b0fae092c33c8eeb0e7241cc77451cba396454a8cdc36f06da466c77551d1a372099474c805b23221dc441388430fae465c1b68e690356473e0f38082a39b20642a3887b106a169288ed11d2281472e3408471189631240158033005e3b34722865509a2122c27d84a32393154489f51c788e2195402684d1091613ec01491c58a72170a8e1c62b0c5a00a28e0c46906f245348cb917fa2fe209a8dfc4fb0b8546f62b985c2a37719cc24851b981e23ab28dbc16d037546d63918638a36701748c551b1901621d28d7c87b1092186a8d6c84310e546ae43c886ca2cf208c3b850d980060562839c68120e6134476684670066459a839c4710946436483951a99dd2469e3a18eeca1b3150486c51a58432) (ReplayFast.packedGroup 6 0x10c3368c4900da03fc87b887910a242d48de91771d9a3ba477284fd0ab213e480a90aca1ef086423487cf1042092c24990eb86d243762b3817e8c2b055474c82671db22b8475f90dd1cd215943368469096a15ac24988271086215c899861522e63baa86ec1551db203fc87588271086215c86e8565096a19b485a9133237a45dc36f8ecd0c763ba47728ee708de1564352908f0e2243ba875c15500de159425a866d08d2124c8c585671dd60e3c0bf50dd84c63ab2570ced915c2391486e90e7a3ee3baa86ec565096a15a48c5882110f220cc2d0854923f1423633690dc9c5f099c0aa4dbf889a0eb26d7c66d0f0d2b8676c8565096a3afc5708e9923a63bac6d7887910a246f48914daf8aca19b487b4ae18aca12d4722866d08d2055410e806f15c23bac3468daf1cd215ac249882710422094421887910be215c41987ad0b4246a42a383691d9a44a4237826323ea3ab26d7ce4515c23bac3468155043a159425a866d08d245ec1318ead1aba3b3423790eb23e9357601e90b520821552570c565096a05542b4918b104221e441985a10a8215242a38ee91d9a197c2378047091607540aa4849a1fa1eae87386948f3b19043368e748de719b41b8856f0f120eaa30fc21d112e07aa30bc6df1dcd11ee10e8253049a482212bc0eb1b7d079e2ec861e82ab35742b284cd000b35743798e9900b615943798e990cde11ec0028d5d02aa39a42ba857904ae3b3430b885710861e740d381e684af15940d38ae082ab357412b86f31d321594337819515c23b340aa869522ee18fc7728ee909fa454c424808282ab15946ae80050de63a6433781950432159c428885710f2210c3d587cf0f3a092404182d70006454c8e5815490931e7442187d722aa1cec77546f3a41a095a2aac4670c82456a23dc0050ace35742b286931db213a4234866d00ba124c4138821108621e442b8797237a46747748e45226642d431d8ecd08de01448e34257800a47c47568d5d1d7e11ec2aa805500b6016402b8e991cd2381410e868f05e2095c0bb80e5228236fa2aacebf08f635740d58565000a15542ba857d0af23bac3358ae11d9a185c42b88430f3a079a30bc565189631248bb8ee50aaf13e42e145559d7e11ec2b286930aaa01f41434555800a159475f847b1aba39a48fd8eeb0aaa1a2c8f88ead0aae45cc334866f1dce3a64179873304ad155e23d85651aba39a48fd8eeb0d1606ac428885710f2210c3e7879d235a020c9088e988aab1594349821d050d11ee6ae81ab0aca00142b38ed908d219b402e849315c2209c4108ecd108621e442b879722ee020c77284fd22a500168f88ead1aba15942ab800508f63bac3358555035e03fc30b807b04c2420c74c83690432016c12587d91016216484646178aaa159423d8eeb0cd600142ab8d5d0d263b64274805d231615a4413898910860ef442b9083216a1a548de800d1d9a18ec8e38ee88aab155c8f88ead1aba098474c805b23e23ab42b28d5d1c8a068423d8eeb0cd62b84766919d0f3e202c42c86950c7e3ba430b879d10861f5c2ab80050de63b641308e9904960da403d8471189631241e9817f02fa041c2fc85c30aaa484a379c05d231643948ce447b800a155c1c5847b1c8a45d4841447b8aae47c47568d5d0aca1cec1308ee91d3218fc337805b0d2a36bc8ce40059aba1594734805923de3a640028eeb0ada0de48fe40059cd235740ca855700b247bc74c92050106454c71785651cd2453c2ab91ef1d3219bc6ae8059032a4814041915322e6214443c87cf227a0da439d8ee90c7e086412482d710a621ec40c8849000a1a2c6ae8565189203647028517223a4504773844b08f61cd477286f30d4245aa8a7c5571aba15943498ed909d20f4c8a752058aca19bc3cf879d1016210c42c87d70d2a4554901c63f1dd61cec77451efa41a155a8a4c46923dd155e2b286930aae0a1a570c033229242d22abcae1240601ec2388d5d0aca1a4c10e868f094613ac90280571c0a155c72280ff00a200a404c92068aaf480c570868f00f608748f88ead1aba481402b8e0505e2095c1b484710a2a15942ab8eeb0cd61a4c25184eb1d7e06ac6258c49022e484c42a885f0ffe0ea41a580e51dd236fc27d91cea42715946258c490d2a45dc31f8ee51dd213e48e74117989631242a081170696425c7745205a406357475f81ab03ce15942ab8eeb0cd61a4c570920300f611c434784a309d635743cf880b10b245dc77284fd240d473e37c85c3020e14fa2abc56515c2480c03d8d5d1d7e06ac8f88ead22f648141788ee71c0a19a402b8557239d480e6ae8ebf0aca1a4c73491fb1dd6480c14351fb8ada47ea901cae100fa1a3c6ae8e6900b23afc0d59203010648468a9821d23e23ab46ae8c4901b238141789209a282225c88e52038aca1a4c570807d08e21a3c25184eb043a357475f81ab23e23ab46258c490f3a210c40081bb0aae19a477382f30a2644a41b483a9067a3bb439b8ee9069639140288483027604f42ec92018206170a2abc79f101621648b944838aae120a8b9c5650d2a18fc891d1231dd12b866ae8ebf03563b6402e8ae11cd248040f3c08322e6079a570cd5d1db201742b2869309d206ac8f88ead227215ac74c920915c20bc490151fb86e2064c43a880b23f521d63358874a41f119c23e520da3e2))) (q (q (ReplayFast.packedGroup 6 0xf2430f8ecd098235748ef8e448c3f07c416a868f0ce205540368471094615e413385650d2631246258ee50ea10f262b282d50d1e19c4775866b02aa01b423884a30af2099c6248c4b02da41348ac8ecd1dca458208bc5651d3219bc0f882d51892055462581170aea15e430f8ebf0362170c3d58ecd098235741e48e45008603fc3d747ab8f5605523d8c27922e23ab23d5c2790fb1187e16a85651d3219bc0aa806d0c3e024c02380431d9a39143c4c4c11ab9187e16a85790afa31240aa85651896187c7728ecd09821e2230fc39d0aca1a4c3a8455584f2459208bc1f102aa0b54036847109461a1c1cc8eeb0aca3a6408b84c11d9a187c702852100c217ac2fb85f90f563afc1b790fd0aaa1f3a3d5c1b1077a05f230fc15505aa01b42388047073215943498c4918961454772809303621d4208bc1f102aa0b54036847109461a1c77383991dd6159433781171c0a018436f8ead04f23afc1b7884921fa187c3e785eb0bee155677688790ff61e1422683aa822f07c40aa82d500da11c4251861d07323bac2b2866f0a2a187c3d58ebf06de212434a885310f6206408b809300861554722411785aa05540d687891c8a3b3408b85868f5701b40d883bd2275187e62481550aca312c31f86411dd23b9476641f188e2055416a806d1892187c74c821d0d1e1eac02180ff035a00a424b8da5112e17e406181f08f5f36ac2eb813c8f57055430f8e990d1e1ebc2b284d31d9a12947228547202a206443d88350b42159c6ae8ecd1c8a151c16a81550aca19ac3348eeb1dce099c8bd838f0da62bbc37bc6f70e6911f616a80ff02aa010c2b2864108ce11f230fc4a502aa134c76687890aca19bc3d7864108e20b540368c491896125c30f804301fe36940bf8443049601840048e050a82030c856813d00521074816424b8cde08643d5824a8c3f12940aa84d31d9a1594337861e8f5f1eb474c82d502aa0da4048806d209a1a3c10e849702fa225c82a47ad82aa134c76684a5092e1594337836902aa0b54036878902fe03fc30f47898aca19bc16a8155035a187e6ae8e4485ab39a43d88ebf031e05543d68e690aca187c033805f1db238141318836859f0b3c1f282d48c3f21cc4008e051896055462486150f621e2425287ad0d1e01bc23884a30be215942608ecd1dca1ebc73486930c3e078c4e187330ea120063d681550aca098c75688390c291ebe30a87ad0d1e055403787b10f12129423884a30ace3afc734887310b238140f1815b0f5e210c400826323d13b9632f90970b0d21660aa87b10f1215942608ecd0c2a1eb4347806f08e2129425185f11892312c28b8ee710b2391424185870cb61b5c772487382aa1ec43c4856509823b3430a87ad0d1e01bc23884a5094617c475f8e6906e23bac13185730fb31f6475648598f62042c0db47d982aa31242b28c4b0dca3b9432d907b0b0d1ec60aa82670f5b39a40c88e691d321eb43ec8e050aca019430a81550f62134c7668641094a19bc10c88591d5a0b643d5824890b3055413c87ac88fb11f48b4854123023ba23ecc0650c2a15943ec883790723ab23d8c15500ca18542b2866f0f6220dc0d98e4501fa1f64756887310b121d603282192352429c898487380ca086416c9143214e09222aac1550aca00ac0238ecd0982155241bc0650c2a15943ec8ead106e216670288398a2e185a41bc15500ca185403891708fb309e40aa47ad9cd23a6403286150aca3afc3c4836d094a44f43e787d510f2217c3fd87ad032e0eac3d8820102b51ec623887b102a91e26734861508e205542b28ebf032e1e2474c82190cde0db489887d9101620ec42c90b50d2a3b3431d84d30b0e15042d087b18ace15b41cc8eea8f13055413186150d1e39a475f81970aca055403884711d5a1e2425185670f623bac335837123411ec6347815500e211c425185650e66413488e86168f131e2404881548f13159475f8e69032e0554873866b0ada0dc43c488750752202c19e87b12352056472280fb008604f42a085a1106e20e442f884310aa21cc83850e79d5a1854347815500e211c477590e709461ccc82681550aca024c8b88047008638147668e4505fa35743348ee6a1cf3bac2b2861502aa134c7668ead00e23bb439b8ee921ce413487b86691dce447617e915ea1ef15142b2864108ce42d4429887b103211da873c5650c2a1a3c39686df0dca3b9c77286a5049a1b5280ac03d0aa938be33587ab22a9185630a91d902aa439c73485650c2a0614624804301fe38bc31f863d0c823ba47728ecd0ab204e427c84fd202938be8738e6901fe055403685651db212d47178615030a422633690f7211244ca873c5651db212d47178615032e20848e092031d7d208610c866d08d244cc42888790f9e20848f0824a9c5f3a64717861503523afa570c33d02791bce40587d88c2b2b842b28ed90cda11a40aa84b50c2a06cc0d68ebf1cd215ac249882710861f5c37991ad1d311bce0aa8ae10c2a3b640d68e690ad6159425a866d08d2124c77688271086215c0d98ebf21ce1bcc75650e784c60552379c565096a113c8de86f31dd21cdc77546158c2a159476c84b50cda11a4891911d1cd215ac249882710861f5c2b2915521cd448e30a85651db212d433684691d7e4474734856b22fe46b288eced90aca12d430a815515c2) (ReplayFast.packedGroup 6 0x3902838c8070a8e206c837852b0b4941a639b8ed6a0ab1dc4320904da196214489950358c82092a817c63f0d29408e01c90bca02b192c90750138dd2045a808c6e91d21376e3b78ddaa01b15b475b4eef80e2024a76cc26b1c0e098c704c6e91bf92a0e20c8fe6812b38247768e03012a37dc2b58ed91505399e412906f0b45398e73180611cce38147324e09822e01c444b89c301c2381c36e8e089c833aec72087891d813b6608b8eed1db212bc7014ed980e2225c76c4eed81c2045a775c5d903b52a0e08b860115062cba774c493104a41bc30085a29dcf196c2824ee58ab24032768c071112d3b362fd81f2988b311462385c29cd315643a84db78bf207b23c6c1e31cc50b56905800b0fad025603680950022022c16a415581c6035c6dc82631b6d02560aa8095022e09f413f8dff01c63a9a0f8ce9103e2463c7348369210507c60f884691bfa3a446dc82190ee2463c04b803510520da43c680fb02fd390e03091e49abb19bc12449c38d0e128a0aac09513863b4408b806d1d9a0b5407f81171c86357413381551c81390e08b81551c85357608b8d5d1cd20556300819d02a93b360d88ecc9da3025408b82791d9b03846ff49c3812a01b408b84a30d0e270c76681b105aa09e407f8ed1111a38fc300819d13f93b464468ed09db3131c703488d8dd22232768c4c71d5d3b3676186dd1d813afe0318e049d5b31243b84e998f06118a734c1f11c7e37d47028e3c9c8b17bc7fe4e058ee219ec16c8c4990522bbe3798248938717ac290488d8dc23bc2440c4bb095e3b2a04ac06d012a024a23ec5f908963ff216ac17b02fe110c2fc8ffc82ab045c5418d5d13f9025608b8095189102fe3a18462812b11f40d6818500da09f41318117012a02fc0f889c301c237ec6fa8e0705aa380204ac4a30d0e14842fc8095030502fe5778116812b0da408b839d08e2128c28c86670c5a1a1c0aa8029012a027429085eb1c0a223405f87891101381630084fd015238142638ef10db23bba702ca951b5707d4528447d88fa312408b4d5d898e12bc76d4c4b8d1e128a624c0e101ee37f244bc681094511f60af815d035a045c13e8263112e11f4440c0e11be911f6036811708fa03846fd8e071c0219ec3c4447d822e180423e8c491d9e12ec440447d822e1804263847d1102128c28c86670f123b541b78e94912f098c13e815f02ba061408b889703e2270e2578601111a19b42488825219641bc42885a52266150431d91d6912f225c62481170c02131c4e14c499d363b6c1b785191de9270e08b89c315df03847014a838bd614724e1c06d022e128c28c861d0d0e161c2ea8521217217dc5978b310e3e03847064897822e180444084c7111b0384703488196262a0c85c81f50ba6290243dd025239d21e623791b090e7019c8a841538cde054a438c073227521be02d90ec90db12e48a548498cde2122433c6732325217e02d91c890b701a489c4859843a41a2427c4112045213625a91bc90970dbc436484580b6479a421c06523712106237915c907f01a48e0483d88d2453241cc06920e520de10b909a904f084488a48198bb240ba113c217044d089610b82248457085c11541cf837e073a23bc46708ed11e6233847888ff119c23f480b873e404a0f2c1c103c9091610c8244892711a4249424984320922123c219048d12562348494900f130480a47d3908a1f4a3c6c80b0f191e7e405879e8017210c00548059086209a351c8670d451e9643387a48f9f22043e7478b91021e2a2d7c88d0b5d1fce44687f29003217c43846a390b61a8a30dc84f0c351ffe426861a8fb3212c30d45af907a16ba3e9c8410b5d1f3e41f85ae87bf201c1ef478b900a0f7a005c78b00151e363c6800a8f7318bc35b47b1838647423d7c06323751eb62e991008f5701a48cb439988e20e623d1c4b723651de610e88968eef086c88942298c9208a23b8c0690ee11dd621d90348e031d5c85146a983861ee2084c1c7021119c63ac8700853f087c14f461f8eae1dd230bc7570eed18563ab877883b3070c0ec41db8386076a11ec21b047915963ad86a8894711c4251433b84420cea29fc4730a7d07b60e281ec83e707140f941eb838a07aa2aac4132021153e2fb90e88a331a2c338448f8eae42aa245c07d209911f674b8ecb05ab19bc3c441f180c601a46fd40bf9c023a54768806105c6086412487cf0fa621e443787fb0f460eac10080be82ab0fcc1f68392822f07c408b81550aca1a4c0ea84e284af19b4234916f091d07c60aa82d5022e3b6430a80691d3207c41318ead00da024c02082568793057401441f182aa02440aa8565022e3b6430a80691d320b540d88ebf035a391433684b51aba3b34023846f030a312462582631d5a113c1e4885f0ffe0eb41a58ee90cbe122c2ea854f03e2170a1e4c1171db218540348e9905aa159425a80631c0a19b42348825091e1b7c2b48ee71dd60bf48bd41f1822e3b6430a856500c6381428c8616822f045c0aa826707923afa08bc56502aa07c42698ecd0c82129474c866f022e06146ae90b51c8a214c43d881907923afc23e80010f5a092a1e4c1a9022d07c60f88ebf0aca05541e485170aaa3b9a1e4c117030a055416a806d0f6238120f8c117030a055416a806d23aa024a08bc56503e20b5408b868f0ce23bac335815500da)) (q (ReplayFast.packedGroup 6 0x3ec0ac856b1f7e161c28a85d523893b162278e069d87193c863904b241d3a860a980eb1ecd3a7e3748fcc9d3709fc7c34e95882e116c1f682d09c8320543b3415382a63a7a4f6ce050ad61bde843882482a709e47c386f702a6397c13e826f1fb23be433790b70c8641da37bc9ed1f9a1bdc71b806102a6397c13e8fd9096a19bc7df827904de3e1c77c90b70f86402412482e30a163f7a4f6c4c71d8d054e02186f71c6e054c744806d035a03fc4f68fbf00c6024c252827d04c609bc7ec8f231df2190c8444a938be215fa4f6c06d0dee024c25284d309b2135c1318fd91c823c8a0f1c143091a16142b58f231f0e0e5c0cb836d13d9054e76381531f7e15ac0a185850dee38dc0f18191096a2a4c6db809113912a4e6db8a9282a73a547e686f71c6e078c02f804309ae09f4131827904de3f647918f871df246b41b681530c861f44001824b20ea13041158fa906923b947f14e958dee038471b4e638bf2429237bc27d1fb21bdc7d48e63097a12ac7694e638dee3ea41378ef904fa3f6413c8f8704c63c8c7618e6300863f3472f90b70f86154c75046f784fa3f6476282631e463a6c25284d31f7e1bdc74a4e9b808e09bc77c827d1fb23a6c6f780370c8609e47c382631e4601ac0498ed51cbe3b940d68fe31d120d24032822b201646b276ac2791f0e09f47ec826f1df23b1485b907510a63a5426384b51da73a847e64ec39d863b1e13e8fd89d8b19bc74f4ec39d3637bc1318f230cde3b0c7e6902320a2214c74a4ec384c609e41378ef91e463e1c0358ec309ae41547df4ec38c8619bc0498ec31cbe41dc85b4ec3835a3a240328ec186da40d274dce9b1d2e3f3275ec1271d771074751c5d91fcd3a862868fbe9d3f098c7914e9b84c63c8c337826f1df209e47c38e9b094a3a4c26e8fbf1f52154c42890729d3b1e2472f4e9b808201ac049850d1f7e12d42a9885b0f863a2485b81ad1cbd3a5e3748f670dba3f7c1318f230a2e3efc2588771100a215c3378e9584de3be432186949d27135c7e686dd1ccf145c7ef4e63808a010c0208ef91cbe37bc811881f0dd21e3c7b390b704f23e1a720c08f1f9a3ea471b86e91ece0184320866f04f23e1c81a87890d2a0db472f88531d1206b4828907501fe09bc77c8ae1807e483c115854115c138f602d919c8c2715ac33b83710c2538be33d806905b63ab223cc03d08f1383617e8e0b8d12419a704c02902de033a703c197075513fe27f90cc9c0b019c8a440959dda025476c81169c070edc22d4e0183be0f7a6ffc6e90dba3aca6fdc33106b937de14e86389beb04240144dbd8b7a147261fd11102f9206e0af80288fbf10fc230478d887a11823b9c55b02791dbe2ec8a8288f3151c23c4611888a0ffa27fd06f104911de8c585691ccd0ec603291ac85ef0d642ad41f1a39a201a09dc3790ada21d2080c6411c5d025604a869d022e040409d81f0858b173c2ae41f19c0e038c757413b82020a0c04a81170276129417b8e0920221ba4755883f058a07c217bc4a509a640443748ea90c8238bc75b82c58e7e3ae209dc101012a04ec08b41f180c23b7c7028eb682770a0c0448091094a04ec7048e63202219bc3748eab0ee207c486588510d2a45dc3208eb109fa3aa209dc0890122023c25284d3027637dc6fd8e010cde19043c48df501fe420c1b483b1049604f42a08008827740443748ea90cde018432090b50f12092c42883692012390c73290831c7d040604a84a504f204ec0808e9b1d82216c76d8e9b04f23b041b68091094a134c7678197058a184433a86791de23bd477b876f0e6e3bcc2a282f7103611da17bd08120de0eac2d2844d0bfa1e12162cec11d360db4703805f24161f448288ef705ee36ec1628ef485ef050c1cb82c58e6e3bcc32581558a8a11da080c13b04f2025425281011bf637fc032866f235a0db43eb8805049612943208e0109a6452470141018276025408b8101022e0254252809104f23a4c16287730cda3a5c0cb8c3f0cd23a7c33385130cd63a8c61c8c370286023c3718ea51d3a1dbc35282f70f1a1cd437e815509fe170a3c6c1f3022e0e4419b8331027a18043c687df139530fe74a90711c791dce13c8e93058a3a5432084a50d2a215483781430122065c61f8dbb0ee63a8a6ddc19706e236f261fc3970ee73a9430085a50a8a1cdc75042c580be12942698e970ad619b40cb8ee8820309e4162877304f23aec3208c41187e19bc02f8091011e129434a824b1c5e214c42883691d8e414480490cb204609243b88dbb05c63af47618e410d16144c08047738cde017c04884a5235a0db480488510286065c85a8773072e3b546dec56d13d91dce34a863f0c8241a476942c584f2129426982c51d7a20fc3b88ec7219621444268ec50e6e3b22162c66f00be46b41b687d7100a1dc476e80d71b7904ee04a8eed1bee37ec70382791bfe04ec70184a5058a1bde4288553a1961dc2162d1d31c1a213470587371c1d04ee33780890122023c25284d31c021e2485a8df510aa03fc840817f06d240d40048541027a0cf40d483a882030404162813b0b850b1637e87350a7e1dbc2a987548277074c2ea81388203007c08181010b86074c05a85d5058a0af409d835f0ee61bda84dc5fb1ff941ce32086949dbb13f4030824b241618f43eb8edd100a1dc2720cec10cde) (q (ReplayFast.packedGroup 6 0x284a8b5c20922023fa4509916b22db082c54a4e038872380a74cc3d11d3145ae8808a8922cb1e0c8b0c52f0c19457e206870b0ebd45761da845aa20344041008fe903ea291a8adc6c10ed5456632d91d68fa71f4c443482da0561d7a3cac7951059454e1e989fca03b114480e87608ff31fe41bf487790ee1da28a8c12f0abd453e1018b1ea29b174c3548fe70092029c08d80288fdf10343f7875ea29714e40845149879a02140dd513f882e0f4422f5101a20244fa6d5c2031b55450e0938360a27f07d41018fe914a144f6116835ea27714d42c0513987a2118a880d1010f0644c61e89129864e118a891c12f06c14476360903aa22b021414551138ba61e0c2f5860aa20307ec0fa8fe9136943de10189fca1db10fc3bf8460a07740ec3b550eb8bde403a874c4390772117a873c435086e29ca3f7c7ef06a1439622d83ed059942b609a8fe6a15740dc3af50a78fa62252851c43b0609422e38f8768a10f0cb440150778bd2182a838c113039d3fae21c83af1fd539be12682fe9aa710e41db845e9aa339bc6a9806900ce35426a9ce6f1ac601946a94e6f80b2016c02e8e6ea0d3016c25b867b010643942494da5835a3692768c4d91da13b7677883491db9415601f8ef1209645a27ffc65510f13b7e3f482ea9c6f01cc7ff4e0d8cf609226ccc0751c1911ee204828f2099054e0a98d991c6e11ec2888edea09b19bc02d8d5d24160cb421683df85d61fa41ef5023806606ac771cee322d140560cf9190a023152c80a4fe3806621b27efc66f0d293f6633790b49f9b200c3ed82b69f7f142c2824fa9805e130c76a4f87900621f43ae4f67898a41ca6f7c6631bdd2b863278ae09e4717d47fe46fb8df60cea77bc6431d8d1a9e353829e9c6f3c8c71b4ed98066020a6f7c05323ad145682090ce88f711ec76c8dee88f714547ec81531b3213347918e3708f63efc28a8fd91fbe143477b4f2382a603646cc4ef78dba3f320c3c187010511ee7ef81531b32017428a8fd90cd2124477b8fcd02a6366402e88290f3e11ec77cc1a7010511ee0a98d99006611ea77bcfdf0a2a1b747ec451582a6366428a80f11ecd3b960288ee49deb19d48b64ef186923bc228ac1531b3214540728dee9de7193c8674ef18c9a08aa776c33107293ba61158edda1160ea228ac27b1f0e3b747ef82651e4619d40a98d9900b609c477c80311dd23bb412482e31c6e14347df851523213bb60a98d9900621f5c8a280830a2a3efc0a98d990a1a036471b4ee982a6366476fc0f31f993b760a981a51b313b660a980e51b3114560a98d99096612b428a4ed38922460c8674ec7806e0aa48634ea1807a0d1c1154e9f8ace125274ec06506da482a73ac0690cde19042558e749d37061474bc44f075921ce01f84ab10e608aa749c5b10b053a260b081089cbf10ec7f64873a0ea214c89942258a6a44fa0f1c03f0c9e3b541a3881f0f1e08aa0a9c1531ece21cc7df8ea11df2078c0158047008601047d48e5f1bde12a42a382a91d85078e4398fbf02a63d9c0f184af09523f3474b8fa883c7078c4398fbf1d423a247ec8ef902a63d9c749864f0c9a3ea47f184df1d3a3b941358e5f1e4600ec74d8ec704493a6e1548def09e203dc7e64e939d123f6477c8ed31d3e3a4c7d480ff007e397c76a881f0f1e08ac1a38e9a9da73a247ec8ef902a63d9c19e8ed3030a06b40d88e5f1f0e00ec2278d2f04553b562a3920e9da701b4049826b09be3c8c7d4803f04563b1e2a987c29d2701b476987d110463a7c7d4803f1d8e207c3c7822b1d2609ac79180690cf61eac87584929d2706b40d88e929d3f054c74f8f669da701b482890751d8e3ea426f8e9d012608ac0d6803b1cbd3b1e01f920f0a82151c72f81ad02793a7603684df012609fc0d68e939f0e0d1c72f4e899df219b425a86431d123a4c7c3869510a621448289075219642dc72f81ad01fe2b847d48e9d067a0d2409e85591fc53a76115800109213a260a98f670056011c02180411f52397c6f7854705523a22749c1b10c8601b404982671e4601a425a866d00da3a4c8448fa901fe3a72750c8731f7e078c13b8fd91d4209747914ea1808a12d403680691d42397c0d680ff0126422474986411f513a8633681531ece1e247d48e9f81ee3f3474bc4f101d637ba749c1531ece137474f4e8989823b0a439c8731c6e054c7b3850d1f9a145c3708fde9ccf0d1c85b8d2fa1160eb20f1c1e31c6e21ce0a980df1ecd14567e6847b89e23ea20f1cea11bde3a2428a8ef908f612940f18f2304d63f643218e931f7e019c2b5866d209a124a0f1c09103c63efc26c8e931fb1078e11f81531ece078c13f8fd90dbe3f7c74b85111f9911ee7448ea11bde01ac02081531ece024c0c2847b1f0e099c13f83cd03663c8c7ec8e5f0cde03f46978fbf0b0a12d42b58b1d040221ca697c6df1ccd34b62b584af092511ee744851502a63d9c69787fb20123b1c23d8fd904d63c8c03282450f560b6c7338fbe88f70e7403581531ece34b4349828308f63b4a763c06b02a63d9c1b4836d1e4609ac7068ec71fb134be69783691daa0db47ec826b1e453b561ce806b02a63d9c34982831da73834763c6df1fbd34be0a98ec51ecd145604c806b1a5e34b4139825d04ee3e1c7918fd9032e019433791ad06da1f54804836710a242d47d4866320fe) (ReplayFast.packedGroup 6 0x71c0e48091028a023c01441458386071444f88a303ee22d2050c3d3171632641b281c7038a02840bd8179071617040e29205213e1faa050c1c70392304c8f8814508de0284014821d18bd05160e385b70b820724646813917de15742a3818b117e22ec0144139838e070c2db85c102720bdc09b40a1982601945c58c990cde0d948f89205171e0fe40e383e703860724237907f00520b2c61d80370c8602840a2819516aa134c4108c90828b2294051889a8143019410c81c3038a22dc44c88e1125a241c0508145028e0b52902c4c1098e480e64684ef192947c65c58c99171e480c62f91f1099a13045aa8047191947c63378cad171e1a54429905123e22e1a901c267170d47c60238043191a201c5f74cad8c82190c6468053187532a633586949717071c2db81c9171647c4014846f0a062e3c0e481c7171647c4014846f191a00e42388c91095232a461d864f219e205c40f90cb0f3e480c5aa87a323f632b43a08c88a407071427087eaa3f701748fc4ca988e232442378c8d007212a412f827504ee317c6448b5500d232a48fcc1ab010547c61b2821b07ce0fe4165863323d3194435b51c3838e07248e14ca989861e643cb9051219646643d18ca90e7232b25c5cb8b191a00ac8f48b55008a010c61d8bef0c9e151c23f881f0f1e09fc7508c88a3d303945c751e78f1e186a5c5c36517162e3a5dfc7d7100a12525c5cbbf171531e62b49068977f011c5aa84db23cd2e2e0238b5509de32542648bac86cb2e2c1b28b8f177e31e464651e781d2325263cc047170d2efe2db84750a0d2e1e0728b5486cb2e2c2db8365170e141a5d6c1c50fd52e1e5d2804723cd2e0e06a8b40955f03bc5b2436587ce0fe41688b8b18f203ac59f8047008a010c5df86e517420d943a18bb286cb2e0c5c38b9507ce16dc1fa85c1175a0d942b18aae98f3039c63c91e5a3ca036c5c051e581ea14445ce51e1898a433a601c4b7099233aa089c70b0226300a557c54b069a2aba7dfc50d1a1131e65c586db175231e402380e716e12e2e8f88b8a98f316dc2834bbf98f247845d24b8ba3d23efc1f383f905a2071c1f785b70392141c2378029043a0c048fb8bbf23ca31e45c58ba498f30aa41568c50977f2efc16e82d918f12efe2de85b70b822efc16d9078a3ef07240e280cea3d33efc1f383f905a2071c1f785b70392071464f8b8f194630ec157850708de00a410e830118be479417180cf17853efe1f383f905a2071c2db81c923d2327c5c791f118760abc282850708de00a410e8c5f1f7e08a464887c30cf601a48048249038a23dc28880bd178547c60e385b7039247c28f4c1c70b6e07248f491f1a0fe141a8f4c3ef07ce0fe416891e923ee0bfc8f891f917172e2c5c08b8705b20aac8f251f987de0f9c1fc82d123d247dc17f91f1055a0c5c8f251f78b6e47d62888504a3e32e942db85050a2203545ea4fbf8b6e3efa8f7d1ef0a1633ca8f7c67b00d246542888bd4a3d3071c2db81c9043a00a42378506a3cf039c5b651e5838e0724490891f005147861558b868def15a437b918a9423085450851d9849a0eec14451d588e611c42c041778bea1ccc0bb8582a3a3087c10e82fea39f175c04c85c3239b0fa488451cb82e205d401451c98a6a15728a7c35b238940f622185f502ee42921eac44302ca07aa0f6c5f502ce07b215cc5f502ce429215ac2b907aa0ad2508c20b04062842509c20b11b51fae3f58a13207a08048a751c78cb21adc3178718a38b198411e43078e5617cc30b4303860e0fb418151c18be205842c151bb82521ec2873c41d21cd45fe395854ea07b1fac509917f207946e61268396a36702dc0f251b1825215728d6c16b0375464e32b823ca203174c80d503d83ea08045234a978a7a04223f5c7eb142644048b28a969b570cac1ff4b2d887640f254bc3d11b5610640ee8203157e2cb42e491a1152e2b8c21d9192952f10443588a97230546a64428760a343027c827519da3060bac3f187daa32f10ec76fc3d11dbd464e192845a8edb179c21b871f0ed943de2e9878121ed460620a83c308bd45f6360916d886e179c3b550f78bda182a873c12703b118a6314917ca0ef10e422d4ff3851e3f3229fc6fd0a7d2a5e22a876094e70c4488e49fb882a117a3b6c14f0eda3fcc0f247eb94261fac3c189fa93ff200c3ed82b293f707ec87b47eb942607ec3f549db9062213a4e8c3c508bd1c062fb87008fd729cc509910121ee106487489eb085e27442e9907713f617940a783cf08c6117c1858325087e276c4ff80bd051e1b043f582ea94e729cc5094a898e5a185a539c1fb03ea26d23f5c1e50f821faa509d18115120f3c5094a638efe0602509d10114c646045448a731426464c22d843b087e2a5a509d181151229cc231841914261e0c8b64edf8832117a539c30b23022a241928a7321ce2a5e76f8a96a1cf4604544843f2202298c358841121ce117c20c8a132042028c44281df2305439e8c0877f15113b7e8808a6314e60a3c35884110d82439c76f85a70ec23fe443e80e10fc60baa76fc6c10ed640ec44980e11dbd464e185831108b610ec5394461864a11828c1c28f06220ada8c0c209042a284c54a917f8ba645d629790b8a2e717b43be860aa2e30cb438587eea2df093c01447ff80161ffa8b5c42b0ed14406880916b1fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2c679866d097201740688bd51733033c16b82f10922312463a4b8b808e2db44a88ba5170e341428680d117a925463398d19170e34140e284f119ba25440208b6d098a1faa4a8c6731a322e1c6828b8b19e6142c693866908e213c466e8641038e070c0e480b5175200a428682a118ea086c5ea8c5100c20b8c01f8950971719cc68c81c50fd62e1c68284ab09e23372339cb99170e34145c584f119ba2e8464f8bd117fa3424628864f20da31d41348cc11d421f0c86580db17aa14342888cf31a4e01743398fa8a0db2e2c5d08bd117fa34246288c9f170e341402d906d102e402477a91ef1a4d41b65c38d0509e23374019906d19e612b4779506d970e341428680db17a93ea625684909a132e1c68284f119ba00cc0e381c90436012c12f8275005231d4660847100b6067c6844bd197422e1c68284f119ba00cc1fc81c707ce070c0e4804917a20b3410d825f045a00a463a813708e2016c0c28d0999e612b48c84bd18386072405a4ba1970e34142788cdd00660714138827b18a233045d087cb103a2f44190914101b22f525e8cb871a0a13c466e864f0386072405a80491f522ff25d0c64f038607248638ea105422ff402480b497172e945c580e516d92e665c58b6c972b459c7794b8b87f20f9c0e181c904ee09f401c82cd008202d25c3c5bd0a4a2e5428e8b87174a2e2c29283f907ce2e645d08bd104fa131c68c4ba197422f442698bac9753071c0e4821d00fa00a25d0c5250b6e14025cacb95174125464a890c6974314945d08c9f175201ac5e8c0f316d92ea62de81c9038a033c17c851a972b2e1c5d285251742327c5ca81c9038a01dc19080ce97432e2c5c38ba50a4a0fe41f3830b17330b345cac1c30b6e072405a804d0a012e2e29281c70b6e07245c58b950a4a16f428e8b87174a012c0e181c91732327c16080b4973301ac07a8b6c972b01c403b8b6d01ba2f525c5d07f0a012e1e5c380e916d92e1e06b8bd5013e01ac5c3836505f2349c36e827d1a312e1e0e481c500d6033a5c0c5cd08261d825a2c1df10212cfe395857e935706542b59068811f00e40478b8f01ca034c5aa806b1785023e07880eb01be2cfc0358b80807300e4047809107ce070c1f781c5168a116c4d54b458072023c04881c3038a0f3c4d5408f811e03ac04781c50fd62d148fb80df17012d161b28039168a13bc1fc83ef17160c14180850d170d2e2e1b28039168a13bc1fc83ef0a22142c17f8b8784d62e545d084ab17312da65c384c116d12e1e66884b519b12da62548cee968b00e45a2821d17162da25c1c3bf16eb05b417b4b4587f20fbc0e481c517062d1418080ce968b2e0c0478b4516ea2e1c28b86e919dd2e7631286330d6d2e0e5a2808f01de2e0a5c5c1c7039211bc023802897072d1404780e317012dd61f383f916ea0b2c5a2808f06ca03bc5c14b8786ca1a941f383f916ea0b2c8f44b83891a16f43748ba1120e146a5bac1c9038e41fc5b4c5b70a052d661fc83ef039207140678b4d8a2e0c025a2cb9d01d6023a557c48d1135241e328903e85ef1ccc1ca418b833e0d1c4f2403983162cfc0478039155d062e047803905ed044e2868bd08073062c4838b4507f2044c1f380390596152c10d81c7039211c48364b4587ce0fe401c82cb02260fbc12f8aa3860247da382c02d00662e5201cc365011e13bc07880388ac70f9c1f7845a8a9716f42914039811e044c1b28651167e1adc34f81c9038e18cc318802900721d0c5be403996ba2dc41fc83ef0a9600e45a0830505ba158a01cc50d16c219cc12f8b750c9600e42338b4d042e3b1c3e187cb108e2074382847e8ac72dd41f383f504be09a45a68b5906be0aa41a48aa28a972d745ba864b16e20fe41f383ef0b6e0fd42e08b5106020b6c8fb8b4100c22da40278275168a158c1b0854b16b12da65a88b4d1d8e402c77a454b8a960d2c5654951a0160922089c3650d4a044c8f4818b120f023c5d080e716d122de027914e8227062c04789070226039c5d041138cfa0d9435283e707f20b2c45b85bd07de2544089861704be2e0a089c5c10cfa07240e383e707f20b2c83f83650cba086c35285b707ea1d0c2ad86710c7200543a183f902252e0e1fc83ef0daa144417f495187ce0fe416588b70392071c83f821b0b6e170439c855b045e00a4089d029038e070c09f869d130e254408988e4920f062c1f383f9059622dc5b4869d175922de0e481c720fe142c44c8b6109522d7244cc4c3096e33420c5c3650316226445b84ef1043142c48384c509722082483cb6109562d7245bc8990316023c45b8b3f16ca12c45b08517170522de17b808e914b229426284cb19a922965b284bd16b92266452818b011e22642658906914b062c04788a50972039c5cc850d116d062e047818b0dbe2e1c8f28ba8970f023c073818a920f1b7c68448b781b6039c5c048a596e21b7c047489b8b7a146a0c5c08f0316226636f8b708317062c5ae808f11321ba45b248998a162d84288879d00c62d020c5cb3f011e071c0e4907f169a3bdc36f907516e2214c0e481c720fe2d343219133031520862858cd085ef039407a8b9c85ab0174249418b96c21ba42858b6481431a94877408f971e2e1c5c580a1011e051610d821d0505023e050814519120f9c1f7845b011d05165c58c9906ca48145d6408f8352) (ReplayFast.packedGroup 6 0x1dc5b08073169201d45a8867b00aa2d541b28b65095e38bc696883f16e220a45bc86f30d0a383416b8ddb16f904e60028089011e07148a082d711762d9409c8b5116b22d842578aae827322ec17e8089000a2dc45dd8b5481132eb41b281c70392022401c84f709fa04e410e802908e209ac33b4139975a07240e18089007202d4150836509fa1c1425984a5038a04e48a08b5905ae2e2c3398b8e8273022401c8bad06ca1c1425984a509fa279c0e481c3016a0a8427b88210ce604e2044c0890967023c5d683650b7a170427b870509fa12cc8e1807100de01ac0368581012a184c5b4867d0a95184e0e481c3016a0a841b2870513ce19cc5d044b386ca2eb427e870509ee12cc30980930cee11c45d483d3050519de1b281c9038602d4150870516d2279c5ca8c4d19b219ce3278aa28c270d9427b867289672eb41b281c9038602d435984f71786184c259889a8c270d945d684f70e0a13f40e481c3016a1acc5e1827f04d6071c1f385bd07de16dc1fa85c1038a024c0c28613005219dc3a1873d0ab60d7c2bf8393027e060c0db467787ce0fbc22e8b868c270f9c2de83ef0b6e184c303845d12a1184e1b281c309fa1c140e383e70b7a0fbc2db83f50b8207143a1873d0ab60d7c2bf8393027e060c6de914105ae19dc5e78613183e306c6078c2f182e12a48e946139792184a5e7c52912c12f261b683791991184e6358c6718c631fc5f484af0c252f0e5d6826b07f2071c2de83ef039211c403884a300522d6417f85210daa1cac30b877d0efe25464a8892c97771b845b24bad801a010401c4ba199a2319c75f8bc8972b070c0e480b505422e543208aa320252e563748cd4971f33445578c66971716f42db85c1188a30dc557c06917f92a8e01f8aa293cf30ec646803f1715219e03488668cef31bc08b8d111976308c6758d0d0cee401a410ccd501c62f2209cc11701c62eea089c03f0c9e431a002c365000a044c44c84ef1805044e047882102720d942388ba901ea036c27b8bcf00ee2d62002c8bb0272001408980f519d5044e41084711752044c5ac89e70271044e09c807713cd00160478365000a044c0188139155e03d408b4aaf86ca2084382c1c303920b2405a411389de13dc382400586ca023c27b8aaf011e123409c8365022619442de86a50d6e13dc16480050a3a0bf407a8c6f172a2f5217ec1c9038a0bf403a80ce93cf03d463a400580fe03d40024671803a43d2259c01b003a19441fc83ef0d4a19f431c86710daa12cc2888ba08ce316f41f783f50b821c8c30b87430ce112ce2de89e70da904e61b2813909652e2e1b281c3039202d415082c91876193c551d0cf2096431a4cbc6f30f5504e645d813900fe13944cb808e93cf032c28e499789fa0d9245dc36509ee023a259c13919222eb425684b3240504e609c807717860d940688b8f01ba279a09cc47110422ea462f805b06ca071c0e4803900522f4427e821b191a30ec5518c490272304c0ca80830f3241447794139843601fc1408c950b7a16dc2e08139035e15745c586090c02265a09cc1c70b6e07140bd813923922fbc5c581a111752a8e25f89e789ee3252410c00d007201340788c8d0986003401c804901e22fbc0258c3b009a3234089882104d2078c644482181e2279c648800d022601fc4108c9501ba2d645e149e7801a00e402480f117de012c61d804d191a00ac1b2811300ba3144644826913ce317c6518aa310ce2f0a628c8a5033e451c3e54bfd8cf63ab2551c3f907de2a8a4f3c6510d4a02c435b48a58c9e3a82410c00d0072012c0e385bd0b820714849828107a61d041de81790b05044e03f8365011e2ff427e89e702261314452882118a1044e5fe808f06ca13f44f38cd9095a044c6774bfd97fa03c464c411381ea036c0898d0098a31b7c6704c4989ee0d925fecc4917fa314464a850d01b22f0a628cc9f01b6314264fc5170a16325463ac0db179d314663a8c510dbe2f0a63ac48d016e314436f905a98a316f42db85c11f7e41e2624cbfd01ea03745e185170dba328a5fec08f01e2324402e836517a20d940e181c917fa13dc05a84fd192a0a841648c8d217a30ec40f878f106d2ff60268c8d195a19b47694bd589ee13f466a4bd1806613f46464ba58c82433a5d0c24f05fd279e64c84c5191907e62a4834b13cd07de0fc81f7040a23ca0fcc8df03f225fa5c3c1c3038a2e1a5ccc90511a2083448b4b8b97de151c6464b8796da241410488d096db07d410088de92a3070c0e28a10925b070c0e288e191de07d448946738b7a4302313c6270d6d0d961b28b870a5a34121b2c365175a19cc5ea807700d633cc25b8b6c8ce719cc66e8b871a0a13c40698ba48ce707143f5867309862db2339c365001a01ac0388bd519e612ac68c827707f20f9c0e181c901a62e9405a827d05990d963398d1912a22e941b288e119ba24b40698bd4925b2e1c68281c9038a14340678cf305e219b42558c7500d22e62470c951174a19cc68c8b871a0a0fe40e383e703860724237907f05a62e2c0148ba117a2142c67984b511c2028c4964bd197aa087463a83f903860fbc693830905c62354051891e974325441b28b8b0ce634640e481c708de00a410e8c750cde2e1c682850d19e601a425a8b99839207145cc4b8b839219cc68c804716da25441b28ba5038a)) (q (ReplayFast.packedGroup 6 0x52c88c4337866e0e52700c2f30a46484c2904c9f850648d414442f9891e0be423e4461887611821a0c6810c710ac61a383411c020ac23dbc4090f6d176e3608c6705d6176c64f51e5a3ca2b5c2188aeaa4871a741445241888a1cb43bf8616a47f2a041cf8a86a47b08fc05b82fea4772adc1cf8abca4730e7c58d52378e061d52919c08b23890bee19b8bc881370bec04d47b78f661edc40181df24653fbe1268325087a3fba91ac045238948ce1ee833f05614466218871f22322f0a918c32508c50bb63608f8a85d30bb41ec82e8a45f19fc39a522d8e2618e2367c47308de156a1d2d08107491b2636486ce856f101415b522b8046005405a4ed584663b52914c5f12049153e2fd80cd175a1b4c2a785210a4614b428c5227853602a404e42a7854e1d72912c5290de1488e18f831d157948862409058a43f1e1479c521d8cb21ada90dc411063a1ac4427921988aa1d72368c65d0d6d1b2e36586d10c711a9e29a85d50902156a04dc09b0d4d485e29e85c2a02717e48129012a42b08fc1c852138a5a2fa2679c83d083a070c2ec8ebd1032079c6798c90a423086c110835ea41b1ac43608d28a413070c2ec90249dcf1c0c7734a89888a2a22177c6c124120bbc7b552098d621b047b4903f1ed5481e20882b708aa1d8a902c7030ec6172438b8ae69897312c1f59180a4070a0c145806f20cd479e11f83929de71a6c1434ec3a3ce1d823ffc4350fc63b0a121c12b1de5090612182410ffd375e2168ff10fe6375c40151fb8efe412a682c5f70c2a1b1c3668d04a3ef1dfc8c051f1886a1b0417551ef887a3ff28f3c5a70ed5479621684351635473e2fc900ea39321f47f8901ea38710f481851c1886610d455051b594b6028c563416382c636da1a9c3f306a60b328ccc43d08bd465634486d4a2cf1b0451a515f9c1a36da8adc5170b0945461988390a29f17e48a6d0a500e63ff28a5c87d1fe22f0a8a3c109228716e48524e4186d6390289ec49721ff17c428d50f58082024a7dfcfbf1bbd3ea6085835c96831ae438047298bee1ca45a086149c8310b41b782df1c8136862fc90a51f523ff234fcd971b3a357c6c88da10c861a2436a866d0e3a089c34f91e6a1831a7414350bd80da05fa1c0c7f7070142b621f845ea1370c9c7f6508b864e10f47f6507d894a1a5283cc28b050641b6037912a9c1701bc705505b8d261bba825c72d16c940d62a28f76a03f178c6334cefa1e21c3240dc5fb089633ba0b4c169103516b62d68768a02738347fe4dd79bae1d9a808c167036d402e2f88be8825f1c5c0978362a00f1a1439a4fbf81a235da7d4c15d1c193bce11983629dcf088c1af4ed582560d7208cc06b00e606d208ac16b093a1612001c11900060452769c2211a013b360b38bac86e70dcc1724ec397160b9a1e4c16307913ab6358828f05653a8605981d89cdf286405e8a34847708ec38a83629c7b05748a54e0d819243fa6fbc5351b61376e2e687609baf0f74170837c9b7b3fd43b040c58196031268cc0c71a31369611c812b06c535767908e8706da3e0a696cad7017a2a1a098c5fb201d04860908131005110a6213842914f1349e143917b037533be42c807521350fe61f983e507f233ba68cc0c100513446048828a9a1b13a427784e69a134294813817e9a0b24cc49b86389a030ccc0144cd98baa3362679c121005133be8168df707fd33ae2148425150d3386213842515ad3376805822a8dfb1bf431c4cd98902140266ac4810ac133262fd844b0ef533062e4901e8d9f1b3c31c4bd18bae2f4265dc72d0a9d32b629690a8994714b42824c9f816e3ff264cc6c90ac920f620e883c992b1a743aa47278e4e1cc431c4c91883a3f9a646c5f10a4129ce21a8a72991312ac1c14c7f8386473a63ac05b23f131be25b91fa90e7193c43941f1898207c2635c4c120691e76255879c83cf003c0f34c67886a456a33bcba90ced318e31f8ca88a9719342a54c5f8a7a4702626c5352361312e20e91429893106c89e4c37899a38f2617c03f1d8500f601e8ed4984701848ca4bcf8bce2f3a5e1c43117852eee2f58bba8e5317dc3944c1f807e3bca60dc0691c19305e2e4915e9827130c8cc4c0f807a4042601c06d1b4920f62eb90ac80cf019c41e4bfd887a391240cc1c310312fbe20c81dc975b17e45d642c98cba0b225d4c47117512fa603e8c4a8eef014c3bb4bd5887a0ae2305c5ef0c152f467f391090132417a5e7c4370ed12f261268dd69787178c8454bbb8a5e14825d6c447019a07ca5d0cee70a052e5620f914c971f110c198816507661cb41ca4b8b9fe21dac3b385ad06ea200a5bcc4411cdd2dc621586c1062a40ea5b2c5fb0896185a5acc71722a12d560b2844307212d467fe87ea8e531b34394861e969301d48954b418d8e18e2570c72923692a8e2258ecc8593012c164823c93cf170c2768520870700cc320886d0cda1904899803310a6214482890cb241e163c16a438187060f5c1c049518062190c43648bb80b6357244dd05120ea2b82410ced10be219542c387058baa41f233bc65509a201f48eb88970c27175411245bd80da03fc0d6817e8a970d3411544b3890213aa17ec65b0d6d060e296851c82730db4125408f80e6060a044c4a910b500160028089011e2d545a088bb01c62d92047c08f06ca13dc00280890272) (ReplayFast.packedGroup 6 0x2ac1e48db71cf236641b68f0e85d3173420986c11bb63fe443e852901c203cc7f887e3163e1d9c174809106de35da746cefd0a22045a176c5f905da3ff46db8e2307d603641ae81ad1aed3a2e35782b115be0c5c177860f1d1614a437180f3163e365e048869d1b2d3a2e5878adf0d8225ec4bf8bc903da2c9c5e1888f11263fd43c885550dde1a4c91b4bc98d82479406482ed1792375c7908d5d1fa20dbc0b386291c9b401c7ea4dd7830a14442868fc31e4e0db41b78e8d0ece05744498e0d0f2200ac04586ef10da36725e4d12b04ca1d4a176c2ed0a223e0a177d1cf0c1d05a630782b11bae0bbc0b48bc9040229a43588201122e244c8228ebd247e44a25e4c2b10c1e375c17790451d7a2bec2ec8abd0d622a3c0b48b0f12f625fc911912917923da47268129164a471c3858f6c9c9b076c72682c9068e3ae25e4d12908622f24745852901c203cc3f580911a993a2e75e85e720761ae47458fab059213dc08b8349068e3f4c72e8129238d3eae91386bd0bb244240ed83e107ca046c8b783089d173f3c71c852d01a603643f58df11b3613c413e8fab09823f6a5e4d1290d7a0bc4062811b179214a47f287ea9793176435e80c502363f9c1f481db1d7a070c5e49077059239741a3811697933c947e7836d0a1e49547454169a08a05a4100891712261af417d80c5244e401401446bd8bb2049493642fb82be0bea0b4d223151e10dc55e85e712f625fc8228ebd15f63af4358912902d214a407080ed01e61fac0488d491b36353405780a90592032c0148d5f02360d1c6a74169849a1ac4220836920761ae435e912f244e0c241f983e5179220640b4512f85ae06149029077225e3c8283bc5d909ee473483b52058d623c94897d1eb048d44a66678f8922523e0c27b90771bbe034c71151298a5203cc3f580911aed41de2ec81c30a1e13dc2e181db020604940625045a08a08241008a18a08b29340fa8a8e85df0ac4911925f0652080453482ef14f1375e8888dd69027204c5e14dd78562488c307925f06520824203921f0bf2403c8228d531ed2484c75e8f6b0d82375a6a9c6b12476354a822ca29148648c451a460f856205042edcfe90562271488882b12446497c194820f13aa0bbc4ef42b18bb60ac43078fe907a2445a307c2b1082e10f430745dba2520ac2230c71722450ac623083d10bb611841588a6903ea179c514841917de117c561843b1552319c4478ff5182e354e75e8ab08563176c2308d530562411421d918108be2a0420c9276a08b1ac420884630616411420c845f07d641dc9188acd024e439c625835d013e481411191fca0ef3af457950458822416c918887f948607d454342b19aa61ac420884630616176c230832523ca0ac45f7887f246229e45738c1710fa22147f88791179e1c6c8228753244a1faa43fca8715ae41dc05e887e85631044158923120b5354e2ed84610872354c8c08419225e49ee540927783ea28ea8fec455056944be2308d5308320da435884630616176c192905b086a49dc8f3888f0fca218c8fe505b94f207d451a45db88c20f4421e845f0832176c230918117aa416c5798b09156244bc51d505b88c60c2c21e845f083210042ed846117aa0c9493d8a2915522b14360901f111e224c7fa87910aaa1c0c64a8abf0eaa14a482d527b856248c451a8ae9225f452c81042b18d6247945218ad70146173414782b124ed176e8e784618bb644bc18e927f0822445c20c83b524f648c4230927ca4ff104488b841908be118c21c843b061649ec918927d94f207ec4ef527b950e07ec4f745db887a176c4fd8ab124f2104418e84190f1a466419283b5159a48c457949fb878227ea93cc9e9040e28ea2edd25d0bb548c636086b1051e1ffc3ed8861230603b437645db8bb61edc1e79275063a1ac42068463064a49cc3609277051e0e843ff89bb10fa40822edd2750d6210f41da923108c649cc1858435051e49dc8f3888f0fca176a93bc2ed24263e2293ac9d5040e28a2939ca35040e277a3dbca43040e27ba158c1bf0f6e0ac40e74ea1883e3a82938c43d1cc53e1e20482a506920cfc7c3435188060d42937c66f0cea1baa936c0af03b5466e10c919b048d375e566839f15ad16b67f885ad1bad47f614791fc8e4b101c3b0453b8e4a14ec2bf41639c1a058c01450db8d16436a935c28f08121e2a3c6c4190f1949a6007801f0279499e36a8697050549961358752a44b1a4c91252639fea1d741a2c8310f160d1415951fd8d82407c3b382e705d61bb437580bb0a5247f28f3c6b108223fd48f392618b561d82909d03f0d4a484a8f3c28f082220c43c5833f1d591efe3de87bf0f161fa419591e705c9497e55e8b2915be0ca4177525d883210f492dc3cf08bd404e2fc81c3205a176440c9027202537ae1178deaa4b309341dd8b54a4af0ef41c95255820e170a929c0210036033a90ac3dd0656485417252518e5a1dea927c43f082e183a926c3a106fd492e20b832721d9421e21690869bd702c4165433986720e4a1a7c32d069d03be6f580ef01ea3522924c447019a47426f5cdeb01ce36528aec70b0b92043c3f75077982e2c5a0adc43922b9055e1de8417064e41da003c15b000e055a923c49709d1491618f831715bd48d611780b1059d484e30e86d4a06710f48195107864e10f420b9106a233))) (q (q (ReplayFast.packedGroup 6 0x5a40508181248a10643ef438d8bae313217cc03318a10bbe20c90ac820b494c2ed8638813702840c0809b014205a408283df138a0f4c17785f71512187c79c8f6f0ec6388406c8d2d1ae20dbc7058f0e85df026c0508169020a0f7c4e283d305de070c3ab872d0e563ce417c8e2101a60364696838d1baa17dc6b88085011641b478785d901520db42e18029020e39e23b1cf6f014217dc30f8d990a22145c7878f5d1ea60dbc294918e85f3026c5a4808f05f23c3c1b68e7887bf106487641058142060408283de8dfb14a47d084c31b290f7e1948fe902d10e3648980bd1285023e00c808e85f32c3c1008a8685df245c100897e820b05a40508419087e496a04dc169020a1e3404d8fe92445026e050875702d217ec2478105241211f41c68d99089642940e182f90dfa041417c83d31e7202843ab81690bf6123c3c6920908fa0e346cc844b214a2d940e182ef0136107c1ef869b207e354c7b442f98142112c183875702d217ec1c690a5229a05fc08382f88dfb439c20e836b013240b41e4409b88fa112c2478757205a0ffc3b1809a871b412c05042f9838617642e141058dfa028422585fb02d2070c3ab838d05f211f4852841f020a40b49048e0d0fc302b409281d8871b028422585fb02d21d5c1c6914d214a041415ec44b20960c1c0bf4105883e070c08280ff057a07621c6c6fd05f20282177c38d05dd1efe7df8e228dfb02840b4841923320f14357cb650832466422585fb214a0e2c8a6847d091e070c3ab82ef07fe026c15e81d9060e420a0b4c6af0ece1bf4822814101421d8c0b447b7a18635140758d688ec7112c6d0822f16ca1c8c1e985fb201e123c23e8d99089636843b187288ecf23bc104897a8ec7022c77946fd91e608244bf46af82d2493c050469f8362429200cc01f0032033a314d0250dfa170a2edc6710046033a210c5170a22138a1efc3d3193e1d5217cc2f906510bbe082833a82d305a42ed80a10eae41140e28b65091e17ec225847d201e42940ae809b08420f1c1ef82ef157a082451443dfa08a112c2fd90a502ba403c247847d1b320be41b583df041223cc4778d1887bf25fc4bd8d1886d70f1c119808b05010bbe358841101424114247847d1b3202dc35c922306520bbc5268a35148633841478cb11e723c3c1b583de85df08240518b0f05de2b7a210c421226d0cee37f833a82d3176c050843f230205a4558927b14760c743588411091e17ec23e80a30d72403c05b83cd15e6118c1928acd05df0a3c216919c82d30284177816916ca176c1e68463064a17ec807847d169210fc5b28723126624dc3148d0485df176c34f83cd08c60c9482d828f0562028421f845f07c60c2c206830705de39bc52b8a190bca10cc357887f065a053c93587bd03c91abe219872d0f7e0e540a181e485df0f34231832520b60a3c15886b1061602842e680a31682481c177870310fe1cb43a7469f8bb61ac41e68463064a0c2c050843f16ca123c2fd847d0e361ae480790a5016e050c357847d16921a14391869e8d5f1ac42068a3514860a3c216832d05de0bac2d587e50fce20c47fa87f71d5a1d8c1a4837e8d3f06fc35c86c70d5e0bbc4a289430d3d0bbe21682ee8d5f25ac4b3869f8c7218a66d0860f8d36022c11b82868bb7050488b9275014210fc2fd90a5028611f405b89fb24f2176c93982f92241176e18e8411091e1ae45b2871b051e412c3db832d085a0f7c17581bf0fce26ec3fb924c814302842ed8b290412296c7f480a10bb62ca41008aa1041e28241048a5b063e444459483291d7a2c2c2fc83d3201e48e490f45db8bb644c430745db8bb60284563831d0d62183c5f78b330b9218a434f828f232e2baa314c3d10c511a7e8d092068c532fbc59987030e16312c585460f814228240fd8aa124ba176e0508a5b03ea081c5508a09087a44fc0508a5b040e28240fa8aa1158e46d418e9111158e1ac42e6841315d6460c14787e1240e1e4c38181cf02160f440de846304fa1d52065c0cb060516b620585ac8b97444419445ad8b9641c2177c28f065a10241ef80d31f990ac60df81c1143105a651481f514d10286158816901420f4c4e242ed8b66427a0b4d111056202841ce8169041210ac203831f08a220344078ff11fea0bb41e985da85db050451a9167203e1d9c2fc8a570e36059c8b18a530796305c51d416985622b7c18b925f1fd20ac405083d302810286158816901423fa482242e98cb21c62050d11105d20c7c10482ef02d2183c1588fe9148623cc477916705da487c7b5839f0c5228ec20d822d0b5a1ad435980a124cd16b691a82cd07da3682176c2e9041205a47f49167146a0c7c30782ed0b5a14a407680f314a202446cd82c71a9116b62038b710b4e3fe2176c2e9041205a47f4860f05da14a437180f31b2e2942176c6af0d560ba410481691fd2459c47788f311da23c41778a43146a17e418f91e50542183c2d6833d083608b4176869f1ffa36dc1f583ed1daa406405583c88d3f1a7c31485111b323c846ae836f02ce393234fce8d019206147e8850d1bae3f0c895826504c61a7c4a88fdc8b5b23bc4798a43146a101c8f28a3b065a0e7c5e490d303da203452b871f0b590ba615881691fd2293456f86c1062e0bbc587897b12fe479430782e90d563a2c91a921f1ed636841f083ed05a2) (ReplayFast.packedGroup 6 0x128c2b989e6812f000c28684f10e7a2ed45d98da91042352404b8dc704ca036c6ea409789e21cf402f84a5000614646da819717661ce46f98bb5047e0db401a802b00a63b746e040358a12146434d87410e7219fc39e91d709de13b42418ffb2126006c28583f2800713c402f87390e7a3984001827704fa13bc01a8df31bca37046ea8df11b8e0d2432682ab044e1f0c8048317183500d62528003008e13bc13b827d0e7a1ce402f8e61006a3ca47878ea51e4a0d2411487c921020354708806b1d36024a01ac05f03521a6c2528003008e475c2a084f109de09dc13e82cf00be1d0439e8097006e00d42b28efb1d72391c1568e071cd606b4231844f139d025e34d84a50006011c8eb84f109de09dc13e873d0e72017c04b87a901d63db23d4c2cf06923bc476e87c906da42041d687a11ed239e4157806d012604bc8dd8209143d1e861a48ef10a1f1f24052d0811d2d025e34d84a5008e475c2a084ed09e213bc13b827d059e017c39c873d0aca3bfc77d8eb9055a03547038e0f1cd601ac049812f035a391c0ed834b039a287a001c0030e7a13c407284b71bc9000e73d873d0e72394434d805f09e212946a48ec904e235dc1a4864d006e08ac3e387c90f421ea484083ad006e13bc6cd82af0006025c10480a480072df45bf8d4d0006353c02891d70a1e120a001c549039a000a788d0b10f55381e2b5883906da1f541b3908120de001c70382050b3d3b266a480eb1ae139ee0d4805e9cc313c4135825f04ca35dc72884ef035239ec25b8e609cf735c46a48d9b006e3b741b480d51a9a366436d8d9c9cc33d4c0738de49ca3367c25b8fc49c47388c25b84c91f6d388e6ca84af1b21377e0d581a31a9d35de6af84b71dc118a63148fb709763e62666c3470692398257acf5309523d224f6c4c31f311efe0188edc8f1f12a425b8d848c53123425790368c2b3d4c6598cb51041159662e8c5b10423b821f9c5d523da3fec2dc85bf0a6e18a42b283f307da0e4430a873480bf1e3c02f87410e7a27b46bb84c9096e3e0c7be84f10f7d27b66668ccf104209dc13e826b1efa3b2479c8f11095e01a433d8f8309de13c47c48ddf04521f0c8048c231dea388c2888f8a8f1f1cf43a08ccf00be33343c78d7710423df434d87391f1a137c803804704d63c44034867b15ea39ec70289ed10520614379809304fa01ac1248f3905b2388a57ac69b00be1cf43a0878f1aee011c26f91d70e723e34036809304ee09f40d68ec9025e3ce47288463069a0c7c57a478f8e7a1d043c7873d0e82017c2788f768f7f01fc6ef87bf01d214347c150078a8215248eb80511ca13dde0798f828f1f03946ef405f8e821cf43c78d7700be03c479c405f8e7a1d047bb87391f1a1e3c6bb8c13103e1e7c019805f04ca3c447edc05b1df11e3e39e87410f1e09f479c4c2f8cf643ca3c7c73d0e82017c39c8f8d1eee3f6c34d906d1f1209dc764803f22d2205c40f90090f1e1a741358c2f1e220a8481f8f8b1c5e3bd47be80650a32401a836c73d0e8241b439e87390e823f6c7bb805f185e0aac836c2771d91017e3a087390e7a3e347bb864b1fb6129426184bb095235dc7c18f7d0a1a14647118e7b0a16017c7c5827d1e7209dc1358ec91e2200fc77a87d120a211fa825cf7d09523dda81dcf7909523dca81bcfa109523eda81acf771f5e3b5c74090351e2d401e7478e7b200e39aa81ac19706da0d241d450198e1a186474e5007807e3bc27f7d0f10455393e1a68e4e9fbb17448b94fdba06a3e327eac5d50a0d3f461f083e30a322fa41c84fc39e3a12a478b4fbf9ae612a46ba4d5b9b020d246b94d599ab212a46ad445f88be43a421f87349f5717542ad4f6b822e3f4c1a48f829e4f3c9c0d584c31eed3c9e6c28d770952065c6c885191aa93bf677084a91dad173e2e78ffa9de7003c006808d0bb53b4e19691189d1b14c485c43b386620ecc8914e8b864e105c7014e89888e17ec23e90a502ba3462737c31b08a139368888a109c7b0e7c2284815851e20546334e21886e0792704c3b51fdd32662eb91b098df00c463741e78386079a3c6c42f0f190bee1dd82fa84870f1c121411f823e38f214ec29d1931152e01d854a9beb01a48444b8b88622e2a6edc0731c11375e848851922a1365e772835c9abb10443af4d5382da476a106c5fd04190e561f08394825f0f2c09749958b22165c4ca4333823a0cca106c1f7120a08344684d458be216026a0c07b094534b634786389a0b203c2284d0187d60f841af4c51843631423eec2150fb933862b482569963105487d435382423f9a11cc41b047236941a9835c98a3087c1664c4d8a321d4250ec6ab00090cce29e833286330c64511831314390c6618c830f145d312e329865706bd21de119805106c50e162188877070927ce62589f30b262c8a625c5990b1627d21a9c41b06a51ede3db90c301da03dc6a04bc9883a3b4c1b0835f043604825b8c5d90a012d0610d8b4086670ccc7444b65842a082c5234b498bee3324225851921492d0610e8280951306cc0d88df48c231d5c198861093f7082c51f487f8256047470647e7883a070c8168d0107fd1f7e2fe89c48fbb084445a478d8bca053c0f2470f8e1e48b23b1d1830fba319a357c1e5028648522edd05d03790f7e357878c82d340dc3b040a184022a0204dc09b0616)) (q (ReplayFast.packedGroup 6 0x19bc3728c768aa31b948178d2a8a1f0fec1f8850f0aa215cc16b82ff0b6e1706374851118e116de5578fd919a515ce2b98cb918ca1ba465e85111d7e2f1a2bdc66d0cde31b22b9c75b0eae15cc2bbc6850da915ce2b985771fb2339a2bbc36f1fbe19048c78cd28ae731b40fc8c688aa31d6c3ac821b08de198c31c86850aa21b9463b84ef0acb1ba463845518aa21b94374856523a633d42778cec8acb054c2778d128aa3332c654863d0dd20fca287c50f0a4f1b7c67b450f8dbe1b9469481f919c613bc1fac6e91a150fce66184ef19790fbe6788cdb095a2daa1f3c6410c7e33920fcc641095644ca0dcc41903b103be2a2864b0e19025e85287ea806b112c8fb400d8066191c907400380be1ce439e84a50006003401a827704fa09ac78b8f291d4a3c3c7e1803f06923bc428c87c91ce242040cb8e96806b000c25287410e7a3c9c39e80030dfa1e3c0068035012e09942618d64814b1e3c4f68d90812f1cf439c805f000600343c786fd006a130c1f38d9f1ae2357c01f87a0806b3c5c6c28f9904ca14347a480db1c51003639e87390e82017c00184a5006a3ebc006827d04e21e3c7938d851dae3e64018851903f23b72006c00d1f4212947a480971c520b6405280db1b0902960d48faf04ee3b5c1a480a51f321464740850b216619d47d640a5983602943ea40979f5e12942868f990f1e09dc0358efd0692025c077809303723c440fcc36d1d0106e67a48faf08c606b4227856106c6395c2a48af681df3ebc021808b0ac20d8c8878e56812f06140d180930086395a01ac73d0e72017c00184a5098612a401a85191b223f1413b864b0a8a3bf401f8ef10f96207423f40358e7a017c00187410952130c2528097006a09dc13886fd1e4e35546c88d710a1a0db40328d4d05b209143ea90810756113c6b840978e7a1ce402f80030e82003425484c31f8a3f4c7478d9f0a1a0db4032819704fa38ec7b682d9048a00e68f987d4806b1cf402f80030952151401a8efd1d0a0d241fa40358e7a1ce402f80030e8200342a2864b098600d401f83491de20fd43e187c91d0e3554804886b0a1a09f43868df91cf2186461140358e7a1ce402f80030e82003411f8c5d1cd6316c08b8d5f06da143413e8ed11c1e3ae4285873305b20c0c3098ad2801b129429286fd0c5209dc1358ed10a32159c00684bb1f5e3b5c81a8e810ff60db4032819722f2436476e400d89763c5a001c05f0e821ce439e8003006a003407784a5095e13240fc809707ce146401c819703710f9e13b825f1ac907e6711826b1e3906e60dc826b190620820dcc4c9094a35946af8be90cee0d2443b80510a4e353c0dc85cf221d03be790826b04ca388c7ae8677009a03ba006c0350006129402f869b0e821ce439e800d1c46011c13b827d23ae15040fc83e71fa6045c7b58fb71eba0fbc1fa8e870c260fca1fac19702910fce2de836903523c421f7cfd31cba068c287854a87cf000c39e800d1c461a6c252804723ae17542a0827d04ee00d402f8739095e3f1430a8ee1069219341f987c30f924024435870d0c323a7474283ef0af60f9c7fd43ef895e3b847e283490c9a0fcc3e4908107de396c0d18e9687df129477083490c9a0fcc711804723ae15041f783e687e7089c76382ab1bca13f47e043ef8f861f24804886b0e1a186474e8c231d0a38b40f48c0287cf1294711804723ae154443c81f99a2a12bc67e400d806a000c39c873d012e00340fc8d1518b6132413b8b7c83f31cf439c8003006a025c00684a50a3200e402f867f032e07e426481171bde09c42a08f5d02920d2c72e83e7094601dc06d8e3483f300d4410873d0e72000c04b800d094a146401c805f1b2a357c6f782710a8235c40a4834b1a9e15440fc43e78aee120a0fcc8211ffe144c3708d9c82930db41d487fb0292402442140979fa634ec26488211b3d003602f873d000600d4252851900720db434d83490c9a00341f38821012e475c2a08149032e0ea20a4c7fd0ff621a4804901880733a1c61984c910423552006c73d0cfe1ce43a0869b094a00d411f822300be00340a4836d00710526237887706c634041af8dd723ae15441fa86ff0baa170c2bb87290e6900e602f8349094a146401a80030d361d0439e80391da2025c8eb916103f20fcc0a4852709060fd41f783908a4f377c0dc852713d1052629385f915022c240a481bb13d10fce6ca81970f7d07e6578859115e500e602f8349006a000c252869b0e721cf439985730aee00e4410809723ae120c8f64097805601446ef8edc807316dc68a86070a4e2bca006c2230a32088400d80130946475c399861307ce34ec619835f0692003201ac00308de129402f869b0e821ce433f873d07d21d643ad8d3d1a2e18e426484af043608749088b7f19fe31746428ed10a320d243998c35001b0db44a3400388de1a6c33f873d09e2000c2868097001a0fc41f4875907f61d6c5f1850b0c7234dc10d821d09de0b4c62e8c85061234c415782e3123d003604b80030a1a129428c84f100be1d0439c873d001a34ec6198be1032e00d433b8c8303f22df413e8071007107e61b6802d01b63b74659827118b500d661981971a7616dc2e0887700a2011c0dc8c090abe07e2006c4a50006003401a42cf8d82390201ac6770069003600184a50a12143433f800d0a16) (q (ReplayFast.packedGroup 6 0x43f433383690dfa34820aac27704ba09bc1398009193611c424d9009197e31cc3ad83fd0b7616d410d85171a3a19d416d824702aa0dbc86d8d2082ab347464d865d0db6346a047c06510720db477a8cf1048a006630a8d1c8013126c865900904e609bc12e83f107ee0024287885320a200641c8808f0cde390c0aa80651d3a3bd45e38cc51c0a145c65c41558eb216ec3ab85bf18322ee40bd8c3102aa30842c080690e6a3bd43428c2a82ab1d6c1fe85bb0b6a086c238868b21b6154432e8661183a30a40aa8c2c82f70dbc8e9824718420b6c28b8c2a811f097400c849b21963044047857b1c0a31b2047c01904ba30441398c6507ee0fc41c8826f09360024287885520de46ac2dd85bf011e1a2c64085830ada0dc46dd80911621023e0bd84710eb61d6410d85510c7231a43308c7d011e32041b886f50ada1c82047c7590eae023c39a417b88e21d6c3ac87570436199c33585510c72320463486610e6a31f4047c5670a8a065c2d0401984ba09bc139849b0012143c42990510032199c337808f0af5006612e826f04e6126c004850f10aa41bc80487590eae00640bd8e4324160da42e0864b0dff1a2c37ec57d0e69192e86590091dea482c1b4864b1c861d643ab86fd0e6a1a143b88cf68dfb159c2498bcd19ee06a428885a30c0233b2325c7590eae331434287350ace15f42498cb88b83126c8048ef504e617045e38cc50a2e154c65c45c18936402477a90cb21fa2f7c69a851708431dc467d417b8032097424d90cb02f61244636417b84ba09cc137849b0012143c4299051011e1a1c325408f84ba11c4022875b0eb216d42df821b0aa218e46348661046a31f46078beb035a03fc3b9401984ee0974137827309360024287885320a240243ad875907fa16ec2da875704360004047801908e21a2c2be851921b6154439a84d70cc20da40bd8c6922d231f20bdce43048e0b6c0bd8bcb22d22f720bdc42101ee342a00cc08f00020974137827309360024287885320a20064034817b0b820b6c67b86850aa22e9466945c181c60fa41f8845b089e06a437e417b87f60fc418086850aa2334c320920f0a82201c8b48bf719f206b43e6401984ba09cc137849b0012432c02283fb07e2086c6368063178200642e0830080331e3c63680e307d20fc422d844f0f42018c5e0806d0f52006437f817a8f53113c0318bc102de38340d488b48f1f31b407183e907e2116c227878f062e1bf23d0c3f101221fac4b88da08dfb2b6404889d8811f097413782730936002428788552102432c04780e307ee0fc41c983e90b761d5c2df845b089e1bf46368c810aca1e3c3d0809113f21c7c2bf89f48f431fac59089f10e3e059c58e478f83362fac2de86ff8ace433237ec06919f60dbc2b2c1a90755038e65c806918c9023e12e827304de126c004808f0aca038a325c6df18f5159628685650a1a192c33bc6e91979192e1b786078dd2344a071c08f04ba09bc139849b001240240718e4317be0dbc5e340e38b760fc43748c7109ae2d42047c3f707e20974139839304de126c004900907f6023c17f80e30c0e390c16d8bdb0d0e15448218bca8c0f2f0416e8c7b0d0e15448218c6881c7091c5688bc109ae038c638408f87ee0fc412e8273072609bc24d900907f6023c1238c65169a192c568408f85ae0fdc1f8825d04e60e4c2388277008a1d6c3ac821b0c0e3194047864b8b7616d404884d718e2182430081a913dd181e12e826f04e6126c00482db07ee0fc41c985bf0c0e134c84f85170b7a338c3c48c008c0f09dc12e827305ae0fdc1f8839308e201143ad87590436023e3a886610c7211c424f88711b42023a004d00907e20fdc6308c8b0cde0ec460a860710a641443258393195e0dbc87e87ab048e01846498bc50eae002464784d30a2e2c543608ca4801300040228789001245a45f8854119560d6c0d68e308c97322c303885320a2432c3ad83fd0b7616d410d8771192611c434590db0aa219743308c8f1942055465546078436181a24dc27304de097413b821b10a2126c64d8c611916181e3038caf0cde40bc655875b1fb2323c8bb884119421a142778645994a186636e8c968c0f19bc34a91770c823284647855109de325c8e985cf8dba324c3438ca48937214440b827304de097413b850f197e31cc24d8cf123a609dc12e826f04e621442878817093633c42e78aaf18e5173e13b8d2104ba31cc3ad875705ae0b6c2bb8d1c8aa31d6c3ac821b08de198c31c41558c8a055224dc27704ba09cc137875b07fa16ec2da821b08e2154466d849b1a42436c31d866102aa347a24dc27704ba09bc139855119b6119c2388c73197e1d6c3ac83f107ee086c38d867906de0e4c24d86390c7619743308d1b1a3e303c37a8bfb0b9e3474303861585b2145c5e9460798e60dbc33c807107f60fc412387d510021c842b389c30b7a145c0488c2705fe065c4eb45cf85b61a848cd449b98e60dbc1fd83f10d0e0c0468e82db15a2126c0488ad513ae15b40d18c270b7a2fea2a8c47118e632fc3ad83fb0eb20ff42dd83f10b6a0fdc10d866309a6436c31c8d2107261a1c1b783011a3a0b6c568450f8eb61d6410d850f08e2154433186390d0e1b9436f86e90b6f34a42778d0a8aa311c43ad87590436154431c86670d0e41cc2b9c6df19c5154632e86610aa2) (ReplayFast.packedGroup 6 0x1434288869080570064325802b0da21ea43dfc6d718ed1ea6368810100b646943eb91450dae30a40c9885f067a1ea43d08cde8f531b443bb82c101ca2e9a033cc7118d213bc63b402b8c960064080866b0da200ac63b8c1118f618f4371805903261efc34a885110ae432c8a280670f421ea23dfc4c509721ea61568c6c80571b44335805b21fa4024428802b185630a48bb86e3098a12e41568c208da31d6c368402b80b643f480488510fae4514335819310be0cf42668849010603948bb863b005608f416182c1174d0ab6343855105590406138800916d62d4c5a581010ee62dcc3438b63096a20fa3b9c75b0dae2dbc368c2c30da104068aa900910a200243ad8759043615445af810103f212f45b18b6708e218e432e8b6f0dae1bf62858b728c97006413880090c961bf45b58b5316962dec33783b10d1640242a88851216a2d7a37ec4710eb60ff42dd85b504361bf46398c11190201640c9868b21b615443308c6918fa1ea43d046fd80b61dcc333868b1a4230c41d881930fae40248a28851099a1bf23d0c4c51db11dce02d84710eb61d6410d85510c7218ec33087730f7e19bc02d81390d2a307461687a110a51efe3b98c2719b6347c0c980331dc51ea63cc87a1a0a2304a3b9c4cd0986336a325c01904e20fdc1f883910012192c2a8817b0ee51e3e25c84c519a51dce6a887a10ee62dac5a98ec116bd1dce3d0878f0ee51e863ac8757184e30c46108c1d0af61cd42b3849305ea07e23c7c36d03261e3c41c83b119e11e3e3ac87570faa1f5c1b3914522ae020c2b380330e6a339a3b9cc73182231b463481930c823f8a325c0091aa2006413886670c9631cc5a98c1118da12e43c787730f2d1e3e0c984b901ca020c5c6802f05822fac45b8c7d205e21443b9d0cb1c09192e33380091aa20064138864b0d0a34845bd8c3119f612e41d881930fae40248a288510dfb0394041902f176200bc69c82c1116e301a325c6670012354400c827107ee0fc41c886910c960db45a58c27184212e46d786fc8e63432c8ff464b8b7616fc2c086672416402442887d52102187413880090eb61e3c37e864b05ae0c8435b87310ee62dac5b986d716dd1cc633380090e622dac8bb8b6e8e631874333819310de1cc41d4478f8cce0024678878f205e33fc39b8cf88f1f13345b1464b8cce482c804885104e2002432586fc8ee700240c984b907520fbc19e87768e630cf4015823c8dfb2d2c61384b9205e30d439b8c2c8c97192c252885a8c9716ec1f8864b0dfa2dcc68e84b9012d1bf63ab86c10ad62c62325c56b15a9006600482890d2e0062139cce9095a2dfa00cc21b07ee0fc41c880090512195c00c875b0eb2154413986388a4f319460c8cb9107e332a139c47102f61a742dd85bf08e216241fb83f107221d5c4b1898913221c7c6658c8106da30c20bdc03916be12dc66940398952130c5b140198eb61d642dd87570cfe1cd48ea863880131d6c1fe85bb0b6a086c12e826f04e6002400c817b0072149c238868b21b6154432e84c1191e1b9466f452787ee0fc41c887590b761d5c2df85810e6a1a1425a85271925185625a8cb8807305ec00c800904e6097413b80390af6129424d84b51bde32e46368c2119f615b48858e6917ed00e612e827302f6006400484a504de16ec2df80710b06270c01c45878982131c66b403987e20fa42dd845b214a00e428686150982161a30ac3e90b6a13c45dd91090ae500e62638c25192e31c401c8cbc8b0f30746348cb7191e00e61d8836d031e00e22b9ca1120890ab62858cd682f70ab400484a502f61464238801904e609bc13b875b0eb2086c3a886610c721a1c2608573191d0ab61fd826f02f615443438009094a0114331858704e6146400c827707d2131c30a84ef09e20b441564615992e170636f8d0a855b425411e417b84de09741398009003205ec24d85510b7616fc397857e82f705ec15645658aca12c425e8cd28acb33b42558cd68a1f1ba467642ad87ee0fc41c983fb07d2126c25a8cb9192631b467d836f098e33b427784f108b633d41688b9b089e0ab4559417b893605ec2a8449b896a1304669417b894a01141fd83e90b6a16fc30e84b50982131c3988cd319da16f46f784ef09e2157c16887170479023e36f8d3680330024139826f04ba09dc65f8c731936006467880690cf6023c0bd836906de348424d86851a3a3bd43eb88051d3e16f425283fb07d216d42df84a9095e336c6818def09de13c42af82d10e2e1dda0bdc17b197d126e2a884a919b505ee6398cf10f561f548408c9b02ab113c2b2408f84ee0974639801919e209bc1398cbf184e20e41b687d52102326c7628cbe803309bc13b8c9b04ba31cc139808f003231cc65f8c2706da0fdc1f8839107f605ec28b830102a905ee6398cbf184e0db41fb83f107220fec24d408f84ee09746398273197e0024252826f07f60fc41fb85191a420e4c1b7808f02f6126e17f8155993632fc1f483f102a905ee047827704ba31cc1398cbf0012129428c8d2106de0fdc1f8839304de326c1fd83e90a2e0c040aac45b089e2b3a047c26f04ee326c12e8c7300330b6c00c400984ee00240aa808f19e105560048277093609742a98c72811f002413b849b201209cc65f825d18e609bc64d808f184e1d643ab815517a60b640308c23048a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4712006c5bb001a086c2da875b07fa08d466d846f21b633c425b823519b615443428d1d0b76003410d85b50eb60ff423790db19e2016c1228bfb005e4052122c86717a601cc07f907f013208de0728ba2846b002423a8033048a08d463a879920a211e468d8647046d11e616188b708f22fea11ac00908ea08d4122c4a50a320fba11acd1f0066304c02d8234846f00cc02d90cf046b207c3cf91f8801b016c00487590eae187432e8661046e198c11a8d1b1a3e336c019824519e20fbc33d800d24160da439a8567035641a2122ccdb1a3e016c3ad87590eae14642be84a50e6a0da4006920b048a19d416b86d51a39003601987d10fae41448a28c0f001a020c5fd8541030a38c20c3c6970436195c1a08271007200ac004875b0eb2154431c818719a600cc0bd84ad0e7a33fa256cc6d19f612368d287d7228a31d20c3c5bb07e21d5c1fb85bf091a12b42938393030e1a744c889630e3e15fc4c44187990232bc1fd83f10d3a061c1808d3505b62502293c48d095a16d42df873d0e721a742ad89870a8a34f2246c48d19ce1cf4674448d98d246943eb88050f4500e6033802b0012086c5b586570d2e15445af834100722dec39e8b7e80732d8c5a9836f0072463a1a0c75b0eb211c41a040678056006400486930512019c2468b5316be39d45b1852700c22d0c3b9851716e5149e0048e7516c619bc3ac87571fb2214480490fd24162dec1b486fe891b019c00486930512123402e879d097219b42bd84bf897201746d7448d80ce002434982890056006410d84bf18d2334c02d848d234a402442886d10996335c2858ce30dae149a368c66f0af745dc293c6d119bd123666987590eae339c246857d0d16146431d8735094a0da412544bf80121a4c1448641098a12fc82888530d2a3f7c334857b0da231ec63b850b0dc631c225fc02b097e131432087c7228a215c7ef85268f8f00ac25f852700b606943d04527982631f225fc4c50c8200cc25f866b0a2b145434a44bf8cc21314320875b0eb20ff42dd85b5043612fc238863921b6199c34a885310ae41448a291a30a4e15041ad8718897f1314320803318da3f7c42b9145097d149e6408c0700b6067c3d0448d8eb60ff42dd85b519ce334c23890da80cf00ac00486930512019c293848d0f8e1ff431e863f0da234aa3fec02d0f5306ac436448d8f52156424647c78f8e18f431f87fb975e13f469547c780560024349828900ce149c3d487c709723c623e3c5510f8e00b45c682c1116e31f4426885121961e8c640868518f61b742788c708f8f06ac3fd886d058618fc45b8c7c8f531ea45f5802f0da21fea3d4c1ab097201742a887a9232212e40178bf923a6301c34286dd18011ea60d587c709e21ea2246c4b900ba12342a886670cc61a4c00487591bde1c64274833d045a0d6c27884ef0f521fec0d5808310de1e6c16b90811b7e0ca23fdcc77035618f443647878f0e40ba3e3c4b9233d1ea6016802f17091a8636b8d2a8a4f019c0048693051200ac5a980090aa212d48e98b7b0d0a149a033c55100121a4c144806716c61a1c293c77316e5019e0048693051200ac2a886d100ce31b467a805b0c7a1b5c67b86850a4e33ea033c5510cc611bc3ad83fd0b7616d410d90db0d0e019c325cd350dae054a033c5510d0e019c6948c7b0c7a016c293c4cd1091019e23a86d70dba019c68391a509e21f5c5d39145005a12fe2668c74805700240158cb70aa2149c65c86810d0e0a2425f8cbe8a4f00ac65b85510a4e1a5c65f4527805632dc2a8800916b6319402d869309720a2433386d1198636bc8bb402b98ca00ac65c8527197e00245ad805b0f39149e0048b5b005632e42568c6504e2322c325867d0a4d192e6458c65030e149e7178cc4830f1d6c3ab86d505ae2aba015c75b0eb2086c238802b197e195c1a0402b98ca086c00c800916b6016c0158ccb08e21a4c14481870d0e12fe66286d70da2330a0c3c6410cf200245ad846700b608643ad87590eae086c31c865d0cc2330c6638f670dea214c42891af20121a841248cc502030b5c36a402b88e21d6c3ac83fd0b7616d43ab85190afa1a2c86d84a50e6a18ec34d8369049632fa00cc009003209c40158b5b18ca32fc60c805b0cde04046658187097e32dc8398857228a06543d044bf80122d6c1388cbf030e016c3ad83fd0b7616d410d846f0cc6436c65c8daf0b76086c23785b50eb60ff433190db197200245ad8271197e061c337884d198e12fc1619177198512fe2dd821b08de16d43ad83fd0cc6436c65c88b717e600bc4d54187898a12e465b8cb90d161542080c00900562d6c632805b183200641388cbf22aa1f5c804914510a204042668c63198e22dc5f9802f030d040600c8271005632fc16181010dc6330a080c01904e200ac65f8c65183245543e8905100122d6c16182c119862e4c0808527097212fc65c45278e36149c25fc2ad04631b5c6624101805a18f48f0402b803209c4004875b0eb2086c325871b020200ac6398c2700b646940c987d10fae45143e38cdb08ce00cc04183ef097e11c4681885f067a1fec3fe82310f5218e23fec6790432471411e8d1f0c76197437a8d1b235e1a842858d1c8ff7012c5d180d10f9b14345e947c784e231cc0c9871b0aa21ea43bb833d10bd1ea613882c1174603440748bd31a06) (ReplayFast.packedGroup 6 0x15ec4cd859d117e0f4c6a98d7512ca03bc4ba8bd504062432077c471095213046c4846f073e000c6c786f506de03bc6b1825f1ab10f9e101899a84e315ec237847102f62d746bc84b507ce35f425f83cf1ae615f46b3826504e235846ac80690cf6180c23c86050ace17c424a9025104613cc27a90751afe08a46a14605932a26842c6899a8c0711bc2388d790cf601a425a8d7d0e861ce404d8d830b222efc87e457d88de11c46bc84b51afa15f42f5c7430149173e2388473152515f6185846f08e235e425a8d7d097e0f3c2bd857d0b1a165c4d085f108e211cc8ee857e8afb0c2c23784711af212d46be84bf079e118c39e84790af611c4239899b1526265225fc46f08e235e425a8d7d0af6000c6c185690b9e1674106846f0afa359c23880a51af212d46be8749089e12fa2e7c47108e62a4c4d044ad8be612b22bec46f08e235e425a8d7d04e235641328d6104f635cc0d480a500061d0c6c18d5b06de3c42106c46f08e625fc45a85910b2e25e44ba800320020e34106457b88de15f425b84a908e205ec1f38b5d0af516de2608d888afb0f9c237847102f615f45b0857a8afb0f9c237847102f6226426185271f3115ee29380a48aa317ac2e1452788e6180c30285c28a1f11c42378f8f09823ec4314874300063ecc7da83490dea03ba1f3c3e708e211bc2878d79095e35ea287c4bb0952361a1f3c4c307cd12fe238846f1f7d12b62388473167d11e62ea86ce88eb11c4237869d0122139a1fac69d09c50f9e238846f099212dc7c7424786de0b6c12340ef8c9a00fc7f780ee87070164018819301050d6e20886b10b8e1d821abc347007608ac45286491f2213bc7dc435589ee3ee2161c1a3075107de0fb8b98858300fc90742ad8d16210213ace05183109b6304878484b71b5c67b42458b76438211bd169208242d20fcc75b0eae0bcc8ca405380661ea2015c02b16c61324676402b896e12bc5b340198f1e2d8c2558b5e801b131c2578cf080130064015800d04b2324c07880088033014c004800d04b2097c10d808f0cba006206dc05903261e8200cc01903f2036c3728d070a1a2f5a0fccca1192e1b5c2858ca483431b9468340538012003412c825f00a61b8c07a8c9a80a70024006825900a6197407a8ca080a7014c015800d04b2086c04786e91925023e3ad875908e234b2029c02b001a097c3ad8759043633c468d84710d1e197431c40098056003412c825f00121d6c3ac821b16d62d5c5b184710d1e18e432e86e516dd00ae004802b001a097c5b5825916ae014c0d08851219619b40478b5f208647fa0d0c1f9011e2d7a029c00d04be002401584b516d500ae015800d04b2097c00c402b801a09643ad87590cda12e4015846f0cc643bc25f917700a6068436f85b6834332842778c9680a71ba436e8ca4805712e4006825b00560e0c65b402b80ba1e740d5802b19ca003412c8c8f097219b402e849110521e7c04180e50dca00bc5cb8cdf17ea0d6c16440398eb21d5c346838f0e6900ae25c866d00ba1e1a006c02b001a09b4630800901e22d4a015c02b001200e40d08b63096a00e4004802b00a621440d08b6300d21cc20d0c039001200341368b570056014c42890091c862d0c28b803900122dcc006826d16ae1b7c0154053807200240298b5f001a09b45ab808f0055039e2638b66811f1ba43728b6700cf13bc5b7405380120034136803916ae00ac337864103f21a545b184bd0dbe1bf45b340398056014c01c84b900b6423201cc053201221443eb91450fa24144015800d04da00e403381a10aa1019e04780398072019c1f384cd1fbd019e3ac83570cc21c642a0874519d2190426291a2807311d4292803901ce1d14033403989de00e411b84cf192508de01c84cf046b1b9467a403987f60fa42da85bf1bde13c42af82d1007106860d086e90b9d068664b8ced0d0e1702047c08f0996131466b408f811e323c0c3c6e919ad023e0198ba480a700ac266805280cf023c1568cfe80a70034136802b00a603c4337805b191e00cc320806719561a54320885310ae41448a291a3181e1e842a08bf1030a013c1aa813d01fe063460a40678c821d641ab86610e32150490790411fbd014e015800d04da1d6c1fe85bb0b6a086c237866300a6019c0c390db195e318c65587451969061e033805b192646f465590f901cf198c3ac83570e32156461b8bf080cf154402d88512196019c652868723fe324a033c61909e203945c8405380b600ac77a805307ea014c0158551001a1a14073860700ce1b94631818703420b243748b9e83431ba4683418786ae1fea033c02b00b6014c6d785510d0e143a029c05b1dea00ac721855101ce019c34380530a222f32029c02b00b636bc029406789e22eaa029c05b1dea1544331846f0056003413a875b07fa16ec2da821b00a61a1486d8cf7109a1cec69940538dca016c77a8e430aa2019c343805309de054a033c4ef1a51014e631855100a6016c34887a70a2215045ee8559176e2f340d086f680730d543bb402b80120034136827516d600660788c9a801b002400c802b00ce00e40c3828918e6003469082c300a608dc122823517f508de1608236858700342da8cdb08f20b0c160850688f300cc69091a50fae451402d824517f6067c2618082848b22dc3a84235833e211442f8d1f067a)) (q (ReplayFast.packedGroup 6 0x176413788c90216083c7f3841912fd0f9e137820711910e9e22582b8871b101c4164357881a40ac60b42ef887a2742163c8d105de2472162c6310c4611bc2808503058e1ada137c0a508ea263212fc5d122e904de30587ea819f033c07280f11b9d033e6b580eb1a8d02ce288860c814b007400a84a5014a024c12f84f3014a02cc13e8e988167097c237847116d204dc05984a9096a336c29384f3003a008c1e69131071a0c9413785e917aa409406785d31c4e48ac0698de084df02cc254846f096a029409b825f09e6336c2388b69079a0e341378ecf0a4e180c898862b0c6a0d5c2c685690ad63e9473f81ad058a39541a3845f082a254a1abc25f08de11c45b48137016612a425a8cdb0a4e13cc315863512621d4c22f8419245623ac0518de084bf0e9c2c8825f0c0a0d5c2798bef09290e9e12f860506ae13cc052846f08e60e9c48b843d0bf242940d69058874f097c30284f306ae2fbc0fa88f286af0d5c464859513410d5e2c8859d1185097e238847304be35121aac43d1e45097e00a80a5094a12b427986310c5611c400e80230b9e17c40498bd5035a097c19286d5019e148a12fc4f3002a129400e80a501262f541e9825f016612d4254846f08c61cdc39e8fa31caa15241f3890c84bf0294252801d002a024c052847108de11cc82c81ad1a8908360b38580816704dc23c80b304be14bc4bf859d0419097e1ab8417016604dc12f80a504ee186413e84f706a90d5e311825f0c621ada12fc4f5074e0d5c05984a5014a09f400e801508de024c74c85070baa097c30244f5814a02cc13e83a706ae09dc23c847112560c747a78eab055e372a1abc13701661864052827d08f2129400e8015004602d404984f506ae070c20c8bef08c6116c1f885270c8d0e9e0598619014a09f41d384f3082e4392279c13708f20d5e1ab852f12fd0e9e0598277014902ce23c80a5094a11c400e801508de02cc7c88093030a0e9c13c826f04c6180c7658f131cce394c0d68e7d07620db48f5447f863a24da1d3c46f08e202cc09b8f9108e211bc79d80df1c4a11c423785110dbe3e521c6c52708c50d5e23c8015094a0074052809308de16442cb897912ea0e3410588de81670294252801d002a02cc049435588b60fb416540b388e213041aa8edb098211e4052862308e2005412e826f016608f41ab892b1d7a48ac46f80a31bc50d5e2388f4d1e3610548198b2d08e2007401180cf1c560b6418e8920816711c42608f4d1e3604dc059841720660d5c06f8e2a852f10ec14b4357803a008c0678511087640e2059c471098202cc0758de2816711e423884c107a63dec052846f08e602cc1ab8e5920b2151c4ba435791be11c40d68e8316da082c1b6890512fe43ac4af435588e213041e98f7b19e211bc5b4813708f20294327803f06ae3c6c1318f4d09e60e9c6f183550542044c3e5881d016613d423f8b6d204a165c48285ef12fd0d562388355125513ce23884c1014a0f4c7bd83571e3604dc1318f4d08de2da4279850f06ab0aac1aa450f84c600fc3278471098233c408987cb103a118c293850f126e165c23f450f8c5600743ba8e8b20cd13ce23880a51bc60e9e238826301d63d321abc03f0c9e11e4052847106ae1f243e59081103a11fc0c284c10a8e0eac72c836d035a3a0a1abc03f0c9e11c426081370c62044c1ab8ef104560a8472c8fbb067a0e9c6f18229243a3ee21d3c623002a18d4011857d016904de23881370bd612a426084bb1f6104de05283a7095212ec13b813704fe11bc238850f20750e9e1d380a504fa11bc2388f3b01ee3e3a1d3c3a708e211bc31443a788de12bc23880a50e9240ec23c874304ee09ac39e8f9d026e3c547cf834900d20e9a23cc6070cae12bc27984790bd611bc23880a50e9240ec13e844f1e7911e6303846f08e211e45b484f30cae12d466d864888f30054252801d014a024c0c2865709e6181c226846f04fa186413b826b0e861cf45c3865d196e149c23c465d889e3c0c7548f451e8e0dbc1a48f108caf181c279846f08e2334466986570c93149c22684730c91195e23784f308e2029430385eb04fa3cec3a4844f1ee113ce27984bb098212a4303844d014a11c4237847304fa2da46788fb10a4e19263c285f7095a41ec3024647a4521812279c4a9098212ec22680a508e22e1c32384f31f6209fc7bc44f3802a129400e80a5012612a430384f307a6180a279c0a508e209fc65c84f28c8f113430384a9098212ec5c384710c8e113c7a68c9309e7149c2794647889e3d2a30cc27f0149181e052860704fe11bc30c4607814a11c42378607089e2bd413e86198c3212a425a8fa68c3311c42378f9909823ef2303c47108de412a162c46f08e60b12301c46f0c0612a425a8f748c0711c42378f7b09823dc22f5c47108de17ac7c884c71f1d17ae25a84af1f350e9e87e836f215e0e9a2bec1290e3115ee2d88fe6826f11c42378881022d03be013801508de11cc09b813c814b11bc23880ef097e15ec05284f380061d0c23cc5cf08f112fe25b84cd09863e42138c4a9096a35f209bc55b0bae04da077c47108de03bc13884a9098217ac6c44495841623aa12fc47108e617c412f40ef8af603bc23cc4790c0903be2388271095213046c48d8d08de11cc077855b0b62097e001857e81df11c413884a90a8a) (ReplayFast.packedGroup 6 0x2544691400b802a015400d8ccf0eb60ff42dd85b5190a002c69f814d19fe01ec86d8c350d361d5432f836d1a4631ac674414d801634fc6428ccf0eb61d5c33d814d0fae306c74e82d7186a01cc5f182e30aee34da0a6cccf001231740aa8b7f01734514637400b990a0154667815521fa1f5c402800b00f602e467f400b999e05545bf8c8500aa43f43eb880506de02e467f84a1001502e63d18b7e801730d4642805500123174018821707f616ec1f8807717c607cc06e8d170a1634dc18482e3127629bc56a814d0172002a0aacccf07f616ec1f883f70b7e0a8c65a815500d601bc038806d17c60bfc6428cff186a0e4416c836d0ab634fc2c4856f15a905560aa8c85055a1d4c123821d08ba023a156c155190a15f40018155190a15f4123821d0eb6348c2608ce9055a1d522bec3f10b76025c10e8247011e14643a9845d8ca61d3a123c015043a002462e8ccf054632d41f483f108ba1d6c1fd87590b7616fc67f82470a4e15f42bf868d071e18e413587550cb2197c6918d31059a33a41558873156a0e7c55c457d99fe091c293803924c9149e2dd83f1012d091e00a821d0eb61d6425a84a91a4633a434186550c71055666782a302aa30d41238cff1072216c3e890750af9091e00a8c35199e0db41f883f7047e0e443ad8759048e1a2c29380030d36258431c4527847e00241414247847e00242dd85bf0b06225c1414155847e333c1518cb507d20fc422e83f7048e1f5440081550a3234fc1c9867906de1d4c00a875b0eb2225c34085670e421bd469e86530c72113c4ae4155999e0a8c65a82470fae20143ea90810fa241d411f83e907e211741fd8cff0a4e055469b830105b615f42278ad88afb002462e84af0952345c67484f109de2ed41148d308ab70024568800320f1149e11f8ccf001231742dd83f107ee16fc69f83930afe0dbc2de8c0b068e0b0a0aac0690cf632d4237836902a911be34287590eae1cd42b38493096a000c69142478eb61d5c1238cff00d2306c77a90fd05ae34dc2bb8d3e848f146469f8679048e308c69b851717c50a8e151846f04fa348c25a84c119fe148e674850f8a1613bc27acd370dae34c2237c46f09ea09f469144f5999e002462e86430cde1a54429885120ea402485b83b1181630d4279c04300da11ce0d6809287df214c7ef42a3999e0a8c13e8d230ea60fbc237c26319090fbe0048c5d0c8619bc34a885310a241d480490b70762302c61a80ff00da14640d68df519fd0a8e68b827d098e348a106c5b50a0d0296081902707c23f9a00ec9f3164a2c9c2c789f6802b097c00a821507de029400e846f08e6097c00a8c99054625d4106858b12f10fbe05288df04160fba0fbc31f0de102960fb801d803a097c00a8fe9014912b618b8435223907de00e841708fe12b412f81f6895b3fa400e4495882e11fe193903288f3177c633447188760c8c81c43e7882e2cb2052c21107cd008e1928026803b008c12f8015003a0292163c4351029008e318862308de0b1c0118471224d11d620c8e02814b029400a85250a5a24bc4c885df0d6229cc3f591111281117e69882ab19690a961fd82a487df097c00a43e78416227a0b4c16922d90b1e35b8500854b0024166401980320fba137c00907f60fa419182cc804718ac31880230daa097c00a9111054a09bc15182c588322cb2151c215054507de0fb8014854b008c12f80150c6218ac36a911103ef082c10188d0804f106422d402384be005400ec027003a07dc15285fb08960b143bf8022858b07dc3ee42bd877a46e2152c1f704df080c10888a283ef09bc10a81f701de0a8e101890484df112c052847504dd03be21f80ee83ef1d942fe81f70efe0f44101820b058d09be137820b042a239476f897084df1dfc10a897081df1dfc76f4023857a429200ac26f12fe005447980ef17de266c31886230c6a413c75e8fe9013e256c38c893708fe1adc38586b124363d94147802281df0a8c152826f12fe0054479841901de3a8a152c26f12fe0a94151801511e6106431186350e061c642eb9109013e0c9c1928937128a0a3c90d42a58546256c464826f12fe0054479841908de11cc0ad896b065a0e84152915d1336175c2ad42a584de25fc89088c90546256c137897f002a23cc20c815b12d60e842388027003a1dfc39b87451352116c769843d134205e42c242a384de25fc00a88f3107a266c2e483c511921064151877f135207ec48b843d08b60c2c7f485d9126e0b1420886b10a4a3fe4360845e854709bc4bf801511e6106417781fb122d059622181651dd909be137820f1191083623884730bea0832011c325128900562e68015128a008c4ad840b07ce11bc04d877f1352081c0fa88c9122e2f544d0901f111e1ed47fa81cf0ec2305c04f86ab1faa266a00ac01513520a7e3bf809a802b026c011895b081606fc1f386310c460054192829f12d60cb421883cf0eea1adc49b823d0b9a4084358887d110e200c3c981cf054a0a8c758429f864a10ec3118015076a093422d877507c608f41c9873d0505008e20a81cb037e18c4011820703ea232448b8b2d038a10f48198bd5128a0c2c19389a1126e48ac14f840f01460a3c23c87570c220ffc4b5832b0d6210b47e644798c5618c44a289a90daa1b0421a85e3175636ac40a445fa22225121f3c3e711e6))) (q (q (ReplayFast.packedGroup 6 0x214483a90090a9645545f88c1501fe06bc10b806d077a37d40bc8c930a2e3ff210bc8512012214c83a8c9b001230f43218c61166e2d5c01888bb01ba20dc23d822a841b104482641f38012190c31f8c5683673f7c34a866b1901039e26680e6830f00f408081f303f216ec1f88c9b192e061c0d98b50830f16ec1f885171b32061c1c3809683e700f408081f30c8a326a0f9c1a1001506ce26581a584ce2d5a0d0c5bb0b6a1d5c22c826c830f326c64b84b1192505362638c70807b040401e814d030e340c3738d1a830f053437481a082ab01f434781a4829b0c2c07a875b05f903d600483fb07d20b2c27e82a4807b04040aa8d0319b6053401e80f516d500f61fd830b07d2002416582a1189e193c01f826718e6431c3e187cb103a07cc678818703662fec25d803c83e7129c2a9418780823bba0a6c10102aa336c68184bb020205540a68d030eae1fac3708d1d2222484a0aac14d0616002c37485c119ae002408b875b02aa2d9c2628187054248746878c1f20a2214c631873f1a25061e26280090ce6045a0aac1f307e2061c0aa862523a240fc28b82a10aca19ca0f9c5b50a0505560f983fb07e2061c0aa801500820fdc2df80991512024a0f9c071048906961de906683270c2c0048284830f01043ad85bb07e21d5c36a86870a3a01ac049869f2281055613382fe829b04040a6818719b50536080800b029a1b943738d02829b341c68d84bd0e8a005468d80090eb61d643328d2b029a199c3378639043a31da0a6c00918a600fc11b41018e92002a012c1a716a5002e0a68d23004a33fc0058101096e0552080c14d1a46009467f800b02021d042b48d3e82030534691802519fe002c0808d37032620a43798269190a01a477a827b1969064e6178269190904060a68d23004a33fc005867d0eb61d5c1348c850cf601a461788290de60404124414d804a33fc0048c5d0c8612d40a68ce11a7d05360a68d37004a33fc00584b50cda002462e86430e761a5469e885310a241d4865854b1c0a1ebc6058c3517c606bc07f838b00e637d40bf8c850ace099c16a8b7e829b009467f84b50cda002c3ac8757029a321434481930712099c39d873516fe34f42b382d505ea21320c9c0150eb21d6c0128cff029a32148778689043a12d4349800b073a16ec2df8d3f0afe15a43a587150e061c3c32f8aff165633a42a185470fde0cb41de8b10829b12d40048c5d0c8601a40a6910d1a7d0536034800918ba12d433686431fbe092c4288369219611ba03dc50d16a100960a68d3f0b760fc41fb85bf004a33a403d8c350b0615b45f48c8507360de458884c10986348c7688b7e80f70094674814d1a7e002c0c98d2300f6130c0aac27f16fd01ee00a807b029a34fc01281931a461a043ad87590d36055431c419380123174674864f007e002c3ac866b098208dc3c490b51a7a302c429835901fe06bc828889b058201242a082e9041900960a680250d1e1a04691819300f606940a680250d1e1a040c98c85048e07cc5bf41a5801613340d28b7e832734fc6918c85186a15b41bc8875042e1d2a012c14d1a7e002462e85bb0b7e00946918643032632a4428900904a230d42c1915517d23212128c14d1a7e0094691800918ba190c0c98ca910a641d400581f316fe00c441b8247190a087404782610cb6117a123c00918ba34fc6918643195200c442b91451fb507ce03d800b034b011c0cfc1b10125064e0128d23098e143c68b4025802a0534005875b0eb216ec2df86550ce218e4251801322c2160c8eb8155004a16d43a38ffb035e064c1de81788327064c2ce827b079e32d4924897b062a250a0c9c27b079e32d492488b1062a22a20aac025001609ec65a83d3077a0f3c0bc896d24920c5449f414d80160e740a6805f1a45053605c84c70982148c68b40b98a32149a005c00918ba333c0aa8b7f001602e40d28d230c86064c0a68cff0a3230d42668059070604e48a28c8510ae44ac34a828b0cd20bcc69b414d8012053462e4193801231740d28d230c8602e40058ccf02aa2dfc69f866b048e07cc67f84b912a244cc0c28193033e214461a8c0b219603fc86e82d4848f06940048155050d085e7728c0a83e706943a68d2301720554004821d011e122c32c828b05e613d20d2c1a50e9e00540d28d3f02aa2dfc66781ab00123174018875b0eb2194c0f9863906821a0c67f8c79190907ce0d28d3f02aa2dfc66781ab0172002462e821d190a0dbc42f8961068e130c6058ee519d1069600a8ccf001231743ad875907d20fdc33f869b0e72000c31c8d3d06be0d244a640b983e602e40d28cff17d20fc41fb82f70a321d4a0f9c0b9043a069467f808f199e002462e815516fe00c432986551a7a33a477887cb103a304a0d2c015017208740aa8ccf001231743ad83fb0eb20fa41fb81a51a461a0c31c86530caa194462582651a7a09cc6988cb5059a0d241558aac834b002462e815516fe333c0a6c1a512a102e61b48ccf001231740aa8b7f07e20fdc64283930722146405c400b999e002462e815516fe0fc41fb800b06d20534642839100f602e667f87ab01721f5a0a6c2510017333c0aa8b7f0eb61d642dd85bf001601f403c8cff186a064c0a68d3f0b120dc42b78b1104aa09cc25c86710caa348a0a6c07d19fe2dfc0048c5d0eb61d6434686710d36) (ReplayFast.packedGroup 6 0xa1c2dd83f10032025c5b58179032613246814019843a2dac03c80190a32023c06a84c30201035665f80d50203336c32f875081ab00540048c4f0b760fc40f180d4803301e410e8009189e2dac0188cbf19e201740bc8019030a020c3cc879720ea432c7788d1f0e6e462c6904019997e05e45b58101003105e667884b716d504060048c4f197e0fa41fb81011dca0d7c68f834903562792080c009189e32fc1f483f706ba062c5fd4019802a2dac678805d0012313c2dd83f119b6006417c80d597f603fc0728ba300920226014803d81322d42006c025001a00f41318009189e32fc63990c50022010c0238bfb19b60d1c45287c30f9240248659081011242f406a8d2106de0b0a06ac5670a3233c42548c2e811331cc1f883f706d20e4c3d5851919e100f60048c4f004a32fc00583e907ee309c01e833d06be0d747728cdb04c6193c01f8c7300ca08ac3e1900921fa1cdc690403d984e00340048c4f004a32fc01e8349068e347c5fd8ee50086336c1318c73012601c40448cf0807b00340128263184e32fc1f883f7072231cc1b6818f13c10036012803d1a0600246278cbf07d216ec1f885b507ee03540d6835d17f618241a386011602003428c8d2104c631cc1c9836f15e50356012803d0b760fc404b85291a0500f60048c4f197e0fa41fb803d0a16347408080d506be0d7477281ad04c6336c6138c730c9e00fc33a8cdd1d3904062858d1d0012313c65f875b06920d1c68f8bfb1dca06b466d8263184e31cc33a8e9d0fa241d408982a1243a1ac468d40d587d216d43ab85bf020206b45fd8fe701aa336c2ae854714722c1c0fa86c114fe44445654101830a32fc2dd83f107ee309c8528263072231cc1b686751d3a29ec3ea8201074900f66788009189e32fc1f485b507ee16fc01e81ad06ba2fec7f3834701aa336c2ae84a90a8e2bf206acbfb0012313c1fd83e909de346c2788ba305a607341578a1e807b33c40048c4f197e0fa42dd83f107ee16fc6138581036e025c2b584a904c6336c1c88c731dca0db41af8d1f06922bc2012c00b020200f4012819f16d6035413c8cf1033e2dac64d817907a601ac0048c4f21ea024c1338ba3008e31cc1548cdb00d2044c3e190091dea144468e41799936037c5e940d5807a0094080800b033e2dac13c8025020200f4005819f16d614345e98179193603545d1419f8eae03c464d84590f0a1cfc2fe8d21034e0554678819381b21f320aac05d096e11da012c025007a05540c9850d00cd064e28581878dbe1b9469484c109de338a0bcc07107a643d20aac025007a055424d84ef096a08d20aac02502aa040400587450e7e07cc0d98851219605e42108c8082f3064c00481b310a6214483a900902f2311c6368ef71c8645545cd8bcd18420104035819e82f3432c0048569231630bc02a83d3187243d477b8b8c82ab0094185803d0016002439f826702aa061c5a78b7b16c6190c3358179226621442b490cb219905561fd83f120d605520c3c0f1004905e625a8b6280cf16ec1f88b50804b00f4005802500ce31840d2873f02f232bc1fd85bb07e216fc2668ca910a2432c3d18c9317d2160c83583870915019e0bc866f00ce1a5442890cb0b760fc45a887710a1a324a033c4b50982324c647850b09de329436b8ca0804b002c01e818702f211643a280250342133413c84b509822d8c5af850b16e61b5c03341a18cde16ec1f8869510a6214483a900903422d4404b807304f22ddc2a58b4701fe06bc6fa850d16c5068601888bb106e0b5c8424025801600f40c38025099a098413c8b52804b16ec1f88b5104c209e45a9802512a21434636418780121d5c61e84590f0a1cfc2fe81a104c2061c61c41a18012133413c8b4e830f002462c85bb07e22d4413c8b4f034e016c23b850d188d00f60058217007a05e63a281f2807b091c005803d030e04040bc81a1042e094412a805b073a00241068fdf10a6214442b90752012451445d842d0e7e316459e8031045620dc041832d24d61fd40ca837e841b085c005803d030e04040bc81a104aa0fbc122826d042e002c01e8187020205e412a866f043241d410691ae848b002c0c3810103420914004828508b225bc1e9820f117109b6005803d030e04040bc81a1042e091c128825506ea0ddc337839d0eae1bd438e869510a21d141e79009167634cc59088bb05c2101c86b8450841b002c01e8187020205e40d08217048e094412a837506ee09141ce80090eae083414284591642101c228880d101e3fd41368ac106422b9414a86bb1672200a136c2910d5a4984401420d8cde002434a8851201222ec36182951a16315459c8031045620dc06e820c84ab31c436e8c7a84a3091c10b81a10016040401e818702f200241288c5518f6190c02d824a84a3091c10b81a100160024136805b04aa094439f8c5884db085c0c386dd18e10956334800900b6482c804885118c609443a28c5684a3190c1254247848a085c0058101007a061c0bc8b670dba2dca122c2170016040401e818702f209e43224217807a040464d82170202068468185bb0b6a182430081a722a50686080803d0342326c68184c9042f09e45b541a1807a068413c80e68343131c64b41798342326c64b84c70342325c64d8009187a190c630866f0d7216ec1f887450e7e1a546558caf10a6)) (q (ReplayFast.packedGroup 6 0x1a3c266800907ee1a4c1fd83f10dae2dbc02d802b808e098c835802b2405018632f865919bd00ae5ba8092800f0034349802500120a1c0068693004a0024141800d004a002c3ab802b00c2190c00384f30e6e01946408c6517d619ac85b81a320ea399c429844d0d2a1e14297814c80cb001c279873700c219bc0328ccb01c6011c32f90c523ae061403784c70c2a32f41f9850b046101be2a086430b760fc47ef8b5110aa41bc2d285a10c0215a465e850d197101961fb83f1000e13cc39b839300c2019403780d5008e431409c84c7096a2fe45fb84ef0a162ffc36b8c00827300541f889611b421faa06ac66f17ea13048218c6a80df0dbc39b8c0680cb19bc32190b703460d1c3c487c920ea420442983a91fbe0dbc26384b50e6e33ec6898ce709de142c325400787e201842dd800718ca30440cb806517d63b940378c6880cb42dc1a387c921020ea439b80d4800f01840038c1900ca2fcc39b813b1995038e5f98789196d01962dd83f11dca01bc65b40078b760fc4003806517ca3b9460e806f8982025a032d0b703460d1c3e4908107521cdc1b78c30800f190c3ab819706da01941d88c6b02721f443ea84c720ea0d9c84090b7075611343c28737000e3b942978bf8800f339c2b68201000d01860048c390cde31042dd85b50eae16fc0718c0d09e62f9c0d1878918861cdc62c836f00de1f543d5920b188a01845de851718aa1b5c62984fd09de2e24076811680df420403783aa81c719bc004836d00ca31ac6218ee517ce442c39b856d18b100ae0068025001216ec2da85bf03e600ac6208c3901c603d42798c0d06da019463581391886131c25a8117188a142c2778c550dae314a071c009188230e40718c0d032e0db48c240e38012315c1fb83e906be1a4c2dd85b50b7e13cc2af8be70a922bf425a87510a323112015c025001a1a4c01584f301ea038c3a88519029231f42a48bea81c716d42df83f709e6157c07a800907d20d7c3498afd189a038a0a4c00d0cde009401581f300120fdc1f4835f0eae038c7ef8b0310a6214483a90090456089c01b84110d620004124824b23060a3c3608b8b0fb5038e00483f707d20d7c1fd85b50b7e126c26384b5008e33b467c90c509de06b467a855f17ee13c42a48b9b05a63762037c44d04be1e12015c025001a002c01583f10b76025c03785250a1613040718cc5196e1b5c1f940e381c631ec63484ef0f7d038e0718c2b183a13bc36b8c2881c719bc0cb836d1d3a1f5484083a9031e0d2427786a11a6501be038875b0b6a1d5c03786870daa270c19290530f0901be03886930eb61d642dd83f10b6a1d5c85286090f0a1d443458399191a0c948a08ba10209016e2638d068057009400685bb07e2025c2dd85bf0b020fc41fb839100120fa41af8615005612d40d48cf918da30840a4836d0b1a2bc2015c4b500610036006817904fa00aa018ccf9069232e2015c00d001605e4012802b04ca00c43a18b7680632d4c0048b4f16b61d6c3ac83e907e20fdc381834906be00c439e8b7a8063005438d836f0726251c037402b801a05e4005802504ca0024015805b02f600c462b405b801230e462083fb07e20fdc26484c3096e045c6218c470a1a142c32a873d06822ef41848c5507263164171836f127100c60048c3900b631042dd85b50b7e408c6218655006231148e9873d18b100c60048c3918820fc41fb873d06820e4c62c836f12c100ae0068179001600941328031005605ec39e819f01c6332c0c98c8081c700c4071873d033e00241fb83e906be062c0d5819b0692217a0cfccc718fa123469c419b98fa0d2482a894d18d219541a0418b8062331c632805b03161e6477c418b8c9a1d6c83a90c7054247a43588cc281c700c40c58cb918ca038c0d39190831700c40c58cf918da064e77887c518e9062e018805d18de1e643cb907521963bc48c5873d1a7105ee0068743001500ae0c5817b005613c425b80e51735062e006817900160094340874304ca1d6c3ac83f10b6a0fdc2df873d0d36495c1a086710026225c2b3818b23ae157c1a0801323ae00241fb83e90e860d7c2648193197a13c40728b92832706ac0c98c7109e203945c6419387d216d40c98d0f1a7213c4297836f2212259c10588d8832700c41a48ef111561f24094908111ae08241d6418b8316130c6728ce7109631a20c7ccb7069233920c5ccb709862d6a0bcc00b004a0fc41f4845b0b7616d43ab87850a5e1822080c009191630f41a48caa81eb002407a8c4118ae0d2c5f340f5a1c60d241a68bf281ab0dc4640406f8d2e478a00cc00918b20d1c603400d804a002c006801901aa01bc00a8bfb00120fdc1f4835d028a326c65f85bb07e216d422d8fe7089e066c51b89e3039a022c5d180df03ea2f4c53e809907924292037c0d5003200241418c4f197e326c1f485bb07e2010c22d806f035a025c08080f50556346c27e8cdb097613dc68140f59936113c08081850012313c0bc80f519b634bc08941798b6a2aac06f901b220a2f4a080cc9b01d62e8a037c04300de024a06ac009189e32fc00c828300de0d1c5fd80d519b604041a48d1f0b7616fc0bc81ad095233c45f487370b0505e60048c4f068e477c5fd4101808616ec1f88473012d03560048c4f06920d1c68f8ee517f50066004828a801b0024012800b001a) (q (ReplayFast.packedGroup 6 0x179c11ac32d081a0b1a067c3cf019e0fa422d40f787820512075c20b0469033e1e7845b0832033c23188d30f06082c49940cf8d62001481684190026008405a841504be03ac5ce80cf01ee0f3c0a240f784363ac413f8f3108c61d0c7b2834911ae082c4ab40eb800a40b420c825f0026008405a86330c4a1adc06f80f701d637a46d38511043a03ac6e1821f060237b416d894304162352124c21f0442105c6288a1d07fd091e1e78c94845308a448082091199091611a81f5046f1ac447b42358d62234a118c425084e24e2114c20103ea236a113c16d2319085e00980211d4602d2106c6b1124507e604890c083e7022c117828083c709c46bc41838be2125c0c1418f8b921f3a0c5c77d0bda1cac0c591730c1a16cc0c741b38bf6112c23e902700c106be18690d2834b10ec1928fec804710ec01141a18bf2067e7fe914d00a5008e1e78022833714f40b88582832f125c6a24193879606da0c7c50b0afd062e2f9861e830f1b34363800c82f70dc41b68f0c811b39dc1b78e6c810f0234043800a82f30264024801482c73ff41f09108829b1be484b871882931cb484c413b890a02bc28141398a5e1eb200ac0151c6d048600a8e888227005477940f5802a0d4a071c0151791036e00a887e81ab00542ed40c5802a1f9a05cc0150241025e00a8162812700541e4408f802a457a044c0150d9501ee00a86c880df00546794067802a1ca2032c0151b41018e00a80c480c30054706405b802a346202ac01507f1014e00a8bd0807b0054570403b802a2e5201cc0150e4d00c600a91ca8057005482e4029802a417a012c0151bb5006600a8298801b005431c400b802a00a2003d01713e2081c52340018016001c10e800d0d260094000808f0cbe1d44000802b0171000600a800b0056001c10e800d0d260094004875b0eb216ec2da85bf00023114336801900620cf401c868d0c72210431d80f52266014442890cb1c0a0b542498c0d169e0154031917b071e03fc0d68bbd1a32419201cc5bf001216ec2da8c45003231043ac87510cbe3b9438c8be70a82068c27f85a08063001c00085bf001216ec2da8c4500320094006800b00561a4c1f483f700621c6c2bf8aff1b2e1d42018c015000e00042df80090b7616d46228019001a00ac10e875b0eb2316434686390c76095a00cc0090ace15a42b58c5900723032000c015004a0034003800b00560874004875b0eb20fa42dd875707ee16fc32180010cbe3b9431c835d0cce1a3434a857f10a641d400c8b0315fe08ac129803b15da1c7c6034019802a00343218025000e00ac3ac875b043a002c000865f0c723b94346801919c232e41a38bf6803300646654001802a0034012800700160874349875b0eb2000432d86390d1a1d42000c025001a190c003802b0d2600c46618cf51a5619b4899834910a6214483a90cb0ea208ac70280011852124c2b3803880630054012800d0c86001c005802b043a16ec1f8803d006203d4336913300a2214c428885720ea432c8a282291c0a014c5c98c1900f203fc0444053869231bc6168b7700f211ca01ec00907ee0fa4012835f001a190c003802b0d62089c5569075054a214c0fc913304b5002e00a802b000e08740068025001616ec1f8805b00a6190c0308cb719a619b4899885310a2215c83a90cb228a42dc7028c6f17ea30745af804300f203fc1318029191e3bdc01e8b9680c3019465c866d0c863224899878916b6214c4288bf300c2432c13a40658c864154032807b191233e4033806e80f7190c5b1913310a6019e8288c1e80cb4154321806719f20194037c85319521cdc67d406583c601945fb406783c64154321875910e644cc19e885320a20b042a08065180a1c641318659012501962dd83f1012e018607f81ad0086226a029c0090b7616d42df8c43188a19040048c4100c230f40298263169d01863368641001231041f483f1061644cc644878910a22d3c5f390cb1c0a116c60681a9089e06b44f8405b8056001c006800900b6310c0308c3d0dbe1ba462a850b022d0186004821d011e098c5a78033001207e462a86690dae08dc629865918ad016e003821d011e00ac00680250b760fc402d826300c207e40328ce30dba01ec66b40658c7600fc82a806502261f2c83a914510a642d4654866916e634d406d85191855019631d80650cb234cc334851480cb019c28686b11a521b746834061996e00fc0fc8cc50cd21b5c11b8cc30cb2331a02dc007001a00943ad875700b6322c03086df232a3312030cc8b07f60fc4835867680b70034349802500120a2c0068007043a023c31d8be90d1e00ac349802500160194030803f00b608ac83a8853216a19a406a871500dd03566558d330dd2142c687405b801a00ac0128007043a023c349806500c22fa4347800b0b760fc419e805b00df078c32c80150eb616ec2df87370e1e160c0378093008638c2049cbff0dca2fc2037c5bf20021faa030cce5191e1b9403040658b760fc4381805b8ea2146404b402b800e003401585870936142c26684c116be098c0c38c8e805700940068007096a131c0158ced09de33d412d81f90dca324a015c4c7099a0874349808f0cb6019402d802b01ce098c3728c96805701f45f4868f00120fdc1fd83f10a1600ac5b9405b9a52142c02d4065843a023c32d807d17d2) (ReplayFast.packedGroup 6 0x182014c0290f6109ce3c2809a8297178c218871f029608341d0832d0ff1095e20c843d000503ae20c843d01d5008621e80211505095615583de848b1e0c2e8860a844b11f428b8b488393089429a81c9038e08dc0b584a1227508de015800b09121572118c733030d08a622580648443179c2d7421f8236025a10ec46d08d6178c8538bc28437174c20f86a9020a3f9a10bc7610d563362106c46d08d21c7c2b841b38ba2418a0d0c5f52275067e1568a0e830f175c0e18535213e0004112417b88d611b43e741798dde21948b6412f880a39ba052c5f90bb2018405283f107d2429400a8fe6814b070c05285c2824321844318ff11fea3b0a089ccef0455000e00181a0820b000c0bc40878006021a07bc003030d03d600181b281d7000c0cf40158006005206dc003024103560018112819f000c07a40c58006036a05fc00301a902e600180b8812f000c04b40938006024a047c003011d0226001808880f7000c03d406f800601ba033c00300cd0196001806480c7000c03140618006018202dc00300b5014e0018052807b000c01e4039800600e2018c003006100ae001802a8053000c014403b800600ea012c003004902d60018840801b000c006400b8006002a01fc1d903b60f84010c5b12149006e3a38eb480271cac66440038026000c01f4013807e03ac0978fe9017e249c888893d051e104407b80b50c661894009821f003600840bd87570896033c062810512ba252435b832d0d620d6c64e90d482f702fc888893d051e03dc4c085df02f61ac4106417b8bf2260449e8ffd016e05ec0a2c4351b5903de05f8229054203da097c03f04be02fc4bd8003816a3fa400140eb807e03ac05fc0b51fd202fa01fc03f025e0f3c01f812f016a02fc20b846308b610f43c18254825f284c139410584620512071c28f23e102d60718fe9016a097c12b40eb84be04ba071c0b50652097c888812e816b18cc312821708ae106420b86b7016a0414071847d091e144412f809b0a5603ac7e740e3882e106412f809b0c6618b436a86250d6e03ac7f0820b01c5041688880b5842e105c20c8457064a189431986b70026008405a862d0c6e04141228e3901a637c210bc6330c5a189416182d5064a08dc110902d0daa000419386b7042e23e448c920d11ed085e2dd85b5214a0874009801b04360084651852d016a085c89e851b16e2134c2688287076a420a11bc6330c4a08dc1b283270d6d08de0e2823705ab0c940f082c30c6618b43128637020a0b5405e820305b60b743c08be104410b76319862d0daa02f40fa82dd205a070c0718bd885bb16d4746800085b702f431b86250c6607843168105125a088481686d5134a1b045ed42d585aa080c4a142d585aa18cc31687810daa07d446a81c3205a16ec00085310a410b56101825f01350b0e229843f087a10ec161809b040614ac48c88f9035a08de19382368587114c8b040cb849e032a022c289008a0a0a160c57b21490abe3098be8831314dc83d40fd81fa0dc40c48158855b305c50a413b8bb204ea155c41505dd09c625b827085530e84769427b862209ea113c3bf044d066e2fa819a854b179c710405587da0152151c00918790a66204834484830abc7c342198432090214bd14d1a110a161eb921484ff0c448f34239825608e207ac41d01e909f61788e0084f71044756427587961182137c3c71da901561fd805484db14d40cb4249887e1dfc1834229862e09b41858fe904ea08a412488d5040e07d4454903311f108a6114826e84eb3fa420b826f06163fa4114d249045109be01f893c8443087c1108757087e0ffa124c2d7043a087c10d84710492105c14b826f00020b2c25284fd0a2e087410d8275155e30e43398c6884eb311c3398cd284db0c2c05f826c84e7097c4bd426d8006249a106c52b088e112c1064265873e0cb41a842578ece0854509425584aa2382124c43b0646092212ac20b04062332106c981127a06b62ef84ac82f724f43608980828b2574216893c825f04bc4808215122504be101820112f5038e46a86c111e9033e396825480bf456c664403f8412097c10a88ee800702fc312821d0026006c110821b0042095c0c283d3028a2d0434e80f7019e0cf409791d7007e038c6808363035a0e44132808d0e7a017c0018eb91eda41547a4403f843a086c3a187391e1e3ae479c8f6f1e920dbc327803f1dd1033e12b83d3028a097c10680cf0e8605ea106c73d02f7085404d40cf817e097c12b83d301ee2d0410e80cf035a0e5c046821512cd033e05f825f04ae0f4c0a280f70d3a033c3c28255041a09b41cf817a84db08544ab420d8c66189435b821b1e6a39247538f31069a0832132c20911b1033e067874e84af097c107825684b70cb48ae4257842a231212ac21d0442111492b425385c60b7478342518bbe1daa11ac28f0d821ffa0bdc9250c66189410d86b70d623d9475883491e6103de18f831d124d033e05f821b00be000c4a6896d199a0c7c75c40bf8442086c06783e1046a0f141af80bf01ed0236128817b011a39ca0bdc37902f63c02128cf3702f639da125c5c71ab908d6128824b019e10ec21c843f087a23ec48c88ff0bbe23e448c88f70c6618b431286b70daa08d436086b11a490946101824b84be033c21d8439087e10f449989a51226259c4a189570382))))) (q (q (q (ReplayFast.packedGroup 6 0x28141038a56843b08748888212843b084c10e81fd0422082c4dc421d8422277450385df0a5612b410586b113723fa44e9406fa29e01ba109c213153a07ec5024213840608444e4420d887e1dfc4e841fd8efe09520e9c3c5004d072621c83b5004d06e62fb86170e46019a0d0c3cb0475063e054809283031df40c0417b8646397a059c44b1c8a1df4059848e80430084105825f034200842e6825f004206fc0e4817b105e06e446381d3133e07d448a825f031e269c21e85f9214a403c0a1820d12d1074e12f80210372231c5ea81f51229072612f818f134e179c48a85e3133e2f5446381b9840e00820c7c25f031e06864be82090041063e12f829e829717540e440b9892e14b487f40778236023a010c25f004223c4236846b00ee266405c8915038217240a5899f0b1a163c2f2898b118e16bc43e818f134e087460b896912b20efc0938fe4831f097c01088f100ee26640a5899f0b1e231c077897d017224540e0846b08da17242f285af10fa305c39289590d62049c75089348297097c01080b9122a052c463818f134e09240fe897c831f008412f80771332052c463859b131602e448a81c108da11ac2f38437031e223c29683408297097c01080771332172405c891511e206844d3814b10fa305c75e89588343097c010824912fa159c178414b838211b42358220827717d40e1852d0306170c09d853d00c102e612f802111e2052c775810b04be008405c897d00ee266447885c905c6256409382128173008412f88f1029601dc4cc843d03721fc42d88ffd229a042c2e4825f004223c41718959018602e20a5c25f004201dc4cc88f10296042c0e981a112fa17240e8899f0b1e231c80d82e312b1074621e85f505ee0d520d0c25f0042084c12f802111e2052c0e9810b00ee2664233846d203625642fc900f12d21724385854d0f2a09920a5c25f004201dc4cc88f10b92176405780a91fce32441f183e112b20b8c08788c70126451c0d0407784be008447885d7029601dc48a8a8312fa083c0ed8fe7118e0f8c1f0811f03431af405480f501260b6a03bc14b0042097c47885d700ee07f412f802111e20b744634077950625f2029c1d10642041402980770341052e12f802111e2095c0e8813512b204a4463813302460ba448a8061000611f41908443134e052c4cf42e984be0084478812903f6231a12bc25f004223c42eb82570fe225f20a5c14b12d1095e12f802111e204a4109c20f118d07fe2968cd8804307fc0108203119e084c474858b0b22239c471821511ba10f41e880d500c9084e0108203119e07fc5ea821511b9017e02f8aa2840b14d40c19221020a42a20ffc021042222720a6c4a101eb02a4057800a81d712846a24021804203d4075814d03fe16642c9899d0492264a0ffc8cb117a09242c588c0829b03ac0a688cb116622f42c588c1040a17cc225903d229a22bc2128fe900de229c456831b073e0d5a0a6c59905f903ae0a68419107a119c234860101d6232c124877f11820f7c87485910fd62284457817d029e3a0474284cf1d0d03ae2ce859303fe03ac4878249123503ae0758256829b0ba42ce8593042607fc4b78977029a240a174c2151165095e4c7814d134503d610a85c708d611b42ff802105da21f42d781c104ae175c5f781dd05d2240c1f486bd01e90bb617c835b05d90be610a825685db41845f7821512510b8e233846d0e16305c86f854c84af095c17183a705da1784124890285db0e9c2e3846d08d609244b989031fd23af40e08929129616bc208870b10fa1d7a171c257130626742ec86bd209e165c54180a9131e046c04383d1235a002a12bc2ed01de268c2c5899c80430b8c010858b0b26085410182f904ae240c1838bef11410be68278eeb12e604a445942578042164c2c8858b042a0be445e825711650be605480af0bb2024c17c898505da2a0c1e8811b010e06ea17ccbef03ba04a44b783e122864882010c5df0042084410a88c112ee2fbc75e8993182e2552010c5c708ce11b4235887d110616bc41581c1121e0be405780a904220854460897717de3af4010899312aa042c385854c85f3413c17c4345903217e40528ffc860f243c2c5890a85db25dc2c5897285c70c1c0e182e303ba0fa430942e3860e0d142cb82e317aa059c15c842305de0bb424b821512dd0bb62ef85850e361da44478ff5182e08544a54119813206d408c804100150b8e2cb8ebd0bbe171c236846b069a0bb41a38c1710fa16bc0e082e2869b11b4235894f1212305c0e087d285db177c2e3846708da11ac1a38c170e1621f44418ff10b5e20ac1ed854d0ed2042c38d82ed15050d1e10188fc868b0c1c10a897317aa080c485430784220c1a1a0c76b0d7244f20a6c5f5107a14d42eb81c306823fec7f3855d0e260fa40a643418bea14d40918133064231fc018800b093a0682190c5f50a6a175c0e18ffd07e2170a186c28f02890c1e18385f5042a22cc21e8355214a176482781051505029606180a4860f080c45042fd842625ca17cc21512ed0bde08290a485e731fc01442f184be0854100820f133e24541d388c685df059c093819285d308544c1402181260082171c21512050b8621e806485bb2fbc100897c85b704640f542d5888e016c0f542c38126461a102c20511410ab6156907a81d717ec07542ad8a72) (ReplayFast.packedGroup 6 0x293c0b280870836292c2fe8785045207420b2c5df0796288c18c828f02ca28fc0c98a4b1786223c7fa824b0e06084c12180648427064c52583eb07c209d40e8c58b1491059621a833107aa05945aa80b70e3608fc3b4900305c901be10a820b00de08444d989f9042e3fa44e7406f842207440378212842f1ac40d64213887a06b4358909b1359074620a85fd137a20f410b81d080df10f403741d18426176454181d1221108763098205800214b4102826c842f164c2c58a028373171c2c58591136e085c4da41a188fa112c1e581b900ca03146d281a10e220872114c3cb0e2e09d41d987550e9e0cd491741b9889606e40d0812b04510fce35c80b887df0a5435c911e870b27bc504871f14090d3e2f3814f0e3e0e12153c32d0812203c15387ed069d08de2ea8236854f203440788031fea0a9a19fc40d24c50cde43e87e5100617dc88f832d0d720a54587415f82be0cda120c28f0d620fbc19f824107ad0fbe4ff834324320aca12ac255101d04261f181088753123c39e8cc886a30fbc1a883a887df12ec26384c91af90c566c984b51b0d0b9e18a82e687bf1ddc14543db877e46da1ebc3111fe50eae20283aa8793101c1cf82551a090f1e2158812852b1114928410d8e7a349a010c413065a0434383834b0e121e2c1bd8295004105e6360831702f10ec6206841313610eb610489bc87570eac8c141698d8205a21d5cb45035d00c62fa8030867344444e24039888209341de803906710ea67cd84c31b25078e25f81e2874b106492d439b882a43a21cbc3af1bf504f671883370279000e2218002872708544e74391851e0c3c0a2438b840608444e04389841626c21c1c20b1359087e092821e87030c7c1c043618dce0d8216cc3d31fc9038e18880e283131d640c4420d882a0832129c0b70a3e122c1298e331eb2147c16c848b1e3d00c601890a4835f10140d74381862e0c74552409d9ffa0fb404e43798e8a327a1bbc51700261e120cbc0ad032d0dd61a48e4e86cf17c4852817100c10d967aa84c11e790036296800d19b101d603a806b05110d8e1b18f5686771bec19d875086c70d847e386df1f950d8636d86e51f9104568a0807302290d4e24b83f486a313342608d7a86670bdc031419382ce07b40628192835b14ac0d641778a6a05da184c06100310bde0e3921685d3146c5d080f68157014409f4019803202ac00542d39bde4564169413b8bb204ea13ec5b31d25003635a86b30019006600c800a84cb1cdc39f8360833f018429e91891a89058624f872f0b09006600c809c815b05ac0b040a7814e02b208fc16b2291021e2fe811f1fd215cc88b820b040614ac1248a1b07a21dd45068479111e3fd42ef84ad0d56171c0cf8239142a165c3f58087226108e629a85d516b1021e193833307a23a5411c80ab010d067e0cf8a0f081a1d7c38186a70002052e2f8814a822b12842c240878016045439f808682c30584005425b82c2046c0db424f892e139a043c00b010e46b2110c5970fd5047e7f4811e84370e8412d407782ce0f4c03b9010823f441c8818167042a082c1e981bb0122022c5b2808f0b2e2922047c2b907d6059c08f808e81e303646b640ad815a002a06fc27d061100ee132830b04420ba401d8e99063a0d4a01dc2e904ca0c2c1108e9905ee0ba41328221063e0f4c888830b151a07d406f80f114964404830803b15f22c8c12780850e160a240dd821b1a9a1d0c6a542f786a20992174c2e904ca0d8c18e8ac485d30bdc110826506c60d941b3830b08760f3401382e886cf09941b1911106cb0c5c18e8aa686c70bdc132822106c60c5c1f38ae886c73fa417b826504420d8c174c20b05d10d8e20b830b20650b060ae811b05810d4e18f8aba86a30c5c18f8adc869b0e0444840678e26019c10ec0f704390d1e31087b8868b1b0414787ff10f90c861e981b684cb097c132412182421bb2132c2f7089a09941a2832114ae07d48888a9c868b0bdc22682650406082c1909111142d0c8617b844d04ca0b1411042f785ee0c841a2820115390d1619082f7044208240c78a568643085417b42db883e1f82132c2f704ca2ba41908a5703ea2a7416d8ac5051e028c1a0d02106471154427432195d2088411d8a9d1fd22b1414780bd01de2cd42f381458d82051211dc43d047509961108203041609941908a270416080c50b8a330a561ac40d682bf14b10c86110841708fe285a132c2031fd20992183c0f5209d099611080ef060e413c04f8264860f088417ec3d1087a019409282f9811606f217bcb270416292c1018a8d031e0882178c0a70b66025c0498108831f17e435e85d9014a36dc0c78162857f0f4421e81310efe206c0dc860f00c90aee15d82bf07fd0bb639e869b01ee3322174c203142d0b6e24a822184260b6c1108209040226e409c89c885b7083c11042198e1a21ac16d402180420862171c021235d0b76010861a85b700843ec429f8042211a110c221042645944fa4221853e08841038a4a8443088414fd16504250a662088cc084cb2a7c53b8a6708221ac48c1876303be169c8d44257864e0722110c22103f62a32110c139042708845028213041e2c9a12acff50e4a09548684003883e000a12ac5ab053108861098211042a27d202dc05b244d087639b8cc884270874109843d044208ee20c83448443)) (q (ReplayFast.packedGroup 6 0x92a0b8c1251c9a04940098a4f001e021c01d8a2f035a162c355859107ee07fc5b241259fd2003a08cc00109420bdc18340bf86ea045a04ec50103fe122400080be805312540074013802600a404e8274805300a4009c013071100a6009809d042a080c53e4013802602748818215041602740098029001e0e9c01d844b00ca02c40f54029802602745084013842a027401485f3010e003c2ec87df0896461c23e914d002605c407a8eeb023214d41794119801e0cf484785110a0500a601d85f70232112c23e914d0186049401480af815e0292092c09d0076046409289f2823302743ef800f20c2162c08c4125802e003a04eca6304220272010c42d00410276925809d03fa003c0e8800f0b8e0e0c188852b057e1ae43bf8700814f003c10182f9137d02763bf843f074a003c2324017824a046c10f809d002e029a092c2db00ca0fac20f81d905e23f9a04ec5f9024a046c10f8061013908861f1839484273fd43da84131702073c355809f1d29081605681c6832f14f40cb41eb8b22162c5238cad1491067e38f834c8313109c173414b8b9245c205fc5f9017d04262018108819f20f4067400980120aea01cc621007105261098acc825b0cf411c412b838a067a089c2d704a503562fb82e8817f071415640b98c9a044a007c00f017202fc0c48bef04060eca063c205029502e610180bf0312003c09583d1018e09243bf803b22720c942c887eb01aa3f9434e8247029247142ac80b8818f02fc0c48bef001e088405f83d1064a04b406380bf165a0fa40c4800f0fd616440a5803a825b02fc192818907a2003c095877703d604b445b823d0d361d44160809123b2139c24b832285831fac2c8803b0a6a3eaa0f5c777037a48cc2b041898312003c0f5820314c907ae1018189001e02fc0f5812b14be03bc53585df182e21f47f88c67004629720f5c00f0766062610181eb017e0b04077800f1536106410b8188858307ac007820304162852110c20b141a085c50d41eb83d61714295831d057e0fcc12541eb801e08820a6c14d209d071e1e881ba83132cb453a411984062a2a081c69d020504262128e3c82070f4c04883df09d5031e34e8d10817f003c05f821504062982060cbc30e0642aa05fc203042a02fc2ec81c3001e0c7429585c7057e1ae40608a71042e0b941e5809f0bee0bf48dd8eeb2212040c1f0877b0e5614fa060c00f042a02fc0e180c10252087454685910669030654580c10236165c19a40c195161af403182211516060c2c58a8c817f003c508408f8fd61aac0ff4035827e071c900400f806a003c033c1c50bf606242258067089601dc032400f806a003c01d853502ce03ac0f680c3005606d4045808e801f063c105800f0bba02fc21e85f92222473c7fe8a45144228b405b8390817f003c1c585f92222403c51682171441003e105800e8173024434e82870916139a049c1eb018e03040158320801f00d42fc8093087a0f44170914d001e022c05f409387ea0e2a03bc12d0912158201fc403017100460f6816700ee00440928119007d016e35e810902ba016c0494109888e0b54852811b058216e40844035831e00d2128c0b7028902e61cf83c6806b171c1058035017228941fb86010efe44e4247830b0d720afa05cc035074e092a01ac035144a295410b9111146100d601a8bd5049500d601a803b0572108c1c5835b10fa3fc412886b90172165c5b240358716473c1ea8bc3111e3fd48888c1700690fd65e1888f1fea0d6e10a835b144504ae19e812b07ea08e488887de87eb3af41fa43f78416085452443f582560cf41c48a1087ab08544fd43cb842a2a421c5c20b042a293a1a6c34d178504ae19e812b034a08e2095c33d07123af409542bf88224322095c203041a0e2c1d9833d06b621f47f881a50256319c15f43b38416282a1c5c5df057d0e268888034866b0b643f543338f761f8c357880283cf1c4419a40cf8bb2079c06742718be20cca0f1c1e3097e09c42db43358e2a0cd403d848e866b1c54388873700f6332211cc239006a080c1088465107a162c4e343238c42187439a42fd8eae17dc2e142ef8d3a0a2a11cc23900750afe1058a1a8473080c15f8213006a0bbc1248ebd04720c8c3f5820b05f90c8e0438183017202dc35c820b1436282c2ef8319861e0c3217ec59714290bbe15f8213006a17f4043911705de0be6827809f05c90bbe10889be85cb0a3c188832306b5026604c800a857f00d413a41698d6210440b442758fbe3af4508426d8d820c32109c12b006a080c536412b825600d475e81658406082c506412b871600d610a803502ca04ac109820b1455084e01a821502ca04ac17e8ac8825704ac109841d03ba0bbc56d824b8b1600ea114c24305c1084e1058a2e82cb059401a82110476074610589ae82cb00d410a806f8422276201ac06f02ca085401a8087092a2be410990610b162bda0b2c16500de085401a81d1057e084e1058a3683a3063c037416580de059401a82fd0416287c10b8a3c82cb01bc01a82150416063c51b406f806a0854037823b04220e22037c21113c500d601a806f0342059201ac06f02ca00d40b2806f06522e3c40d844b03270dac032416580de08340b2400d831200320b2c06f08961d5c881841d202501be037821504160594095c3c305c204ac17c41659d7a) (q (ReplayFast.packedGroup 6 0xe120aac00f02a90ac600782b0857f003c8e041f1801e07c215dc00f21750ab600789ca854f003c4ea429d801e2aa2144c00f14f109de00789de84eb003c2cf4273801e168a137c00f0b4909b60078ad684cb003c521425d801e2c4a12cc00f161d094e0078a988497003c5004247801e2c5a11cc00f164908de0078ae6843f003c5994217801e2cba10ac00f14ad084e0078a188423003c543420b801e2a02101c00f13ed07fe0078b1e83fb003c55841f7801e27a20f5c00f160907760078afa83b3003c50241d1801e27ba0e6c00f141106e600789ba836b003c4fe41b1801e2ada0d6c00f14d1061e0078abc82f3003c5144171801e29320b2c00f14b5057e0078a5082a3003c476414b801e28ea096c00f14a504a60078a34824b003c574411d801e2b7a089c00f165104260078aa081e3003c57540ef801e2b1a070c00f1661037e0078ae281a7003c55f40bf8ba6406c03740bb801e2b7c1048a34810f00647f485730342003c00c827280eb003c52d82091651006620b8327092a0f3482b913107ce0fac1f68087045a3404137835d00ea04743a191150031021e1f39057087e3a2c24a83271fd202b418b80bf0d82021c05d80df01a603c470f40df801e3fa424a83e7015a415c21f80bf0d820c5c1e683270512490c34987eb037a14a408581790dde286443185cd0425034e344906700f2452205dc0bb22821edc2888d6d01ca374205dc0732291021e0078fe9092a0f9c0569057087e02fc360831708460fb474583cd064e105c04887eb0a52021c74a82cb0d5609dc12e80bb223a1bb42d385e701a6218c50c8dcd039a084a069c50d09de14447a18f6109563d4205fc00f154207d452d40bb8fd602b418b8da3017e13bc06f80d30176372206fc4c11c29021e7f4849501221fac294808507ce02b418b905707da10fc74583cd064e105c8a080df001e0ac40438e19017a28645438a811542102c08982cf1c163c1a06fc3171fd213c427b82cd04ee097405f80df0176130479540df9c3a385436b84ab1c3e142c70b40bb801e0c5c15880bb017a28645438a811542102c36082cf1e163c0c285879d1e0902fe00782b11c363cbc78480bd14322a1c5408aa108160b3a056c00f20b501d681491410e8601d204dc14f0f761fcc05f408f8e823ada037c0170076023c12f806e811f04a46fb853503ba46ec05683e30152023c0d88a97046e1cec038858480df003c7f4806f15f6005c01d8011151e003c0e0809b04e501be12f80170076004403d872b22fe061c037409ba2fe2b7c21980bd013502b635e81b51dd602a405640a1801e2bec592814b161d023e09491bb04b606dc0b580f4810f384c0708f2c80f7003c139406f810e080404740179d7a097c00b403d8e16049200bc00f007a005c888806f15e6021c57d8bef07ce03bc5828ab1161617240af8bc280df005c162806e80b7003c2068ab715862b1c38585c9024900f600b82c500de00f4007801705ae09cc02d8ceb1fd20804488831f150e29a4196839f02121ac41ab80a1101a20441e48a990e061c2438387f30f220a4409485611b62335424385b90a6e2a5403d8529213a1bb40fb871b0cd2202c1be82dd02a22bba05fc78d014f48f41bd40a1881a11441c685ab054d00f60078fe9157a103400b827300261ac40378b0f065a016c54780a110fa305c85f8b250e0604a466a8db10ac22c7c2dc85370eee121c294807b213a1cfc01e829d09de02fa050c42f038211242b387bb10061e3414680b70da617dc06f830480df003c1398cbb002f097c03780171d7a052200bc00f00de02840538bef01de04b475e8af3160a2c2c00b85c917862ac40afc88f08221ac46de412d81de3af40078af315022c2c05e86c10ed904968a5875e814f063c05340a180de0efc092841901de43a421c8475239e028409383311bf6099412c92568143003c5f78a8116162c142e48169014104968e780a780de3af4007808715f502867f48ab0810f003c050406f831e01ba041c4a5010501be043806f014e097c0078129089a10342148a79062641848dd8a690652027c14786b124360eac1a58bed0481029e037808704be023e007844d081a0cf42148a9914f21c2c2e48313071a3fa4534832904821ac465391c71939021e100806f84be003c0378a8f14f22fbc0778a991542472460b406f801e01bc56f8bef01de0f445738aeb182e21f47f88bc3179e2b5c38d843902be021c183406f801e070405e843300de2fbc139831720c22af414786b1067e1ef43f285f70f1a023a037c00f086602f42f281c1081a3fa404d80ef07a201bc60b887d0f763fc43c680a718ce2c6a053c43908ea0c2c053406f801e01bc59940a7801e10cc0e0887d11121eec7f887e303ca050c1428809051e319c563409b801e10341398b2507022af460b828f0d620cfc19b408f87de2c3a043c3bf200901be0078391158500a605e826c8027026c007c2150416003c014801322221192009c211002626f42ef812d076226bc6338217111e0e0c7fa8087007616440dc852d136900a6037802300de4444014406f80de003c11d82111bce3fa4053406f801e01bc0928fe90422023a092c013042227e2047c00f042e0e4a014c7df001f05c40928029001e0f9c10181d1142a05940098a1b001e021c01d81ad0b22023a0e8c00f010e) (ReplayFast.packedGroup 6 0x10ec0e9400d835a00341088311107a094c20885c900220834084400d835a0c441d7800d04460a62029c41900a60a3c07b405380261ac418e84112342106442781df110a1d842d3815b0efe047c3b18108801b10640898331026a0d7c1cd8feb04ae094c381830b023e06b4147877f0212172490d84110d621b040768ff8800f001c006825f03fd00368b2800d00f2014c10381b480a7034c02985d1026d034e00980538fd61e0c006807917aa037c02980d3042e408443e8ff117861dfc07040d38032034a06fc0df207a1faa06fc7830032034c0068079042e1dfc070902110fa3fc480f80df023e380c1f192590fd50036006800702c207fa006c23b0fd5001e3f580e7001a1134003815f02c304e43f540e78fd6057c22680e70272001a073c03b002e039a0afc44d0fd608240af8079002e085c1d3807a82bf083c0da40e7841201e612f815e80a709740298b0d048a1faa029c44d041e08244f58a41017e0972018c3d304ce014c134924704c20e1c133805304d205841798351201615d4018802b226a2ea403c91bf0f6d01e60738d0309922daa018c26704d2058417980530aea0e1c03c91351752000401841618fd601e603c8161070e4444833416180a61a3c34490fe80a7014c1c3848b07a630fa029c269070e08fc0a1839d02c2099c274805302c6085c12e819f01c1058e1338161070e058c0b38bfd1b3244920b3c7ad04d213a41e9800682c70e1c1e9817c80a709a413384e902c20e1c1e983cf02fa014c0c0881a82c309a413382f282770b9c099c019222d04ae88881488247050c0e34113882a0e5a06dc1e70486036a039d18700e611f2085c20b0476052a07bc439077a047c22d40f5845e0a1a049c4470125038e0a0900f0ae503260a083a70ae5031606781a1030d02866ff8eae812f1ac40fe405f9ebe1b647b040318ba21542015c097005608ec03d8225005608ec03d872b00be05d40cd80310bea15fc2d980f503b5025e015823b00f61d5c09d4031805608ec0188061889601ea018c02b047617d4018804300a2018424b824f0a76004c34c878501ee0ea2030c061001a00ac11d805380a606d2030c03100a2010c04b835100c2078a04bc097002600ac11d83771e45025e009802b047617d429d82ed00f501862fa850d1ff9014e10781fe8063003400e805324d200c2029c02b0bea04cc09180610bae014c0b1402ba07a025c20682a1087a007400681c5043a444405080c5182e21f40158355065a10b410d8367037206fc0859087054e0a3420b83271bd5031610e824b040e04b2050c277059e08da04bc01d001a07dc103814a803b0074124801d089600342fa82f102810076006807b087a08ec1aa9111207a02dc1b3802b0142025c00e8431082a0f0411980c5037e081c15386c101c6103c051828f059a1f943c585a70f6a0cac7d481ce818b3fb4185833d05560a3c0a285a708220042050d08b00f5025e094820704ed00ae132820703a100760b282070399004635883450ec1003612f81ed07a6059c0dd81b70086030c04b81970a7a351428b80c5002217d4850903d074e3b345ea800d02e204a40a5816504ca057c1cf86c10a523e02006d03d17aa00341048258801b07b41e98167037606dc02180c3012e065c06280c9005617d485082b907e204ac0b0877907da0f8481e8ecd17aa0074050820903da030c1e98167037606dc02180970bea428481e8ecd17aa0032085c40b037e0a3c05188030f6616b2050c10b1dca13ec169820903ba08e40c380a10e16028c1b68db2803b007477284fb05a608240ee8239030e1c2c0518dc4803b0824006c259022607fc17585f9019e061c0e2869d2092138c0488499001a0072089c2eb023a0c5c29481130d260d441b2827904c6129425a84c11e2a3e3c7b9839906de3e7a089c52905d600ec08e831705f2044c2ca858d04060bf6033823885f32f0c360888a85d70954150c07b074e050212ac0cf1fd2061a067c07b04aa080c22585fb08fa461c8a680cf02de0a8414a820702e214442ec80f5174240fc28240cf889617ec8a6825504060964103817105d608e410d80cf03b90bae2fd844b0eae07142eb8705052d095612a807b074e00ec00b8171026209648c38143089617ec8a682a105ae0ca442c82eb0d72332438d806505f20dac0ee42f9885a103c0df831d065a0be43fa824106fd0be6196842d037e49aa175c07b02620964216828f074e00ec00b8171014611f405b831d05d6276c3f24255a22204720d7c427051e09540d742f385e6132426384af1b110bce18a84cd096e3ec2178d14d019d05e612f81788557287c1788a0b02f21e0c15542f182f20bc43c1820114450bc68b08178844f089c13183da81f302dc07c42e5842207d41324299835a468417241eb853207aa174c14b03ea082a173c1ad03ea05e2172c83d08223af435882b503be22143b085c9049607ec12942dd85ba07d435881ac85bb07d40d680a323fa2e02092cff71701047e192832722ca0a74009877f01e2047c09480ad040e408413b887d17aa3fc401d8bc3239e09b208fc23b05120b742ec8a83002e046c092811f060d0b760fd827685b7187431342d58efe004a167c26d04360522166c277039a0c6415342cb86c20d8c37086e91fad0b16203901c8583137c02391d68347068c0f8400f801e)))) (q (q (ReplayFast.packedGroup 6 0x6418f8317023900be18b831d053900b601681af0192359a016cd69000e3cf200dc04700360a2c00d8ea7008e355c0168e6500b206540178eb7201a05541b88eab006207e426a8833022e40248bc91a501fa05647488e3f01f603a406e807d1b7237f402480988063011c6ab802d1cca06540178eb702aa3aac0d78007022e01ac754402f808e006c14082ef008e355c1518c3b035e068400381171d563aa427691a717d1006e0238d570036001c75481af022e13c46dc80311d56143402b401b805a39940238d5700623aac0ca801b008e355c0198e3f005e00c4755802d1cca01640ca8eaf03e23aa4267811700ba4034041879b20de07b42a486e301423ad405a8eb080bb011c6ab80331c7e00bc0168e6500b206540fc883b0f3e020a019c0311d56011c6ab802d1cca065402e8eaf031601a42678ea900661904036900d03f220d482881ee80db017475780471aae00b4732819500623aac0c58069099e3aa40c6873b1d6901760188eab008e355c1518c3b00ba06bc00381171d52195402891d70a12120a02ec0311d56011c6ab802d1cca065400dc4d11d52063400d4031808e355c0168e6500b206540d0856b02aa07e475b88332196079c3368240805b011c6ab802d03560174753402d808e355c0388eab00623aa400384e5005a3abc0aa8eb70a66041202ec0471aae01c4755805d00623aa4003802d1d5e09a4748867b011e079c412806d0129023e0388eab005a3abc2b4808e80e3011c6ab80311d52001c0168eaf09aa0662018c0471aae00c40d781a1022e3aac035c4f10a1a36e402bc0d11bf900c60238d57005a3abc26d8198805b01ac0188857005a015a018c06b0062011c6ab818b09021a4c1518c3b20fa18fc31e8eb51d623434277815f09f2045c43d8513014100c60238d5703161a4c336866f1d563a442678030805b011c6ab802d1b7213c40cc4057a28a01ac0238d5703161a4c036808300ae37f4038805d1d5501c62678517048501b602380d91aad01ae0238d5703163aa403580330c8242d482081ee80d71a4c02381131aae062c2738669046501a60348116806300c41454069808e03cc6ab404782ea011c1b4817f00e203942698eab09be3abc336806b033e00c41224047820e0674083818501ca011c1518c3b00d205d403685bd20ca38c42fa848282eb05d40834069820e05d40bf83591d6a01c407284d31d56137c757866d00d6067c0188e9100d208d20bfc10703523a9a083c07101ca134c75584df1d5e19b403581f903b620ca072c06b033e01c41a9803a812b41bc0fc406b833e159c04a811700e201ac75584d90a2e0282035c0710ad215ac75b8e6500d60e3c0728e910fae01a433d81e280d701c4048856b1cca067c2b3809500d606440bf817d1c7e041c0f481b324420aec0ea8ea8833f01c427084d709ba3abc7558ea9033e3a9c0d18e3f049215a42b581911d6e075c732424980e2138475784dd1d52135c755866d216a01c40cf8ea710aa41bc0d481f88323159c2b58190833b067471f42459d2201a40f389971051067e03884e11d5e137475484d71d56099c73a8e90832316f4732417583223992038c0711d56067c7578eb902ea1d24753417580e23aac0cf8eaf1d721cf475b826b1d220dbc3d580711d56067c75781971d523ae439e8eb70ad205d42a087d520de06a413a4071848a045c2978245022e142c03882a318760924251850d005637f41278eaf10423aa43098eb90e863ad42a280bf017a08dc13583028493091408b850b1d661a041248eae849f091408b850b1d6609260e98ea909de1b5c7584245854630ec06481351d52208475742438142045a120c7411d5d08d642682f503cd03961b4838f01c906660798116831b1514609904703d9041639e801281cb1eac74840d981ca03640cc818d1b7204146fe40b58d4a02d20edd0cb03b508ce2858eb2820b38fc0828e64841b07340fd810882c3081c08540bf817e2a2c0b08a9b2496299412990f7142a028c0df85ed24822a1411783cf0f06118c106811f14fe10b419686b107ad058612980bf15161e0c0b080bf15160f3c12987830a4a118c185811f064e10d43608a6508221ac409040bf889a094c104820f142a02fc4e3422f882610440bc41e3900a078a05ac6850169089679f81971e99085e0cf8f3a83ff007403d41f9894a09ca0f7c4a5219d07b6252826e83cf129424941e3894a12420edc4a52199001e261800683a7130400341b58a52001a0d7c4c9000d068625b8006833f12d4003419b8956001a0cbc4a9000d062e2668006826b131c003409d8baa0272073c0e70269003611d800c81432234050413b827615ca0c0c3d303f100e6317803882eb19541604167882209020b1c4250791043639f810c819312ec003401d831600ac12480c9003a092403789c4824f17242e6812c803b062c124801d1d76032200ec2490316049c00e89c4824f062c1248127019105860f78012826f40c488b40818102001a02fc2cb06c604dc02f415f8aea15e42ab413786c61b743718f62826b3e147bf86e11e5d044e1a884eb000d039e08980e71e59044e37486df1f01039e36e8f3281c313a4179800681bf078c00340d3810e0ca203cc6b1035d014e0d6841100460a2414783112342004c029884f0efe08443ed8235021100360068289023e) (ReplayFast.packedGroup 6 0x4bc202880f1fea1d74418880d058a17242d582b702c6200c1598037065e02e2008c31b0d62109409788110f2249bc202880f1fea1d7441882c50b5616a440683ab00f20a3c13d803710061934197822b0f860a7c35d86a2800b004c3bf8011061600140948165004200a40bc828f005617e410a91ef0bc60942014c32700210086008830b000a04a4109813b0bce00a2008c2d500420e740b2800502520044109917d111e3fc401c814b1fda04cc02e4039807209940028129085a0e8413f81b9003205e2008c021073a059401c8265000a04a4216843d08b63fb4200841702960c5c0bc81670b560042010c1650042084c21e8fed087a052c206803904ca0cb40028129079e116c20b831702f2321c16385a7002100860b2803904ca001409485e7004245f444a87c111261fa41ee81e1085a02f409d830f06e60792010c055029607840028129004200640228178804301540a581650bce078401c8265000a04a40dc8021081a319c0e0842d111e224444a878b0fee1f041bd82df0549015602a83eb03c2059401c8265000a04a421683c508c645f44488ff10fee017400c81b900420dec11f822d18921d0c141405d87c20fac0bc822f00bd01560f0911703c200140948019206205e4022814a800b00e413282d70876047c02a800510fa22243dd87f3034a052c19691110562084c2178809051a018c0b2805d03720e8401080a70549018e02a803904ca06940a5832d22220ac40028889042610bc404828d10fa0b5c08f843b0efe00742318215073a026a02ec055007209940d2814b065a444415880051112084c2178809051a21f47f887bb05ae047c21d85e717861dac3b482150d721c6c1828c5f016e018c0f2808b02450156206822f02f6052a002c00502f200648889116800b1ac43ae87610e06169c09382d7023e397c01c82652222084c217814b065a0b5c08f86b1000a10ec88b8013063a0f443bf845b020205941f28613042a053c5e1834f112a08fc3e091b305fd014e0158214807300e40258826808b0a3c18886b1042610cc029403983720edc21c805d00aa04a417d815b07ca00e41268b790602018c044869b00890156025843900ba04dc02a814a80bb00bc0258013003208bc0bc83b704260ac421c811f08ae10cc05e828f00aa052c198805f0fc6200c02e82850bca05b410a405f8d621f6c43e827b1dce1d7202ec4330665015600c8179051e012c1098433005e1ac4029c2b1067e223c8be82d502c9012e1da804b0252047c0668bad049a38245bc817302de0a6c00580130e7a0112025d1fb02ca00ac10a85e318ce223c41886c1062e055c0bc828f061a1ac442780d714e500b60d68053023e01a4109401b879e0cf40d6831d00261ac464e8f3100963d943858349068602fc00d85d50efe1ddc28381ad0812027c01682bf07ad012e0d686b108121c0c3ae888503be012c04f91830059012e0d6831d0d62373c051805c805b047c19e81ad063a027c016805500361ac402582b5238a20c47b288630e161bb405f852519b206d202ac11f051206b4204833d063a027c009877f02121ac47b18f3106923d9490d8743193e1cdc1ec824d1b32054c09082110e3e06d40c1803a808300b408f83cf051206b418e80130d62103419e877f02120b24020890705060a2c1268d99042210c409081b50306024401d82a90559010627b833d059200b408f83cf051206b418e8f5900821a740da402d823e0f3c144843b035a0c7419e86b900be0b2416d834709fa13dc020869b0d3a0154180826b005901060d6831d003610ec04f828b01ce01041a4921b051a428c013910480bf1ae40d686b1000a0c7404f833d019601b43bb804b1e82471411e91931eca18747af805f0e1614b405f821d0946066c7a7406d8d620c7479886b9081a004c75883491eca1d7490d8743110a0a347af828b0f4a428c36e807f01f10176827821280230c44008402184ca051c109400f801e4594896843d0bf20084852400f801e17548b282a703b201742f1841100421ac4938911700ba0a9c3f8809f0ec601ae0118276801f4594153824b00d608ec156916500ba1d94153802108221724358876102d221f413b8ff1179e1c6c15e800e80d745940dc802100d209dc5d69116804345940ec802102fa0ab42f28025037217647f484190fe20a9c04f84110d62015c3b180f6804b07d41564021a2ca076421e91110bf209dc7fe8021047606e4034908b054d008611d81b904ee02dc0fb8021013e015c03482a7082e0c5c2f1901f028a223c1468ff517021aac19382d0804308ec0dc827700d20a9c06180b7062e173420981bf0286015c2f1901f0d820514447889105261ed47fa87f70b5a073c5c085550496044401086ab0696074404e8025077214440588ddc80d3028c02c405780ae3f7402ec04d00ae0ab400982010efe080a026c057009a02cc009877f22350136059805d08fa01a4288804c80d302cc22585fb00ba176400e8757052a0a5a026c5d908fa01a41a38501014a01348fa40698bb211f428b80af01a9017616a814080af015c4fc83ad00ba273409c81cc80bb015c10089f880b30a3c188834080af45940e64049844a00c60e98216805f011c00c8031061600bc18e843b079a009c09d4047806200ca00bc017007500ce2b98ebd00dd00c612f9111005e)) (q (ReplayFast.packedGroup 6 0x22c00082e1003a09ac04682e4803b1d44772837900922fa4157900b04fa00d2008c0090016004c003800307a2006401787370e7a06ec0db804305c202440da82dd044641e421d8b2d07ca004400b801b89de07d400d40179e5a0d247ad4011809241ac0144007800600241e88005002e071c12d8085060d000e008800900160cf400e8005000e007c0fa80c70076002c205800900320b54011800305c21734034807701de03040d8401f818e00ec005840b00120b540fa801f00064444170826d01e201dc2e680c0803f002408f8019005e002c14481ad003610ec02583410d6201046e6828d024a32b4277906b0061001e005833d00120074002801305aa001c22b801f004207d40048019005e002c19e81ad003602fc02591c700821c2c6e9402188160b540f08bd5222200dc01d80f1046e173401e401f800a002400c802100462f5400f803a80470064011400780160cf4004801d000a0f4400c80072066116c21d80ad0042008e0d6804b00b100860fa8004803f002c001806900b5001e004800b067a0b54008801d000a007c08f83d1005e004c0de80ff027e013c02880210d261a743a186970046000c5ea803b1a82001c385821f05f2091a011c00900320112010c11f05ae00641e88287022614b406f848b00be011200fc009003207d404582e100590046004800b067a004400ec41917de018a008c00b067a06d4292869d01220b6482484b30041003600481b50a4a0064005833d020500260088009023a444401940098066018403d800d05ae000c40d85fb002201740e2800b067a0054101801307a60074447886300e6461c0ae8023003e1ae41d4877b06760194004808b0219007e0da801100ba005410180470dde1a4c184801f01e9008e1e981810d3a0cec004400d85ae000c40d800c803b3fd460b82fc801b004402e801504060f4c0f98011002a0194101400b80220054009800b001a080c01980c50f0900360058015003a00340d28276801b007400a8023054e002c03480050476003401f80bd087e01b2011c015003a003c015912c803b002c00c8ebd000a07d400e8069035a008c43e85550e0608a2011c00b00323af400281f5003a01a40d680030362004c5ea803b1fe22f0c3bf80ee803b0f0c08f91c319620a22005c011002a07740fb801903fa002c00282e900d204aa005c01103ba00540fb8019012e07f40058bef03d622140ef801d029210ec1e88026803b00640fe84110096460a008c015002611343c281ff0eca015c00b8010802b081c002801d004607ec1038005003a08ec00980150076084401c8054807f002c7f640398476163c15480bf107a082a00ec207000a083c12a8032802b00ac0c291170386072c00e81fb030a004c3c2800b002a00e40d6800d063a0584037803f042210e439983b9046202fc8e3810f0e16392c6b78043027900fe0fd821b043a02fa01cc1852259008e0e4800ba226008c75e8bef0832018c011904f0d7a1dbc054811b2292002a011c23b064e019c0118052802b005400b81a7001d008e08f80130efe01b200ad1650be217647f48071002a060c04082a70046046428e4023a09e17642f884f709e2000435882f7029a00e200ac071209e3fa48b2807f034e0a9c00a807509ee13c4296850d0d6200fa00ad04f01521dbc20c8819002a08ec0758023228101d620c8819209e17648b2807f047616fc29e8271060e0454250810501c101c682780a90832206403f820480df042c016801a80db0c5c10681fb0bce1b0418682a680cf047c05e802c80c7413c3b78819015203fc718800b02d6005a026c25f03fe089c21c83bb08b60f8c5c1404b813e028c8278004806f0a24001826c805300a406481d31ea900a679e81351e7d000e01491fb009600a401b805f0eca000c02e820f0099017e0988029a39e012c0bb805f000a00a4103800e805300a402fc23b00f5012e009804b0f0a40f401d91cf00961d9402b820f0b1e08e202ec0cf030d012e11d804b040e40f48e7800e806700cc4e240558efe0422029c23b064e00b200fc053006600ac888818f00760ca405d901f011602141848075003e0b0a029d11b0b962712022c1f50059001e0038d81032e3632003c1a1000e3e5a01fc0391b16065c6bf4039800e06847c9402181fe02aa008c209000b00140b881410ae6011c8888129084e00440a58021026209941cf835700ce04b2010c005004200a4132402182ca00140b880470041004600281410022021c0bc4011800a004413280290ae500de0a081310ae500a62fc80e2804300fc029401186d200140b8801107460e7c0dc814b00f615cc22580db01a6206c0c940118d6200140b8831b084a10140a8812f058a203440785ab0b921f8c4188ff50eba0044010812900f20a3c13d88030312193419786bb0d7e0862010c00502e20084100854f04250086002807a802300140b884050d621094097880f1fea1d74408879106360544937801100420a4401487090e0e0b8c429885d006e01ec3b286c4806f1bb4375907d036900a6010829107ba05440028171002204a418d86b1084a04bc408879124de10144078ff50eba20c440687f31fe20b142e481270b4e00a410c86f522d60dfc0b28143003a08540a783390126084a014c00502e20c6c31f864d0de203b415a4021800a05c418d86b1084a) (q (ReplayFast.packedGroup 2 0xc00281c3043a092c60b887d1fe2319c0354003802a0092000c0090026001c001800108a6047c0fa8e6300450006004800b0026001c00183d1003200bc000805f009a00340ad82210e6e1cf40dd809105ba3f4400b801b00910006008800907a2158c005833d0026001c0e58003003200bc0dd81b70122) (ReplayFast.packedGroup 0 0x25f0012002c00a8001001e015c01582ad0bce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34349 : (runProg 6 (evenMask 217) (s34349,get4 s34349 0) p34349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h62 h64 h72 h80 h84 h102 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s34349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3586,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 (R u8 Z785 8) 16),Z5037,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1500,Z6220,Z1500,Z1500⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7085,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R u8 Z159 8),Z3875,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u84 Z1036 84),Z5242,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u102 Z1749 102),Z6444,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2604 113),(R Z7361 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4210,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1196,Z5612,Z1196,Z1196⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6606,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2942,Z7567,Z2942,Z2942⟩⟩,⟨⟨Z563,Z4550,Z563,Z563⟩,⟨Z1384,Z6030,Z1384,Z1384⟩,⟨(R Z2237 u108 108),Z6845,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3300,Z7708,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5090,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u126 126),Z6260,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2508 113),(R Z7117 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z255,Z4055,Z255,Z255⟩,⟨Z1095,Z5306,Z1095,Z1095⟩,⟨(R u103 Z1809 103),Z6476,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2682 49),Z7498,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,Z4316,Z491,Z491⟩,⟨(R u84 Z1228 84),Z5716,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6668,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R Z3023 u60 60),(R Z7611 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u44 Z580 44),Z4676,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1416,Z6078,Z1416,Z1416⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6883 u64 64),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3375,(R Z7747 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z953,Z5128,Z953,Z953⟩,⟨(R u93 Z1590 93),Z6360,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z7204,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z4099,Z340,Z340⟩,⟨Z1133,Z5472,Z1133,Z1133⟩,⟨(R u44 Z1832 44),Z6514,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2796 56),Z7516,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z511,Z4384,Z511,Z511⟩,⟨Z1310,Z5958,Z1310,Z1310⟩,⟨Z2136,Z6719,Z2136,Z2136⟩,⟨(R u124 Z3087 124),Z7647,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4923,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1450 84),Z6120,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2324 109),(R Z6958 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,(R Z7790 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1020 84),Z5211,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1656 u80 80),Z6404,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2557 113),(R Z7291 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4150,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1161,Z5545,Z1161,Z1161⟩,⟨Z1863,Z6554,Z1863,Z1863⟩,⟨(R u56 Z2850 56),(R Z7538 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z542,Z4474,Z542,Z542⟩,⟨Z1356,Z5994,Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z6808,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7674,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z724,Z4979,Z724,Z724⟩,⟨(R u93 Z1484 93),(R Z6166 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z6995,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3533,(R Z7845 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 (R u8 Z791 8) 16),Z5050,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1505 29),(R Z6230 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7091,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z177 84),Z3879,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1040 84),Z5258,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u102 Z1756 102),Z6450,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2614 113),Z7390,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z4215,Z455,Z455⟩,⟨Z1200,Z5638,Z1200,Z1200⟩,⟨(R u103 Z2008 103),Z6614,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u62 Z2964 62),Z7572,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z568,Z4568,Z568,Z568⟩,⟨Z1395,Z6048,Z1395,Z1395⟩,⟨Z2241,Z6850,Z2241,Z2241⟩,⟨Z3324,(R Z7726 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z906 u20 20),Z5097,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1556 29),Z6276,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R Z7136 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4066,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1107,Z5426,Z1107,Z1107⟩,⟨(R u44 Z1820 44),Z6482,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2731 u101 101),Z7502,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z498,Z4327,Z498,Z498⟩,⟨(R (R Z1251 u72 72) u120 120),Z5746,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u56 (R u8 Z2049 8) 56),Z6676,(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R u124 Z3030 124),(R Z7631 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4708,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6086,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2299 45),(R Z6900 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3417,Z7761,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),Z5141,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1594 93),Z6370,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),Z7227,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4104,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1140,Z5510,Z1140,Z1140⟩,⟨(R u44 Z1836 44),Z6526,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2828,(R Z7521 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z519,Z4426,Z519,Z519⟩,⟨Z1322,Z5966,Z1322,Z1322⟩,⟨(R u44 Z2152 44),(R Z6730 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3096 124),(R Z7651 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4931,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6130,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6971,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3493,Z7804,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3843,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1024 84),Z5217,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6412,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z7312,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4167,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1171,Z5572,Z1171,Z1171⟩,⟨(R Z1869 u108 108),(R Z6568 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2859 56),Z7543,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z546,Z4495,Z546,Z546⟩,⟨Z1360,Z6006,Z1360,Z1360⟩,⟨(R u44 Z2197 44),Z6821,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7681 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z768,Z4986,Z768,Z768⟩,⟨(R u93 Z1488 93),Z6182,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z7011,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z5062,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6244,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2490 49),(R Z7106 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3883,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 Z1051 29),Z5267,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1788 u39 39),Z6458,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,Z7489,Z2626,Z2626⟩⟩,⟨⟨Z476,Z4233,Z476,Z476⟩,⟨(R u56 Z1205 56),Z5666,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2013 103),Z6622,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z2976 124),(R Z7587 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4588,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1407,Z6056,Z1407,Z1407⟩,⟨(R u44 Z2247 44),(R Z6855 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3335,Z7735,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z922 84),Z5108,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1566 29),Z6288,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),Z7147,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4078,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1116,Z5438,Z1116,Z1116⟩,⟨Z1824,(R Z6489 u64 64),Z1824,Z1824⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7507,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z502,Z4348,Z502,Z502⟩,⟨(R u93 Z1281 93),Z5782,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2061 103),(R Z6688 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3034 124),Z7638,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z599,Z4908,Z599,Z599⟩,⟨(R u84 Z1441 84),Z6096,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2313 109),(R Z6916 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3430,Z7770,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z970 84),Z5152,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1628 u64 64),Z6382,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2549 113),(R Z7247 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4124,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1145,Z5522,Z1145,Z1145⟩,⟨Z1847,Z6534,Z1847,Z1847⟩,⟨(R u103 Z2832 103),Z7527,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z532,Z4432,Z532,Z532⟩,⟨Z1330,Z5978,Z1330,Z1330⟩,⟨Z2171,Z6766,Z2171,Z2171⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7656,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z714,Z4956,Z714,Z714⟩,⟨(R u124 Z1458 124),Z6146,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6978,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3500,(R Z7814 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3855,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1028 84),Z5224,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6420,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),(R Z7331 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4171,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1180,Z5592,Z1180,Z1180⟩,⟨(R u102 Z1963 102),Z6580,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7553,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z551,Z4516,Z551,Z551⟩,⟨Z1370,Z6014,Z1370,Z1370⟩,⟨Z2215,(R Z6828 u64 64),Z2215,Z2215⟩,⟨Z3246,Z7688,Z3246,Z3246⟩⟩,⟨⟨(R Z774 u80 80),Z5002,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1492 93),Z6188,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7030 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5068,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),Z6252,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2496 49),Z7110,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3935,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z5293,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1797 103),Z6470,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2668 124),Z7493,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z485,Z4250,Z485,Z485⟩,⟨(R u8 Z1215 8),Z5697,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u103 Z2023 103),Z6654,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2997 u126 126),Z7597,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u16 Z576 16),Z4655,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1411,Z6066,Z1411,Z1411⟩,⟨(R u44 Z2255 44),Z6876,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3352,(R Z7740 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3730,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z5120,Z926,Z926⟩,⟨(R u93 Z1580 93),Z6352,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),(R Z7166 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4083,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1121,Z5454,Z1121,Z1121⟩,⟨Z1828,Z6500,Z1828,Z1828⟩,⟨Z2787,(R Z7511 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z507,Z4374,Z507,Z507⟩,⟨(R u93 Z1293 93),Z5938,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z6704,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3080 124),(R Z7642 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4915,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u124 Z1446 124),Z6108,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2318 109),Z6947,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3456,Z7782,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1016 84),Z5182,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1650,Z6396,Z1650,Z1650⟩,⟨(R u113 Z2553 113),Z7259,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4142,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1154,Z5532,Z1154,Z1154⟩,⟨Z1854,Z6546,Z1854,Z1854⟩,⟨(R u56 Z2843 56),Z7531,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z536,Z4451,Z536,Z536⟩,⟨Z1349,Z5986,Z1349,Z1349⟩,⟨Z2182,Z6796,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7663,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),Z4968,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),Z6154,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6986,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3506,Z7835,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1032 84),Z5230,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1734 u38 38),Z6434,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2590 49),(R Z7342 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z376 8),Z4198,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1184,Z5602,Z1184,Z1184⟩,⟨(R u102 Z1967 102),Z6592,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2927 113),Z7559,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z559,Z4532,Z559,Z559⟩,⟨Z1380,Z6022,Z1380,Z1380⟩,⟨Z2233,Z6839,Z2233,Z2233⟩,⟨Z3261,Z7697,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z781 16),Z5011,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1496 93),Z6204,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7067 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z786 8) 16),Z5041,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1501 29),Z6222,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2469,Z7086,Z2469,Z2469⟩⟩,⟨⟨(R Z165 u20 20),Z3876,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1037 84),Z5248,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u102 Z1750 102),(R Z6446 u64 64),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2605 113),Z7364,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4211,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1197,Z5616,Z1197,Z1197⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6608,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2946,Z7568,Z2946,Z2946⟩⟩,⟨⟨Z564,Z4551,Z564,Z564⟩,⟨Z1385,Z6034,Z1385,Z1385⟩,⟨(R Z2238 u108 108),Z6846,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3309 124),(R Z7711 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,Z5091,Z883,Z883⟩,⟨Z1553,Z6262,Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R Z7127 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4056,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1098,Z5418,Z1098,Z1098⟩,⟨Z1815,Z6478,Z1815,Z1815⟩,⟨(R Z2705 u61 61),Z7499,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z492,Z4318,Z492,Z492⟩,⟨Z1229,Z5732,Z1229,Z1229⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z6672 u64 64),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u124 Z3026 124),Z7625,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u44 Z581 44),Z4691,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1419,Z6080,Z1419,Z1419⟩,⟨(R (R u44 Z2267 44) u60 60),Z6889,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3385,Z7756,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z954,Z5133,Z954,Z954⟩,⟨(R u93 Z1591 93),Z6364,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),Z7206,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4100,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1134,Z5489,Z1134,Z1134⟩,⟨(R u44 Z1833 44),Z6516,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2802,Z7518,Z2802,Z2802⟩⟩,⟨⟨Z512,Z4402,Z512,Z512⟩,⟨Z1311,Z5960,Z1311,Z1311⟩,⟨(R u44 Z2147 44),Z6721,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u124 Z3089 124),Z7648,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4925,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,Z6122,Z1451,Z1451⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6966,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3488,(R Z7793 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1021 84),Z5212,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1657 u80 80),Z6406,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2558 113),Z7307,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4151,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1167,Z5546,Z1167,Z1167⟩,⟨(R Z1865 u108 108),Z6556,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2852 56),Z7540,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z543,Z4476,Z543,Z543⟩,⟨Z1357,Z5996,Z1357,Z1357⟩,⟨Z2187,Z6809,Z2187,Z2187⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7678,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u16 Z729 16),Z4980,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1485 93),(R Z6168 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z7003,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3536,Z7846,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 (R u8 Z792 8) 16),Z5058,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1506 29),(R Z6232 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7092,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z181 84),Z3880,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1041 84),Z5261,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1762,Z6452,Z1762,Z1762⟩,⟨(R u113 Z2615 113),(R Z7391 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z4227,Z459,Z459⟩,⟨Z1201,Z5646,Z1201,Z1201⟩,⟨(R u103 Z2009 103),Z6616,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u62 Z2965 62),Z7574,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u44 Z569 44),Z4571,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1396,Z6050,Z1396,Z1396⟩,⟨(R u44 Z2243 44),Z6851,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3325,(R Z7729 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R Z907 u20 20),Z5102,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1557 29),Z6280,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),Z7139,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4070,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1108,Z5432,Z1108,Z1108⟩,⟨Z1821,Z6484,Z1821,Z1821⟩,⟨Z2734,Z7503,Z2734,Z2734⟩⟩,⟨⟨Z499,Z4328,Z499,Z499⟩,⟨Z1254,Z5768,Z1254,Z1254⟩,⟨(R u56 (R u8 Z2050 8) 56),Z6680,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨(R u124 Z3031 124),Z7633,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u44 Z585 44),Z4904,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1438 u20 20) u60 60),Z6088,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2301 45),Z6904,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3422,(R Z7762 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3771,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u20 20),Z5142,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1595 93),Z6372,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),Z7235,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4119,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1142,Z5514,Z1142,Z1142⟩,⟨Z1837,Z6528,Z1837,Z1837⟩,⟨(R u103 Z2829 103),Z7522,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z522,Z4427,Z522,Z522⟩,⟨Z1323,Z5968,Z1323,Z1323⟩,⟨Z2156,Z6745,Z2156,Z2156⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7652,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z671,Z4932,Z671,Z671⟩,⟨(R u124 Z1455 124),Z6132,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2336 45),Z6973,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3495,Z7808,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),Z5221,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6414,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),(R Z7319 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4168,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1172,Z5580,Z1172,Z1172⟩,⟨(R Z1870 u108 108),Z6570,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 Z2862 56) u64 64),Z7544,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z547,Z4496,Z547,Z547⟩,⟨Z1362,Z6008,Z1362,Z1362⟩,⟨(R u44 Z2198 44),Z6824,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7684 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4992,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),Z6184,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7015 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 Z796 16),Z5063,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6246,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2492 49),Z7107,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3884,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u29 Z1056 29),Z5271,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1789,Z6460,Z1789,Z1789⟩,⟨Z2628,Z7490,Z2628,Z2628⟩⟩,⟨⟨Z478,Z4234,Z478,Z478⟩,⟨(R u8 Z1209 8),Z5667,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 Z2020 103),Z6624,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 Z2986 124),Z7588,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z573,Z4651,Z573,Z573⟩,⟨Z1408,Z6060,Z1408,Z1408⟩,⟨(R u44 Z2249 44),Z6857,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3337,Z7736,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z923 84),Z5109,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1567 29),(R Z6290 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z7148,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4079,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1117,Z5443,Z1117,Z1117⟩,⟨Z1825,(R Z6490 u64 64),Z1825,Z1825⟩,⟨(R u102 Z2770 102),Z7508,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z503,Z4350,Z503,Z503⟩,⟨(R u93 Z1286 93),Z5846,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2067 102),Z6692,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z3035 124),Z7639,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z605,Z4910,Z605,Z605⟩,⟨Z1442,(R Z6098 u64 64),Z1442,Z1442⟩,⟨(R u109 Z2314 109),Z6929,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3451,Z7773,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z971 84),Z5173,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1641,Z6384,Z1641,Z1641⟩,⟨(R u113 Z2550 113),Z7248,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4130,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1146,Z5525,Z1146,Z1146⟩,⟨Z1848,Z6536,Z1848,Z1848⟩,⟨(R u103 Z2833 103),Z7528,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z533,Z4444,Z533,Z533⟩,⟨Z1342,Z5980,Z1342,Z1342⟩,⟨Z2172,Z6770,Z2172,Z2172⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7659 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z715,Z4960,Z715,Z715⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6148,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2359 109),Z6979,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3501,(R Z7816 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3856,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1029 84),Z5225,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6428,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z7332,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4172,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1181,Z5593,Z1181,Z1181⟩,⟨(R u102 Z1964 102),Z6582,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2893,Z7554,Z2893,Z2893⟩⟩,⟨⟨Z555,Z4527,Z555,Z555⟩,⟨Z1374,Z6016,Z1374,Z1374⟩,⟨Z2229,Z6829,Z2229,Z2229⟩,⟨Z3255,Z7689,Z3255,Z3255⟩⟩,⟨⟨Z776,Z5005,Z776,Z776⟩,⟨(R u93 Z1493 93),Z6192,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),(R Z7035 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5072,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z6254,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),Z7112,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4050,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),Z5297,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,Z6472,Z1799,Z1799⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7495,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z486,Z4251,Z486,Z486⟩,⟨(R u56 Z1216 56),Z5701,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6656,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2999,Z7599,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z577 16),Z4656,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1412,Z6068,Z1412,Z1412⟩,⟨(R u44 Z2257 44),(R Z6877 u64 64),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3355,Z7742,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3732,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,Z5122,Z927,Z927⟩,⟨(R u93 Z1581 93),Z6354,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R Z7171 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z306 8),Z4094,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1122,Z5458,Z1122,Z1122⟩,⟨(R u44 Z1829 44),Z6502,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2791 56),Z7512,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z508,Z4375,Z508,Z508⟩,⟨Z1304,Z5942,Z1304,Z1304⟩,⟨(R u109 Z2121 109),(R Z6706 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3082 124),Z7643,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4916,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u84 Z1447 84),Z6114,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2320 109),Z6948,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3460,Z7784,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3806,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1017 84),Z5186,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1653 u80 80),(R Z6398 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2554 113),(R Z7264 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4146,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1155,Z5535,Z1155,Z1155⟩,⟨Z1856,Z6548,Z1856,Z1856⟩,⟨(R u56 Z2844 56),Z7533,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z537,Z4452,Z537,Z537⟩,⟨Z1353,Z5988,Z1353,Z1353⟩,⟨(R Z2183 u108 108),Z6797,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7664,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),Z4969,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),Z6156,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,Z6987,Z2382,Z2382⟩,⟨Z3527,(R Z7836 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1033 84),Z5235,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1735 u38 38),Z6436,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2591 49),(R Z7352 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z4202,Z406,Z406⟩,⟨Z1190,Z5603,Z1190,Z1190⟩,⟨(R u102 Z1968 102),Z6596,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2928 113),(R Z7560 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z560,Z4534,Z560,Z560⟩,⟨Z1381,Z6024,Z1381,Z1381⟩,⟨Z2234,Z6840,Z2234,Z2234⟩,⟨Z3263,Z7699,Z3263,Z3263⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5015,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1497 93),Z6212,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z7082,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 Z787 16),Z5042,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1502 29),Z6224,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2475,Z7087,Z2475,Z2475⟩⟩,⟨⟨(R u84 Z175 84),Z3877,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1038 84),Z5251,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u102 Z1751 102),(R Z6448 u64 64),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2612 113),(R Z7369 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4212,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1198,Z5633,Z1198,Z1198⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6610,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u62 Z2952 62),Z7569,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z565,Z4563,Z565,Z565⟩,⟨Z1386,Z6036,Z1386,Z1386⟩,⟨(R Z2239 u108 108),(R Z6847 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7719,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z904 u20 20),Z5095,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1554 29),Z6264,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z7128,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4062,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1101,Z5420,Z1101,Z1101⟩,⟨Z1818,Z6480,Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R Z7500 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z496,Z4322,Z496,Z496⟩,⟨(R u84 Z1232 84),Z5733,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2030,Z6673,Z2030,Z2030⟩,⟨(R u124 Z3028 124),(R Z7626 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4706,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1434 u20 20),Z6082,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6893,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3395,Z7757,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z957 u20 20),Z5137,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1592 93),Z6366,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2527 49),Z7207,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4102,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1135,Z5494,Z1135,Z1135⟩,⟨Z1834,Z6520,Z1834,Z1834⟩,⟨(R Z2813 u39 39),Z7519,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z513,Z4404,Z513,Z513⟩,⟨Z1316,Z5962,Z1316,Z1316⟩,⟨(R u44 Z2150 44),Z6723,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3091 124),Z7649,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4926,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1452 124),Z6124,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2330 45),Z6968,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3489,(R Z7795 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1022 84),Z5215,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1658 u80 80),Z6408,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2574,Z7308,Z2574,Z2574⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4152,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1169,Z5550,Z1169,Z1169⟩,⟨(R Z1866 u108 108),Z6560,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2853 56),Z7541,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z544,Z4488,Z544,Z544⟩,⟨Z1358,Z5998,Z1358,Z1358⟩,⟨(R Z2188 u108 108),(R Z6817 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3211,Z7679,Z3211,Z3211⟩⟩,⟨⟨Z750,Z4981,Z750,Z750⟩,⟨(R u93 Z1486 93),Z6172,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),(R Z7008 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z793 16),Z5059,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6240,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7093,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3881,Z182,Z182⟩,⟨Z1042,Z5262,Z1042,Z1042⟩,⟨Z1765,Z6454,Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R Z7394 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z465,Z4228,Z465,Z465⟩,⟨Z1203,Z5653,Z1203,Z1203⟩,⟨(R u103 Z2010 103),Z6618,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2970 u60 60),Z7576,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4572,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1402,Z6052,Z1402,Z1402⟩,⟨(R u44 Z2244 44),Z6853,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3327,(R Z7731 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z920 84),Z5103,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1564 29),Z6284,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R Z7144 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z290,Z4071,Z290,Z290⟩,⟨Z1111,Z5433,Z1111,Z1111⟩,⟨Z1822,Z6486,Z1822,Z1822⟩,⟨(R u62 Z2743 62),Z7504,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z500,Z4330,Z500,Z500⟩,⟨(R u29 Z1255 29),Z5769,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6682,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u124 Z3032 124),Z7635,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z593,Z4906,Z593,Z593⟩,⟨(R (R Z1439 u20 20) u60 60),Z6090,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2305 45),Z6909,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3427,(R Z7765 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z967 84),Z5143,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1606,Z6378,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R Z7237 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4122,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1143,Z5516,Z1143,Z1143⟩,⟨(R u44 Z1838 44),(R Z6530 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u103 Z2830 103),Z7523,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z525,Z4430,Z525,Z525⟩,⟨Z1327,Z5974,Z1327,Z1327⟩,⟨Z2161,(R Z6747 u64 64),Z2161,Z2161⟩,⟨(R u124 Z3100 124),Z7654,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4936,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u84 Z1456 84),Z6136,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6974,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3496,Z7810,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3850,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1026 84),Z5222,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6416,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z7320,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4169,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1173,Z5588,Z1173,Z1173⟩,⟨(R u102 Z1961 102),Z6572,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7545 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z548,Z4514,Z548,Z548⟩,⟨Z1368,Z6010,Z1368,Z1368⟩,⟨(R u44 Z2199 44),Z6825,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3237 u61 61),(R Z7686 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z772 u80 80),Z4996,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1490 93),Z6185,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),Z7027,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z5066,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1527 93),Z6248,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),Z7108,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨(R u29 Z1057 29),Z5272,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1791 u39 39),Z6462,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7491,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z482,Z4235,Z482,Z482⟩,⟨(R u56 Z1210 56),Z5671,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u103 Z2021 103),(R Z6626 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2987 124),Z7589,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u44 Z574 44),Z4652,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1409,Z6062,Z1409,Z1409⟩,⟨(R u44 Z2251 44),(R Z6862 u64 64),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3339,Z7737,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z924 84),Z5110,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1568 29),(R Z6292 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),(R Z7151 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4080,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1118,Z5444,Z1118,Z1118⟩,⟨(R u44 Z1826 44),(R Z6492 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u102 Z2779 102),Z7509,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z504,Z4351,Z504,Z504⟩,⟨(R u93 Z1287 93),Z5856,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6696,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3051,Z7640,Z3051,Z3051⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4911,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u84 Z1444 84),(R Z6100 u64 64),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2316 109),(R Z6931 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3452,Z7774,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3797,Z88,Z88⟩,⟨(R u84 Z972 84),Z5177,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1645,Z6388,Z1645,Z1645⟩,⟨(R u113 Z2551 113),Z7251,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4134,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1147,Z5526,Z1147,Z1147⟩,⟨Z1850,Z6538,Z1850,Z1850⟩,⟨(R Z2835 u120 120),Z7529,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z534,Z4447,Z534,Z534⟩,⟨Z1347,Z5982,Z1347,Z1347⟩,⟨Z2179,(R Z6778 u64 64),Z2179,Z2179⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7661,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z716,Z4961,Z716,Z716⟩,⟨(R u29 Z1470 29),Z6150,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6981 u64 64),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3503,(R Z7817 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3857,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1030 84),Z5228,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1712,Z6430,Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z7335,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z372 8),Z4186,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1182,Z5598,Z1182,Z1182⟩,⟨(R u102 Z1965 102),Z6584,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2895 49),Z7555,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,Z4528,Z556,Z556⟩,⟨Z1375,Z6018,Z1375,Z1375⟩,⟨Z2230,Z6830,Z2230,Z2230⟩,⟨Z3258,Z7691,Z3258,Z3258⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z5006,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1494 93),Z6196,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z7039,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5088,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z6256,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z7113,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4051,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u93 Z1083 93),Z5298,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,Z6473,Z1800,Z1800⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7496,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z488,Z4252,Z488,Z488⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5711,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6660,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z3012,(R Z7604 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4671,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1413,Z6070,Z1413,Z1413⟩,⟨(R u44 Z2260 44),(R Z6880 u64 64),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3357,Z7745,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,Z5126,Z934,Z934⟩,⟨(R u93 Z1582 93),Z6356,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z7202,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4095,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1124,Z5459,Z1124,Z1124⟩,⟨Z1830,Z6504,Z1830,Z1830⟩,⟨(R u56 Z2792 56),Z7513,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z509,Z4378,Z509,Z509⟩,⟨Z1307,Z5946,Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R Z6708 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3083 124),Z7644,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4920,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6116,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2321 109),Z6950,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,(R Z7786 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1018 84),Z5208,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1654,(R Z6400 u64 64),Z1654,Z1654⟩,⟨(R u113 Z2555 113),(R Z7271 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4147,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1158,Z5536,Z1158,Z1158⟩,⟨Z1857,Z6550,Z1857,Z1857⟩,⟨(R u56 Z2846 56),Z7534,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z539,Z4470,Z539,Z539⟩,⟨Z1354,Z5990,Z1354,Z1354⟩,⟨(R Z2184 u108 108),Z6798,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7666 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4973,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1477 29),Z6160,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),Z6988,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3528,(R Z7839 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1034 84),Z5236,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1736,Z6440,Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z7353,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4203,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1193,Z5610,Z1193,Z1193⟩,⟨(R u102 Z1969 102),(R Z6598 u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2933 113),(R Z7563 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z561,Z4535,Z561,Z561⟩,⟨Z1382,(R Z6026 u64 64),Z1382,Z1382⟩,⟨Z2235,Z6842,Z2235,Z2235⟩,⟨(R u124 Z3296 124),(R Z7704 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u16 Z783 16),Z5016,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1498 93),Z6214,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z7083,Z2435,Z2435⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 (R u8 Z788 8) 16),Z5046,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6228,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2482 u108 108),Z7089,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z176,Z3878,Z176,Z176⟩,⟨(R u84 Z1039 84),Z5253,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u102 Z1755 102),Z6449,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2613 113),(R Z7376 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4214,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1199,Z5637,Z1199,Z1199⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6612,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u62 Z2953 62),Z7570,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z567,Z4564,Z567,Z567⟩,⟨Z1394,Z6046,Z1394,Z1394⟩,⟨(R Z2240 u108 108),Z6848,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3318,Z7725,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z905 u20 20),Z5096,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1555 29),Z6272,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z7131,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z4063,Z281,Z281⟩,⟨Z1102,Z5425,Z1102,Z1102⟩,⟨Z1819,Z6481,Z1819,Z1819⟩,⟨(R u113 Z2720 113),Z7501,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z497,Z4326,Z497,Z497⟩,⟨(R u84 Z1238 84),Z5738,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u56 Z2047 56),Z6674,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3029 124),(R Z7629 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4707,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R (R Z1435 u20 20) u60 60),Z6084,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2297 45),Z6896,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3413,(R Z7758 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z958 u20 20),Z5138,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1593 93),Z6368,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R Z7214 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z4103,Z343,Z343⟩,⟨Z1137,Z5502,Z1137,Z1137⟩,⟨(R u44 Z1835 44),Z6524,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u103 Z2827 103),Z7520,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z518,Z4422,Z518,Z518⟩,⟨Z1321,Z5964,Z1321,Z1321⟩,⟨(R u44 Z2151 44),Z6726,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3093 124),Z7650,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4930,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1453 84),Z6128,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6970 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3491,Z7803,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1023 84),Z5216,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6410,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z7311,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z365 8),Z4163,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1170,Z5567,Z1170,Z1170⟩,⟨(R Z1868 u108 108),Z6564,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2856 56),Z7542,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z545,Z4494,Z545,Z545⟩,⟨Z1359,Z6000,Z1359,Z1359⟩,⟨Z2189,Z6819,Z2189,Z2189⟩,⟨(R (R Z3233 u61 61) u64 64),Z7680,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z767,Z4984,Z767,Z767⟩,⟨(R u93 Z1487 93),Z6180,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z7010,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z5060,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1508 29),Z6242,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7094 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z183 84),Z3882,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1044 29),Z5263,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1786 u39 39),Z6456,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),(R Z7396 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z475,Z4231,Z475,Z475⟩,⟨(R u8 Z1204 8),Z5658,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2012 103),Z6620,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 Z2975 124),(R Z7577 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4587,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1406,Z6054,Z1406,Z1406⟩,⟨(R u44 Z2246 44),Z6854,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3328,Z7733,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z921 84),Z5104,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1565 29),Z6286,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z7146,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4075,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1114,Z5436,Z1114,Z1114⟩,⟨(R u44 Z1823 44),Z6488,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7506,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z501,Z4332,Z501,Z501⟩,⟨(R u29 Z1267 29),Z5774,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6684,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u124 Z3033 124),Z7637,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z594,Z4907,Z594,Z594⟩,⟨Z1440,Z6092,Z1440,Z1440⟩,⟨(R (R u45 Z2312 45) u61 61),Z6915,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3428,(R Z7767 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z968 84),Z5147,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u16 Z1623 16),Z6380,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2532 49),Z7240,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4123,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1144,Z5521,Z1144,Z1144⟩,⟨Z1845,(R Z6532 u64 64),Z1845,Z1845⟩,⟨Z2831,Z7525,Z2831,Z2831⟩⟩,⟨⟨Z531,Z4431,Z531,Z531⟩,⟨Z1329,Z5976,Z1329,Z1329⟩,⟨Z2170,(R Z6763 u64 64),Z2170,Z2170⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7655,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z696,Z4955,Z696,Z696⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6138,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2356 109),Z6977,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3498,(R Z7811 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1027 84),Z5223,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6418,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),Z7323,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z369 8),Z4170,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1177,Z5591,Z1177,Z1177⟩,⟨(R u102 Z1962 102),Z6578,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7552,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z550,Z4515,Z550,Z550⟩,⟨Z1369,Z6012,Z1369,Z1369⟩,⟨Z2209,Z6826,Z2209,Z2209⟩,⟨Z3242,(R Z7687 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z773 u80 80),Z4997,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1491 93),Z6186,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z7029,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5067,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z6250,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),Z7109,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),Z5276,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1796 103),Z6464,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7492,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z483,Z4236,Z483,Z483⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5688,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u103 Z2022 103),(R Z6628 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2988 124),(R Z7596 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u44 Z575 44),Z4654,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1410,Z6064,Z1410,Z1410⟩,⟨(R u44 Z2253 44),(R Z6873 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3351,Z7738,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z925 84),Z5116,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1569 29),Z6350,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z7165,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z4082,Z300,Z300⟩,⟨Z1119,Z5449,Z1119,Z1119⟩,⟨(R u44 Z1827 44),Z6496,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7510,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z506,Z4352,Z506,Z506⟩,⟨(R u93 Z1292 93),Z5906,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R Z6700 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3079 124),Z7641,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4914,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1445,Z6104,Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z6946,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3455,(R Z7775 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z988,Z5178,Z988,Z988⟩,⟨Z1647,Z6392,Z1647,Z1647⟩,⟨(R u113 Z2552 113),(R Z7256 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4138,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1148,Z5527,Z1148,Z1148⟩,⟨Z1851,Z6540,Z1851,Z1851⟩,⟨(R u56 Z2841 56),(R Z7530 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z535,Z4450,Z535,Z535⟩,⟨Z1348,Z5984,Z1348,Z1348⟩,⟨Z2180,Z6794,Z2180,Z2180⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7662,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z717,Z4967,Z717,Z717⟩,⟨(R u29 Z1473 29),Z6152,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),Z6984,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3505,Z7833,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1031 84),Z5229,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1733 u38 38),Z6432,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2589 49),Z7341,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4194,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1183,Z5601,Z1183,Z1183⟩,⟨(R u102 Z1966 102),Z6588,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2921 113),(R Z7556 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,Z4531,Z557,Z557⟩,⟨Z1378,Z6020,Z1378,Z1378⟩,⟨Z2232,(R Z6838 u64 64),Z2232,Z2232⟩,⟨Z3260,(R Z7696 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z780 16),Z5007,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1495 93),Z6200,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7054,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5089,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z6258,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),Z7114,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z4052,Z247,Z247⟩,⟨Z1091,Z5302,Z1091,Z1091⟩,⟨(R u103 Z1808 103),Z6474,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2681,Z7497,Z2681,Z2681⟩⟩,⟨⟨Z489,Z4314,Z489,Z489⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5712,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6664,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z3018,Z7608,Z3018,Z3018⟩⟩,⟨⟨Z579,Z4675,Z579,Z579⟩,⟨Z1414,Z6072,Z1414,Z1414⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6882 u64 64),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3359,Z7746,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,Z5127,Z936,Z936⟩,⟨(R u93 Z1583 93),Z6358,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z7203,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z326 u39 39),Z4096,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1132,Z5468,Z1132,Z1132⟩,⟨Z1831,Z6512,Z1831,Z1831⟩,⟨(R u56 Z2794 56),Z7514,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z510,Z4382,Z510,Z510⟩,⟨Z1309,Z5954,Z1309,Z1309⟩,⟨Z2133,(R Z6712 u64 64),Z2133,Z2133⟩,⟨(R u124 Z3085 124),Z7646,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4922,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1449 124),Z6118,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2323 109),Z6951,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3464,Z7789,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1019 84),Z5209,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1655 u80 80),Z6402,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2556 113),Z7285,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4148,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1160,Z5537,Z1160,Z1160⟩,⟨Z1860,Z6552,Z1860,Z1860⟩,⟨(R u56 Z2847 56),Z7537,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z541,Z4472,Z541,Z541⟩,⟨Z1355,Z5992,Z1355,Z1355⟩,⟨(R Z2185 u108 108),(R Z6805 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7673,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4974,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6164,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2385 45),(R Z6991 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3531,Z7844,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u84 Z1035 84),Z5240,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1737 u38 38),Z6442,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2603 113),Z7356,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4206,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1195,Z5611,Z1195,Z1195⟩,⟨(R u102 Z1970 102),(R Z6600 u64 64),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2934 113),(R Z7565 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z562,Z4536,Z562,Z562⟩,⟨Z1383,(R Z6028 u64 64),Z1383,Z1383⟩,⟨(R Z2236 u108 108),Z6843,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3297 124),Z7706,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u16 Z784 16),Z5020,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1499 93),Z6216,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z7084,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3585⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34349 ok34349)
