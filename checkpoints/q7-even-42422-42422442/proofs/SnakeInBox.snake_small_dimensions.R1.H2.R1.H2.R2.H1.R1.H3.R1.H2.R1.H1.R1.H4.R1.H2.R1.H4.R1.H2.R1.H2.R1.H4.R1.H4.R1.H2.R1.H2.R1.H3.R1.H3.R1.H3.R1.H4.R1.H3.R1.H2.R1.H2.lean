import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s23879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050657881211000) (lf 57349) (lf 57349)) (node (lf 96218744414351) (lf 9371954891426951331886) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002017000365523092) (lf 1130538758749208632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147509) (lf 7305793449980110340134) (lf 8121147509) (lf 8121147509))) (node (node (lf 13490004103) (lf 1135017065582231568) (lf 13490004103) (lf 13490004103)) (node (lf 135801968320663) (lf 9372062987713613070400) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523620447) (lf 6051171642093026263048) (lf 8523620447) (lf 8523620447)) (lf 3285391)) (node (node (lf 12147925125) (lf 7822194193255813709854) (lf 12147925125) (lf 12147925125)) (node (lf 4362592287) (lf 882790748243132424) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 7674485122781442850828) (lf 7449927751) (lf 7449927751)) (lf 3490139)) (node (node (lf 125906229502117) (lf 109962706092076) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 738675561106538518) (lf 5436416069) (lf 5436416069)) (node (lf 16577896691) (lf 6125057704176870785044) (lf 16577896691) (lf 16577896691)) (lf 1135001675037114412))) (node (node (node (lf 1597587) (lf 1134993975837704208) (lf 1597587) (lf 1597587)) (node (lf 4362461201) (lf 123157382692916) (lf 4362461201) (lf 4362461201)) (node (lf 1108007568553853078) (lf 1130531063107223622) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121032761) (lf 8707755016679445807160) (lf 8121032761) (lf 8121032761))) (node (node (lf 9887652990688889487364) (lf 1144050653250650128) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8120639541) (lf 9298276015816687157320) (lf 8120639541) (lf 8120639541)) (node (lf 794705) (lf 7674521149379438624776) (lf 794705) (lf 794705)) (lf 3195157)) (node (node (lf 7896026205551422750854) (lf 9150395795362336374814) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325151) (lf 698136016963354636) (lf 17114325151) (lf 17114325151)) (node (lf 15638257865) (lf 8707601870102859120652) (lf 15638257865) (lf 15638257865)) (lf 3228023)) (node (node (lf 8486322024707295297670) (lf 9371909854331165917228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 1130538756467507222) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905641320661) (lf 8560036930209727168534) (lf 136905641320661) (lf 136905641320661)) (lf 1008913530995081268))) (node (node (node (lf 11074117765) (lf 900815587817930768) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 9150485880549023481910) (lf 64325255864341) (lf 64325255864341)) (node (lf 680011) (lf 1130538760359821392) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 9002947965552190685254) (lf 2072701) (lf 2072701))) (node (node (lf 81604190059559036492267526) (lf 7895990175650529263644) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1548459) (lf 9150548947436481200212) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 8707610875103090622472) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 1269907) (lf 9298113863140357341214) (lf 1269907) (lf 1269907)) (node (lf 11953940559313576148996) (lf 1130534357749841932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639370194860933164) (lf 9003056020057410568204) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 107214463729680)) (node (node (lf 7046733833) (lf 8264961095818015064110) (lf 7046733833) (lf 7046733833)) (node (lf 7449665551) (lf 1130534359360454692) (lf 7449665551) (lf 7449665551)) (node (lf 9150688575524852891828) (lf 7674593222366639472676) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 1144019869408149568))) (node (node (node (lf 9597689991) (lf 12214255632) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424645268) (lf 117660629778496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956932425629850) (lf 1108016360619688046) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9408965512754617893054)) (node (node (lf 10035389073414974177288) (lf 9371846795140289593372) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4094074909) (lf 9372081032898448162936) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 8707754990291166740488) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 1581215) (lf 7084360466799689891884) (lf 1581215) (lf 1581215)) (node (lf 127008023044231) (lf 1130534357884059662) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911023) (lf 7305658328797149446158) (lf 16040911023) (lf 16040911023)) (lf 900827138327379996)) (node (node (lf 7315234829) (lf 116559910174766) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 1130534359494672422) (lf 1744981) (lf 1744981)) (node (lf 136905775440055) (lf 8707755005684329529380) (lf 136905775440055) (lf 136905775440055)) (lf 963886881576763476)))) (node (node (node (node (lf 1106053) (lf 864776894657298448) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 8264961099116549947444) (lf 131403384938639) (lf 131403384938639)) (node (lf 7986667591) (lf 1130517868833275972) (lf 7986667591) (lf 7986667591)) (node (lf 991351) (lf 8707755006783841157158) (lf 991351) (lf 991351))) (node (node (lf 2885787659) (lf 16643981328) (lf 2885787659) (lf 2885787659)) (node (lf 9076626847213796245654) (lf 136352864600136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1040479) (lf 7674485120582419595272) (lf 1040479) (lf 1040479)) (lf 3449251)) (node (node (lf 47832447049751) (lf 6715398556030482104350) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 936833943771676680) (lf 4228243487) (lf 4228243487)) (node (lf 16577798375) (lf 8559955859918876213260) (lf 16577798375) (lf 16577798375)) (lf 3162467)) (node (node (lf 1026915284114751620) (lf 117659287601196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899512329) (lf 1130504671606538262) (lf 4899512329) (lf 4899512329)) (node (lf 16577880243) (lf 8560027921910960783380) (lf 16577880243) (lf 16577880243)) (lf 11678277678))) (node (node (node (lf 1409359877) (lf 819749693805658128) (lf 1409359877) (lf 1409359877)) (node (lf 532497) (lf 8265096207105371308084) (lf 532497) (lf 532497)) (node (lf 8120885333) (lf 1098987171132375110) (lf 8120885333) (lf 8120885333)) (node (lf 136905641238713) (lf 9076861034940148318264) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 774704907278172292) (lf 9297870667660967264284) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 136901614297269) (lf 123159530176596) (lf 136901614297269) (lf 136901614297269)) (node (lf 843877) (lf 6789140484234552836104) (lf 843877) (lf 843877)) (lf 3326231)) (node (node (lf 1515671) (lf 105563719991326) (lf 1515671) (lf 1515671)) (node (lf 12953575609) (lf 738675560435449868) (lf 12953575609) (lf 12953575609)) (node (lf 16712016073) (lf 8560036924712169029644) (lf 16712016073) (lf 16712016073)) (lf 3187075)) (node (node (lf 7046750245) (lf 9298276000423524368428) (lf 7046750245) (lf 7046750245)) (node (lf 936859236700815496) (lf 828752501791981604) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104933028069) (lf 9076626829067826954262) (lf 139104933028069) (lf 139104933028069)) (lf 1008913531129298998))) (node (node (node (lf 13221798021) (lf 1008901980485435408) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337364) (lf 138550679928886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810635) (lf 1130534363923857512) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703836) (lf 9003074066341757288518) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 95668115988618) (lf 9371729701549977747484) (lf 95668115988618) (lf 95668115988618)) (node (lf 1564843) (lf 9298276022413756923988) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 7674674271766769500168) (lf 1925315) (lf 1925315)) (lf 3391797)) (node (node (lf 10478164998020038606860) (lf 9298275992726942973982) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111478853765) (lf 747682759824424974) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980484325) (lf 6124994650483552600078) (lf 16980484325) (lf 16980484325)) (lf 109964249595920)) (node (node (lf 7046897673) (lf 7379562416274619760686) (lf 7046897673) (lf 7046897673)) (node (lf 5436416017) (lf 1130504672680280102) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 9076545771971115532324) (lf 69827109511223) (lf 69827109511223)) (lf 954873085252239432))) (node (node (node (lf 10134610055) (lf 1116992771199516688) (lf 10134610055) (lf 10134610055)) (node (lf 65424633159703) (lf 139650862661696) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 5460866824533992112136) (lf 6510321693) (lf 6510321693)) (lf 8523817057)) (node (node (lf 14161191059) (lf 138548935098396) (lf 14161191059) (lf 14161191059)) (node (lf 12953559221) (lf 1130480481410842632) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 8560226073697495678984) (lf 15638241445) (lf 15638241445)) (lf 3260743)) (node (node (lf 1843393) (lf 9371756731943835041836) (lf 1843393) (lf 1843393)) (node (lf 8486466154191170060422) (lf 1130504671472320532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1144045712696983726) (lf 7305739393590442262542) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1008913529518686238)) (node (node (lf 846771849111306380) (lf 139649654702126) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7852433429) (lf 1130511270958104632) (lf 7852433429) (lf 7852433429)) (node (lf 135805995245751) (lf 8707800041680603316260) (lf 135805995245751) (lf 135805995245751)) (lf 1008923977362178134)))) (node (node (node (node (lf 1597573) (lf 1144000075715018768) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260750) (lf 8265006135112823734324) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038389123694614) (lf 1130533261996294212) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131113) (lf 9076843010646034153510) (lf 8121131113) (lf 8121131113))) (node (node (lf 11476770955) (lf 1117009263874179088) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558581) (lf 9150539933640156676168) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114603743) (lf 9002650693891923230728) (lf 17114603743) (lf 17114603743)) (lf 3227913)) (node (node (lf 10256777044239291965446) (lf 7822203200455068467230) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953575599) (lf 1062934733338279944) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 7231799293808627335180) (lf 16040911047) (lf 16040911047)) (lf 3244397)) (node (node (lf 3691372583) (lf 139649520484396) (lf 3691372583) (lf 3691372583)) (node (lf 7047028745) (lf 936833944711200790) (lf 7047028745) (lf 7047028745)) (node (lf 68727597867123) (lf 6125057705276382412822) (lf 68727597867123) (lf 68727597867123)) (lf 1008913530592428078))) (node (node (node (lf 4630618117) (lf 954857684640038928) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 9298167918430513791028) (lf 12282405043) (lf 12282405043)) (node (lf 6510256201) (lf 1130531063778312272) (lf 6510256201) (lf 6510256201)) (node (lf 136905708339384) (lf 8781541999571487998020) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 94568470126724) (lf 7895981168451274506268) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953526453) (lf 136353804124246) (lf 12953526453) (lf 12953526453)) (node (lf 843811) (lf 8560027915313891016712) (lf 843811) (lf 843811)) (lf 3490077)) (node (node (lf 12416360585) (lf 9150485867354883948574) (lf 12416360585) (lf 12416360585)) (node (lf 581699) (lf 882790748511567884) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 7674728317161321299980) (lf 15906726091) (lf 15906726091)) (lf 3383707)) (node (node (lf 3825524745) (lf 7822230230848925761582) (lf 3825524745) (lf 3825524745)) (node (lf 1044949476249731208) (lf 891802896575283236) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136905641205941) (lf 9002902903167637831702) (lf 136905641205941) (lf 136905641205941)) (lf 12886237248))) (node (node (node (lf 2617319431) (lf 864790088797028368) (lf 2617319431) (lf 2617319431)) (node (lf 101716973625493) (lf 9298276005921082507318) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827019) (lf 1071986464089030764) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 9076861061328427384936) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1140973581) (lf 9371756723147742019612) (lf 1140973581) (lf 1140973581)) (node (lf 1466523) (lf 9298167937122211463254) (lf 1466523) (lf 1466523)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 10551816850382935736334) (lf 7379481350381815316524) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026930679425286276) (lf 1130511268139532302) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1135037413930598572) (lf 6789140487533087719438) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 117660831105040)) (node (node (lf 15772000427) (lf 8265006131814288850990) (lf 15772000427) (lf 15772000427)) (node (lf 15101206729) (lf 1130512369261789222) (lf 15101206729) (lf 15101206729)) (node (lf 113038991888536552793096246) (lf 8560118002699601379364) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1144024269602144328))) (node (node (node (lf 13355901063) (lf 12885426192) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957927) (lf 9371900858127027437632) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 7231754255613330292744) (lf 15101305045) (lf 15101305045)) (lf 8389599297)) (node (node (lf 46732801187861) (lf 9150593952646429409308) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 698140414741495816) (lf 12685058221) (lf 12685058221)) (node (lf 16443547845) (lf 8707908112678497615880) (lf 16443547845) (lf 16443547845)) (lf 3244369)) (node (node (lf 1351843) (lf 9297978762848117375020) (lf 1351843) (lf 1351843)) (node (lf 4899528773) (lf 936833944576983060) (lf 4899528773) (lf 4899528773)) (node (lf 15906709713) (lf 7305793436785970806798) (lf 15906709713) (lf 15906709713)) (lf 864785697394393132)) (node (node (lf 8707709974640019669132) (lf 9298113871936450363438) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 1130517868027969592) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805189939383) (lf 8707908128071660404772) (lf 135805189939383) (lf 135805189939383)) (lf 1117015865977405536)))) (node (node (node (node (lf 1597575) (lf 10603446288) (lf 1597575) (lf 1597575)) (node (lf 4362461229) (lf 7822320306140008218676) (lf 4362461229) (lf 4362461229)) (node (lf 1108007568553951430) (lf 1130538759554515012) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131065) (lf 8560172056890246201400) (lf 8121131065) (lf 8121131065))) (node (node (lf 7453250302387237781643) (lf 1117015860944044048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524816023607) (lf 9150548940839411433544) (lf 66524816023607) (lf 66524816023607)) (node (lf 17114587295) (lf 8559955857719852957704) (lf 17114587295) (lf 17114587295)) (lf 3211535)) (node (node (lf 14429642887) (lf 9297942726354516951070) (lf 14429642887) (lf 14429642887)) (node (lf 12819292319) (lf 1098963530357309448) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 6789140486433576091660) (lf 15503777959) (lf 15503777959)) (lf 3342703)) (node (node (lf 819750800901554310) (lf 9371900847131911159852) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035271) (lf 1062934734277804054) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727329169461) (lf 8560027923010472411158) (lf 68727329169461) (lf 68727329169461)) (lf 1144021519413788718))) (node (node (node (lf 10000343173) (lf 1135001672419213328) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 105565330604086) (lf 16308953267) (lf 16308953267)) (node (lf 1549304248956272724) (lf 1130534362313244752) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2072827) (lf 8707908145663846449220) (lf 2072827) (lf 2072827))) (node (node (lf 3154255887) (lf 7084333436405832597532) (lf 3154255887) (lf 3154255887)) (node (lf 1116998273120780468) (lf 139653010145376) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925349) (lf 7231871349203642138632) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 237595) (lf 138549069316126) (lf 237595) (lf 237595)) (node (lf 1728707) (lf 1044920335097200652) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 8707754992490189996044) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 94568939094032)) (node (node (lf 303113) (lf 9371756733043346669614) (lf 303113) (lf 303113)) (node (lf 7449747527) (lf 1130531060825522212) (lf 7449747527) (lf 7449747527)) (node (lf 139104664330421) (lf 9076897045045469675542) (lf 139104664330421) (lf 139104664330421)) (lf 1008913531800387648))) (node (node (node (lf 4764852231) (lf 1135006070465789968) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759972) (lf 7822320312737077985344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 1108015261108060268) (lf 2056403) (lf 2056403)) (lf 1148555360443678942)) (node (node (lf 5435957263) (lf 9297978754052024352796) (lf 5435957263) (lf 5435957263)) (node (lf 9224227824150015983770) (lf 9372081014206750490710) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852630117) (lf 9002893888271801679880) (lf 7852630117) (lf 7852630117)) (lf 3178821)) (node (node (lf 10671546511) (lf 8264925065921484406828) (lf 10671546511) (lf 10671546511)) (node (lf 5839069255) (lf 1044920335231418382) (lf 5839069255) (lf 5839069255)) (node (lf 13503584176538450182190) (lf 8560027918612425900046) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 138549404860432)) (node (node (lf 8633859947400709554314) (lf 7822320302841473335342) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 1130531060959739942) (lf 14295916691) (lf 14295916691)) (node (lf 140204444672231) (lf 7674728330355460833316) (lf 140204444672231) (lf 140204444672231)) (lf 16913031292))) (node (node (node (lf 1140924423) (lf 1135012667535654928) (lf 1140924423) (lf 1140924423)) (node (lf 135802102669479) (lf 9150593972437638709312) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353181) (lf 8707493781512778776584) (lf 16980353181) (lf 16980353181)) (lf 3187075)) (node (node (lf 12147925139) (lf 6715389548831227346974) (lf 12147925139) (lf 12147925139)) (node (lf 16980091037) (lf 747682759421771784) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 9076861008551869251592) (lf 7449944167) (lf 7449944167)) (lf 3277145)) (node (node (lf 1351717) (lf 8265006130714777223212) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1062934734143586324) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973843152) (lf 8560181040999756775438) (lf 15973843152) (lf 15973843152)) (lf 13087637548)) (node (node (lf 3154436111) (lf 9298122879135705120814) (lf 3154436111) (lf 3154436111)) (node (lf 1098999269653364932) (lf 1130533261190987832) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150697582724241866934) (lf 7305739406784581795878) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1144037463741677664))))) (node (node (node (node (node (lf 155653) (lf 1144052854756982908) (lf 155653) (lf 155653)) (node (lf 131403384971431) (lf 9298276001523035996206) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653250196) (lf 891820488761327684) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440393833) (lf 8560172046994641551398) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13490004101) (lf 14227767312) (lf 13490004101) (lf 13490004101)) (node (lf 7010591510958326464662) (lf 9372081002112122585152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338079) (lf 6124958618387998687240) (lf 6510338079) (lf 6510338079)) (lf 3293443)) (node (node (lf 14295670933) (lf 7895981169550786134046) (lf 14295670933) (lf 14295670933)) (node (lf 4228309039) (lf 1130511267736879112) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 8559928838321111941132) (lf 7986798663) (lf 7986798663)) (lf 3539291)) (node (node (lf 125905692565637) (lf 7896107278036934131756) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 747682760361295894) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443662547) (lf 6789140490831622602772) (lf 16443662547) (lf 16443662547)) (lf 1144008874291871788))) (node (node (node (lf 7158066364012550996100) (lf 1144001175226662928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 532525) (lf 136351522422836) (lf 532525) (lf 532525)) (node (lf 9076798001593970114710) (lf 1062958374113345606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 9002902921859335503928) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9887652997286160605188) (lf 1144052852273938448) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8120705081) (lf 9372062992111659581512) (lf 8120705081) (lf 8120705081)) (node (lf 15101321425) (lf 8559964864919107715080) (lf 15101321425) (lf 15101321425)) (lf 3277077)) (node (node (lf 1237141) (lf 9297969747952281223198) (lf 1237141) (lf 1237141)) (node (lf 9371810785588483047582) (lf 1130481581190922252) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 136904835915977) (lf 8781388846397831544844) (lf 136904835915977) (lf 136904835915977)) (lf 3252619)) (node (node (lf 319525) (lf 9150593961442522431532) (lf 319525) (lf 319525)) (node (lf 128106595131529) (lf 747687708499165220) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905641320629) (lf 8781397859094644441110) (lf 136905641320629) (lf 136905641320629)) (lf 1116999922052169780))) (node (node (node (lf 13221601413) (lf 11677319184) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 117659958689846) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 1062977065811017832) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389566573) (lf 9076734941847163109446) (lf 8389566573) (lf 8389566573))) (node (node (lf 783713206178758790) (lf 8264925057125391384604) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548443) (lf 9298122900026426048596) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 9002758780282980319240) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 1269899) (lf 9150548917749667250206) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 1130537656284774412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980484331) (lf 9076861010750892507148) (lf 16980484331) (lf 16980484331)) (lf 107214597963792)) (node (node (lf 466953) (lf 9150404811357684154414) (lf 466953) (lf 466953)) (node (lf 12322848423588385046542) (lf 1107975678689460260) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9298262528114529304756) (lf 8560036937906308562980) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 1144021520621748288))) (node (node (node (lf 10134560903) (lf 954863182198259728) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1130538762373087342) (lf 1810525) (lf 1810525)) (lf 8523849849)) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (node (lf 8389107765) (lf 108862054031430) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 8781541966586139164680) (lf 15906709733) (lf 15906709733)) (lf 3342661)) (node (node (lf 1843359) (lf 98967589650476) (lf 1843359) (lf 1843359)) (node (lf 1035945575462789314) (lf 1130485979774369812) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17114718383) (lf 7674593210272011567118) (lf 17114718383) (lf 17114718383)) (lf 878297595452440606)) (node (node (lf 95119232770189) (lf 123156980039726) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1130537658029604902) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775308983) (lf 8781541981979301953572) (lf 136905775308983) (lf 136905775308983)) (lf 1008922877850550356)))) (node (node (node (node (lf 1138821) (lf 10469212176) (lf 1138821) (lf 1138821)) (node (lf 855780147877691534) (lf 7379562419573154644020) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839052823) (lf 1044942876092203076) (lf 5839052823) (lf 5839052823)) (node (lf 8121147449) (lf 8560226090190170095654) (lf 8121147449) (lf 8121147449))) (node (node (lf 5033271307) (lf 16912449552) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651826838) (lf 138551887888456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778271) (lf 8559928836122088685576) (lf 778271) (lf 778271)) (lf 3482023)) (node (node (lf 10256632915856606773254) (lf 7084333437505344225310) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8523341871) (lf 1130517864806744072) (lf 8523341871) (lf 8523341871)) (node (lf 15638257863) (lf 8781316788803793485836) (lf 15638257863) (lf 15638257863)) (lf 3178857)) (node (node (lf 1026919682161262724) (lf 123156845821996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 1130511268676403222) (lf 57729259970569) (lf 57729259970569)) (node (lf 16309182643) (lf 8560172037099036901396) (lf 16309182643) (lf 16309182643)) (lf 13087653934))) (node (node (node (lf 2483101701) (lf 864785690750451728) (lf 2483101701) (lf 2483101701)) (node (lf 1369129474180087824) (lf 9150539922645040398388) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 6510272585) (lf 1130537660177088582) (lf 6510272585) (lf 6510272585)) (node (lf 136905708437736) (lf 7674737355146901635140) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 85771370446980) (lf 9371657643955939688476) (lf 85771370446980) (lf 85771370446980)) (node (lf 12953526455) (lf 136353669906516) (lf 12953526455) (lf 12953526455)) (node (lf 876645) (lf 7231862342004387381256) (lf 876645) (lf 876645)) (lf 3375389)) (node (node (lf 12416376969) (lf 8265006123018195828766) (lf 12416376969) (lf 12416376969)) (node (lf 12953559225) (lf 747682759690207244) (lf 12953559225) (lf 12953559225)) (node (lf 1117020816129425608) (lf 8707610877302113878028) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3219847)) (node (node (lf 466983) (lf 9372062976718496792620) (lf 466983) (lf 466983)) (node (lf 8560226109437932765320) (lf 828752499644497956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104933028053) (lf 7674737329858134196246) (lf 139104933028053) (lf 139104933028053)) (lf 1116999922186387510))) (node (node (node (lf 7231862348606289805445) (lf 1116988373152940048) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973740197) (lf 139650191573046) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056413) (lf 1099005862830047336) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703804) (lf 9076861042636729712710) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 95668115988614) (lf 98966515908636) (lf 95668115988614) (lf 95668115988614)) (node (lf 1564827) (lf 9372062998708729348180) (lf 1564827) (lf 1564827)) (node (lf 1990851) (lf 8560117987306438590472) (lf 1990851) (lf 1990851)) (lf 3424565)) (node (node (lf 10537312397) (lf 9372062969021915398174) (lf 10537312397) (lf 10537312397)) (node (lf 125907571875973) (lf 1130494775464869902) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676909) (lf 7674521152677973508110) (lf 15906676909) (lf 15906676909)) (lf 1335312)) (node (node (lf 3154485291) (lf 105564793733166) (lf 3154485291) (lf 3154485291)) (node (lf 6510223377) (lf 882796796832153638) (lf 6510223377) (lf 6510223377)) (node (lf 66528440148023) (lf 7231952429390097743908) (lf 66528440148023) (lf 66528440148023)) (lf 963880284506996808))) (node (node (node (lf 11208351879) (lf 1135007169977434128) (lf 11208351879) (lf 11208351879)) (node (lf 93694038668630720082395158) (lf 7896161332227578953792) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369941) (lf 5534653800828964536328) (lf 8389369941) (lf 8389369941)) (lf 8523817025)) (node (node (lf 7748434236364146507923) (lf 139648446742556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 698136016694919176) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 8707800026287440527368) (lf 16443613413) (lf 16443613413)) (lf 3293511)) (node (node (lf 123158188507292) (lf 100067101294636) (lf 123158188507292) (lf 123158188507292)) (node (lf 1035945575395639430) (lf 1130511268542185492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960233) (lf 8560117990604973473806) (lf 16040960233) (lf 16040960233)) (lf 1135014319085289502)) (node (node (lf 1062952877763674276) (lf 7896161322331974303790) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 51132995510293) (lf 891813891691561016) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204310323415) (lf 8781587017975575740452) (lf 140204310323415) (lf 140204310323415)) (lf 1117010368419266646)))) (node (node (node (node (lf 1138823) (lf 774706000279355408) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 9150449850652492824628) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 1071964473856475204) (lf 135804116164807) (lf 135804116164807)) (node (lf 991349) (lf 9076861025044543668262) (lf 991349) (lf 991349))) (node (node (lf 13624254603) (lf 1135023662652096528) (lf 13624254603) (lf 13624254603)) (node (lf 3825655861) (lf 9298113886230101524552) (lf 3825655861) (lf 3825655861)) (node (lf 15101321375) (lf 9076437670186895654920) (lf 15101321375) (lf 15101321375)) (lf 3326217)) (node (node (lf 14429642899) (lf 7895990176750040891422) (lf 14429642899) (lf 14429642899)) (node (lf 12953575583) (lf 1130533257969762312) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 7674521151578461880332) (lf 16040911015) (lf 16040911015)) (lf 3309933)) (node (node (lf 88859811120685952352403462) (lf 7896161321232462676012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 1130517865746268182) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727597867093) (lf 6789140491931134230550) (lf 68727597867093) (lf 68727597867093)) (lf 1116999921649516590))) (node (node (node (lf 4630683653) (lf 963864884028997648) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 9298276004821570879540) (lf 12148170899) (lf 12148170899)) (node (lf 8120967253) (lf 1062963871671484496) (lf 8120967253) (lf 8120967253)) (node (lf 136905574121656) (lf 9002902928456405270596) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1171471) (lf 9150359765465805717532) (lf 1171471) (lf 1171471)) (node (lf 136902151184565) (lf 139652339056726) (lf 136902151184565) (lf 136902151184565)) (node (lf 942187) (lf 8707601867903835865096) (lf 942187) (lf 942187)) (lf 3522845)) (node (node (lf 1515657) (lf 9298059819944828796958) (lf 1515657) (lf 1515657)) (node (lf 1614019) (lf 891797947766325260) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 8560172032700990390284) (lf 15906726059) (lf 15906726059)) (lf 3473791)) (node (node (lf 7046897703) (lf 8264952088618760306734) (lf 7046897703) (lf 7046897703)) (node (lf 15772246155) (lf 891802894427799588) (lf 15772246155) (lf 15772246155)) (node (lf 136905641074869) (lf 9076734915458884042774) (lf 136905641074869) (lf 136905641074869)) (lf 13087801408))) (node (node (node (lf 4764803079) (lf 12080021520) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025317) (lf 9372062982216054931510) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056415) (lf 1130534364192292972) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 9076897090125446414440) (lf 2089087) (lf 2089087))) (node (node (lf 44531361898509) (lf 100066027552796) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056371) (lf 9371954913417183887446) (lf 2056371) (lf 2056371)) (node (lf 7315726437) (lf 8560172030501967134728) (lf 7315726437) (lf 7315726437)) (lf 3506491)) (node (node (lf 10551960965571011592206) (lf 95669054717996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 1130512367651176462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 7231862345302922264590) (lf 1957999) (lf 1957999)) (lf 123156241842192)) (node (node (lf 11745452171) (lf 9150449847353957941294) (lf 11745452171) (lf 11745452171)) (node (lf 15034097864) (lf 936839992360697894) (lf 15034097864) (lf 15034097864)) (node (lf 140204444672243) (lf 8707691955289546227748) (lf 140204444672243) (lf 140204444672243)) (lf 14362894422))) (node (node (node (lf 13356032135) (lf 954868679756480528) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669491) (lf 8265105220901695832128) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980386013) (lf 7305541231908302716936) (lf 16980386013) (lf 16980386013)) (lf 8389402689)) (node (node (lf 10182981046450943836164) (lf 9371954881531346681884) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091061) (lf 1130485978969063432) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 8781695088973470040072) (lf 16443547813) (lf 16443547813)) (lf 3424599)) (node (node (lf 1368227) (lf 105564659515436) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 1130517865612050452) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857723298000) (lf 7674728318260832927758) (lf 130857723298000) (lf 130857723298000)) (lf 900814494413422636)) (node (node (lf 1062952877763625100) (lf 9371900848231422787630) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134705007206597) (lf 1044936279022436408) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372063017957968363734) (lf 9003056033251550101540) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1135030262339436640)))) (node (node (node (node (lf 1204363) (lf 954849988058529808) (lf 1204363) (lf 1204363)) (node (lf 3154485265) (lf 9298059832039456702516) (lf 3154485265) (lf 3154485265)) (node (lf 999917328870719638) (lf 936857584546742342) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 991337) (lf 9002893914660080746552) (lf 991337) (lf 991337))) (node (node (lf 1155085) (lf 1135030259721961488) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 9150593976835685220424) (lf 8120639543) (lf 8120639543)) (node (lf 1843297) (lf 9002677715489687502856) (lf 1843297) (lf 1843297)) (lf 3375377)) (node (node (lf 14429905047) (lf 9371729702649489375262) (lf 14429905047) (lf 14429905047)) (node (lf 17114325175) (lf 1130537656016338952) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 7305649320498383061004) (lf 1908841) (lf 1908841)) (lf 3482023)) (node (node (lf 1035927981531652258) (lf 8265105209906579554348) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455614601) (lf 1071941933532561430) (lf 114912455614601) (lf 114912455614601)) (node (lf 112434676557187077582389332) (lf 9076536757075279380502) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 900827139937992756))) (node (node (node (lf 11074084997) (lf 1144008871808172048) (lf 11074084997) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 8265006136212335362102) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549304248285167688) (lf 1098992668690514000) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 2089211) (lf 9076861041537218084932) (lf 2089211) (lf 2089211))) (node (node (lf 25840603750411) (lf 7379481341585722294300) (lf 25840603750411) (lf 25840603750411)) (node (lf 94905178124558540946620442) (lf 138555109113976) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990885) (lf 7305658325498614562824) (lf 1990885) (lf 1990885)) (lf 3473695)) (node (node (lf 253979) (lf 139648580960286) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 1130531059214909452) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 8560226075896518934540) (lf 1941613) (lf 1941613)) (lf 95668450738192)) (node (node (lf 860197) (lf 7084369475098456277038) (lf 860197) (lf 860197)) (node (lf 5436399631) (lf 1062939682415673380) (lf 5436399631) (lf 5436399631)) (node (lf 9298276040563618513108) (lf 6789149506826970382372) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1116999922857476160))) (node (node (node (lf 2617434119) (lf 1144013269854748688) (lf 2617434119) (lf 2617434119)) (node (lf 9002857885867424759956) (lf 8265042170506912530496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 1130538762238869612) (lf 1728667) (lf 1728667)) (lf 1148555360443678910)) (node (node (lf 1140957193) (lf 9371765730346996776988) (lf 1140957193) (lf 1140957193)) (node (lf 1548349) (lf 9298276029010826690656) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 9076680864566774104072) (lf 7315693637) (lf 7315693637)) (lf 3195205)) (node (node (lf 12819095695) (lf 9150368781461153497132) (lf 12819095695) (lf 12819095695)) (node (lf 98531217821732469624815622) (lf 1130531059349127182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718443) (lf 8781388847497343172622) (lf 17114718443) (lf 17114718443)) (lf 139648916504592)) (node (node (lf 1417261) (lf 7896107279136445759534) (lf 1417261) (lf 1417261)) (node (lf 16309215443) (lf 1062940781927301158) (lf 16309215443) (lf 16309215443)) (node (lf 140204444672215) (lf 8560172045895129923620) (lf 140204444672215) (lf 140204444672215)) (lf 17047249022))) (node (node (node (lf 40133315338245) (lf 1144019866924613648) (lf 40133315338245) (lf 40133315338245)) (node (lf 135801968418983) (lf 9298167925027583557696) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232471708) (lf 8781280757807751200776) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3195139)) (node (node (lf 10537312389) (lf 7084324430306089467934) (lf 10537312389) (lf 10537312389)) (node (lf 9298023808193998979228) (lf 1130494775062216712) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7986815079) (lf 9076870015751124008968) (lf 7986815079) (lf 7986815079)) (lf 3293529)) (node (node (lf 3557138469) (lf 9150449846254446313516) (lf 3557138469) (lf 3557138469)) (node (lf 7047028807) (lf 1130533258775068692) (lf 7047028807) (lf 7047028807)) (node (lf 15973810384) (lf 8560226076996030562318) (lf 15973810384) (lf 15973810384)) (lf 1008900885470511148)) (node (node (lf 7449468967) (lf 9371909855430677545006) (lf 7449468967) (lf 7449468967)) (node (lf 990909030104334484) (lf 1071957876786708536) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9372063017957162926262) (lf 7674674288259443916838) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1135043456478969976))))) (node (node (node (node (node (lf 155655) (lf 1144052856904466556) (lf 155655) (lf 155655)) (node (lf 105015105872015) (lf 9372062977818008420398) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 1130512371275055172) (lf 1761367) (lf 1761367)) (node (lf 8121147509) (lf 8707745999584586399782) (lf 8121147509) (lf 8121147509))) (node (node (lf 109960357789828) (lf 14362001424) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925158) (lf 116561655005256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 7231763262812585050120) (lf 778327) (lf 778327)) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 9150359766565317345310) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309023) (lf 891797947497889800) (lf 4228309023) (lf 4228309023)) (node (lf 6912794663) (lf 5534689831825006821388) (lf 6912794663) (lf 6912794663)) (lf 3318163)) (node (node (lf 810742502000967812) (lf 8265042159511796252716) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 1130494776001740822) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443662515) (lf 7305649324896429572116) (lf 16443662515) (lf 16443662515)) (lf 1144021519279570988))) (node (node (node (lf 1089541) (lf 783720896249823248) (lf 1089541) (lf 1089541)) (node (lf 368657) (lf 138550545711156) (lf 368657) (lf 368657)) (node (lf 6510272597) (lf 1130533262130511942) (lf 6510272597) (lf 6510272597)) (node (lf 136905775554745) (lf 9076689898154307928120) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 95118293049483) (lf 86871887822876) (lf 95118293049483) (lf 95118293049483)) (node (lf 106115288719541) (lf 9372081006510169096264) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305041) (lf 8781325793804024987656) (lf 15101305041) (lf 15101305041)) (lf 3162391)) (node (node (lf 10134659209) (lf 7379517371482252951582) (lf 10134659209) (lf 10134659209)) (node (lf 1581121) (lf 698139315498287116) (lf 1581121) (lf 1581121)) (node (lf 16712016101) (lf 9002749775282748817420) (lf 16712016101) (lf 16712016101)) (lf 3277175)) (node (node (lf 3825524773) (lf 9298167914032467279916) (lf 3825524773) (lf 3825524773)) (node (lf 128107132035209) (lf 1130494776941264932) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104664576213) (lf 7305739397988488773654) (lf 139104664576213) (lf 139104664576213)) (lf 1135006073083625524))) (node (node (node (lf 11074183301) (lf 954858784151683088) (lf 11074183301) (lf 11074183301)) (node (lf 93089501971846011145191444) (lf 123157516910646) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827037) (lf 1130533264412213352) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 8707908146763358076998) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86871016292486) (lf 9150368772665060474908) (lf 86871016292486) (lf 86871016292486)) (node (lf 2056381) (lf 9150593983432754987092) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 7231952413996934955016) (lf 1892547) (lf 1892547)) (lf 3244337)) (node (node (lf 33537050976269) (lf 9371909846634584522782) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565910645915652) (lf 698139315632504846) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726061) (lf 6051198666989325418510) (lf 15906726061) (lf 15906726061)) (lf 105564055535632)) (node (node (lf 860217) (lf 9297978763947629002798) (lf 860217) (lf 860217)) (node (lf 12322920488879407022094) (lf 1130538757407031332) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 9298276040562678857908) (lf 8707610890496253411364) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 13422362659))) (node (node (node (lf 11208302727) (lf 963870381587218448) (lf 11208302727) (lf 11208302727)) (node (lf 31339772698647) (lf 136352327729216) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321749) (lf 1130538762775740532) (lf 6510321749) (lf 6510321749)) (lf 8523849825)) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 130852286586990) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 9002902895471056437256) (lf 16443580645) (lf 16443580645)) (lf 3162439)) (node (node (lf 1581213) (lf 9150395803058917769260) (lf 1581213) (lf 1581213)) (node (lf 963880284776317062) (lf 747682760227078164) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 140203773485231) (lf 8560036925811680657422) (lf 140203773485231) (lf 140203773485231)) (lf 900827138461597726)) (node (node (lf 130303739125901) (lf 136351119769646) (lf 130303739125901) (lf 130303739125901)) (node (lf 7852433477) (lf 1130538757541249062) (lf 7852433477) (lf 7852433477)) (node (lf 140204310421719) (lf 9076689887159191650340) (lf 140204310421719) (lf 140204310421719)) (lf 1117009268907638868)))) (node (node (node (node (lf 1204357) (lf 1116978477548142608) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260774) (lf 105565196386356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7986667543) (lf 1130531062973005892) (lf 7986667543) (lf 7986667543)) (node (lf 8121147497) (lf 8707908129171172032550) (lf 8121147497) (lf 8121147497))) (node (node (lf 5033287691) (lf 17046683664) (lf 5033287691) (lf 5033287691)) (node (lf 9076653868811560468630) (lf 139651399532616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523603999) (lf 8707502788712033533960) (lf 8523603999) (lf 8523603999)) (lf 3178761)) (node (node (lf 10256777031044682629126) (lf 7379481342685233922078) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8523341855) (lf 1044920334828765192) (lf 8523341855) (lf 8523341855)) (node (lf 15638257831) (lf 6051207673089068548108) (lf 15638257831) (lf 15638257831)) (lf 3211625)) (node (node (lf 8412526040113556504708) (lf 136350985551916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 891797948437413910) (lf 7047094345) (lf 7047094345)) (node (lf 9224480056519836713138) (lf 8707754996888236507156) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 954870335063883822))) (node (node (node (lf 4630585349) (lf 900814488306286608) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 9150548929844295155764) (lf 3691421747) (lf 3691421747)) (node (lf 8120967255) (lf 1130538759688732742) (lf 8120967255) (lf 8120967255)) (node (lf 136905708437688) (lf 8560181070686570725444) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 94567463469188) (lf 94568469331996) (lf 94567463469188) (lf 94567463469188)) (node (lf 136902151184567) (lf 138552693194836) (lf 136902151184567) (lf 136902151184567)) (node (lf 942181) (lf 7305649318299359805448) (lf 942181) (lf 942181)) (lf 3391773)) (node (node (lf 1220745) (lf 9150449838557864919070) (lf 1220745) (lf 1220745)) (node (lf 106115624304824) (lf 1130494775330652172) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449976939) (lf 8560117989505461846028) (lf 7449976939) (lf 7449976939)) (lf 3391869)) (node (node (lf 319497) (lf 9372080991117006307372) (lf 319497) (lf 319497)) (node (lf 1044945627757707400) (lf 882795697320525860) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104933028021) (lf 8560181045397803286550) (lf 139104933028021) (lf 139104933028021)) (lf 1144021519950659638))) (node (node (node (lf 1105927) (lf 1135002771930857488) (lf 1105927) (lf 1105927)) (node (lf 134702322573477) (lf 9150593966940080570422) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 1130537662458789992) (lf 1810587) (lf 1810587)) (node (lf 1139548161054572732) (lf 9076897071433748742214) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 783713206178758790) (lf 8264952078723155656732) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056383) (lf 9372081013107238862932) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 8707691939896383438856) (lf 1990819) (lf 1990819)) (lf 3408183)) (node (node (lf 8117414155484147122316) (lf 9372080983420424912926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276696404162) (lf 828747553117241358) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16980484269) (lf 8781325797102559870990) (lf 16980484269) (lf 16980484269)) (lf 1597456)) (node (node (lf 11745468587) (lf 7822284274044454305838) (lf 11745468587) (lf 11745468587)) (node (lf 53331750363153) (lf 1130511269750145062) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975031351) (lf 7305739405685070168100) (lf 69826975031351) (lf 69826975031351)) (lf 1008916280780783688))) (node (node (node (lf 13355835527) (lf 1144014369366392848) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 9150539929242110165056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 6051162634893771505672) (lf 6241820701) (lf 6241820701)) (lf 8523620417)) (node (node (lf 1220629) (lf 8265096193911231774748) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 698139315229851656) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 9002947931467330224136) (lf 15906676933) (lf 15906676933)) (lf 3342663)) (node (node (lf 303139) (lf 8264961094718503436332) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 891797948303196180) (lf 1646665) (lf 1646665)) (node (lf 16040960209) (lf 9002839848374808018958) (lf 16040960209) (lf 16040960209)) (lf 783720904101576748)) (node (node (lf 1062944631225090188) (lf 8265096203806836424750) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 1130512370469748792) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310323383) (lf 9002947946860493013028) (lf 140204310323383) (lf 140204310323383)) (lf 1144031966183538774)))) (node (node (node (node (lf 1204359) (lf 783713199668314128) (lf 1204359) (lf 1204359)) (node (lf 8781505959233624260750) (lf 9298023803242437673012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068487) (lf 1130534361507938372) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131065) (lf 7305793459875714990136) (lf 8121131065) (lf 8121131065))) (node (node (lf 11476787339) (lf 1144030862041055248) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136309) (lf 9371900862525073948744) (lf 66524279136309) (lf 66524279136309)) (node (lf 17114587351) (lf 7231790284410349322248) (lf 17114587351) (lf 17114587351)) (lf 3195149)) (node (node (lf 12282224791) (lf 8264925058224903012382) (lf 12282224791) (lf 12282224791)) (node (lf 17114341567) (lf 1071941932593037320) (lf 17114341567) (lf 17114341567)) (node (lf 16577781959) (lf 8559964867118130970636) (lf 16577781959) (lf 16577781959)) (lf 3244399)) (node (node (lf 100617059360903) (lf 9150539918246993887276) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 1044920335768289302) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727597867061) (lf 7305649325995941199894) (lf 68727597867061) (lf 68727597867061)) (lf 1135002774548742190))) (node (node (node (lf 4630814725) (lf 1008900880973791248) (lf 4630814725) (lf 4630814725)) (node (lf 16308936883) (lf 9372062981116543303732) (lf 16308936883) (lf 16308936883)) (node (lf 8120967241) (lf 1130533262801600592) (lf 8120967241) (lf 8120967241)) (node (lf 1024123) (lf 8560226106682844512324) (lf 1024123) (lf 1024123))) (node (node (lf 25840603766799) (lf 9297933718055750565916) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622837) (lf 136354475212896) (lf 16711622837) (lf 16711622837)) (node (lf 106994141370981130044981282) (lf 9002749773083725561864) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 101165137297544) (lf 123155906297886) (lf 101165137297544) (lf 101165137297544)) (node (lf 1630403) (lf 1130512367516958732) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 7674737324360576057356) (lf 16040943819) (lf 16040943819)) (lf 3506559)) (node (node (lf 7046750217) (lf 9150395804158429397038) (lf 7046750217) (lf 7046750217)) (node (lf 128656485138570) (lf 1130512369127571492) (lf 128656485138570) (lf 128656485138570)) (node (lf 139104664461525) (lf 9076843001849941131286) (lf 139104664461525) (lf 139104664461525)) (lf 963877535526600768))) (node (node (node (lf 1543626759) (lf 954862082686615568) (lf 1543626759) (lf 1543626759)) (node (lf 134702322458773) (lf 9372080996614564446262) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 1099008061853302892) (lf 1826971) (lf 1826971)) (node (lf 8523800687) (lf 9076870070726705397868) (lf 8523800687) (lf 8523800687))) (node (node (lf 1140973577) (lf 8264961085922410414108) (lf 1140973577) (lf 1140973577)) (node (lf 1400987) (lf 9298276023513268551766) (lf 1400987) (lf 1400987)) (node (lf 7852597349) (lf 8707745983091911983112) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 10551960982613777399830) (lf 7822203208151649861676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276495052932) (lf 936833944174329870) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960495) (lf 7305649321597894688782) (lf 7449960495) (lf 7449960495)) (lf 123158389325840)) (node (node (lf 15772016811) (lf 9298023799943902789678) (lf 15772016811) (lf 15772016811)) (node (lf 14430150867) (lf 1130517866820010022) (lf 14430150867) (lf 14430150867)) (node (lf 136905775538391) (lf 9076626836764408348708) (lf 136905775538391) (lf 136905775538391)) (lf 15033983072))) (node (node (node (lf 7305658333200028598407) (lf 1008911876090232848) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802505339063) (lf 9150548936441364922432) (lf 135802505339063) (lf 135802505339063)) (node (lf 16980353237) (lf 7674476113383164837896) (lf 16980353237) (lf 16980353237)) (lf 8120967233)) (node (node (lf 10182981059645083369476) (lf 9298275991627431346204) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12684992669) (lf 738675560167014408) (lf 12684992669) (lf 12684992669)) (node (lf 15369543845) (lf 9003056017858387312648) (lf 15369543845) (lf 15369543845)) (lf 3178841)) (node (node (lf 1400995) (lf 7822284272944942678060) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 1044920335634071572) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973843176) (lf 8560172033800502018062) (lf 15973843176) (lf 15973843176)) (lf 900827139401121836)) (node (node (lf 1433647) (lf 8265105211006091182126) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 1130531062167699512) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372063017957968363702) (lf 9076843009546522525732) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1135030264486920288)))) (node (node (node (node (lf 1335435) (lf 1008893184392282128) (lf 1335435) (lf 1335435)) (node (lf 532527) (lf 9371846808334429126708) (lf 532527) (lf 532527)) (node (lf 1108007568553951382) (lf 1130517868967493702) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121032761) (lf 7674737348549831868472) (lf 8121032761) (lf 8121032761))) (node (node (lf 24740957888523) (lf 1144037459110920208) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362543157) (lf 9298167929425630068808) (lf 4362543157) (lf 4362543157)) (node (lf 6510338129) (lf 7231799291609604079624) (lf 6510338129) (lf 6510338129)) (lf 3408145)) (node (node (lf 118209782145171) (lf 98966650126366) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226783) (lf 1107970729612066824) (lf 12819226783) (lf 12819226783)) (node (lf 13282196222757368004680) (lf 7674584201973245181964) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309941)) (node (node (lf 1035923583015338118) (lf 9150548925446248644652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 1130534358420930582) (lf 128106595147913) (lf 128106595147913)) (node (lf 112434528969722038816768052) (lf 6789149499130388987926) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 13087703092))) (node (node (node (lf 13221568645) (lf 819750793317302288) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (node (lf 1549304248956272712) (lf 1130537660848177232) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 2056435) (lf 8560226107782356140102) (lf 2056435) (lf 2056435))) (node (node (lf 2080497675) (lf 95667980976156) (lf 2080497675) (lf 2080497675)) (node (lf 1564861) (lf 139654620758136) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 7674593206973476683784) (lf 1876163) (lf 1876163)) (lf 3490079)) (node (node (lf 1286299) (lf 7896161313535881281566) (lf 1286299) (lf 1286299)) (node (lf 11953940565910847266882) (lf 1062934733606715404) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1639378441399517284) (lf 8707908114877520871436) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 107214061027344)) (node (node (lf 3825508361) (lf 100067235512366) (lf 3825508361) (lf 3825508361)) (node (lf 6376005647) (lf 1130533259848810532) (lf 6376005647) (lf 6376005647)) (node (lf 9298276040563618513076) (lf 7231871364596804927524) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1135012670153392192))) (node (node (node (lf 4764917767) (lf 864791188308672528) (lf 4764917767) (lf 4764917767)) (node (lf 9002839869819446395028) (lf 9371846814931498893376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 1099009161364930670) (lf 2056395) (lf 2056395)) (lf 1148555360443547838)) (node (node (lf 5435957261) (lf 105563585773596) (lf 5435957261) (lf 5435957261)) (node (lf 4362575925) (lf 9372063005305799114848) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 7674737322161552801800) (lf 7315693605) (lf 7315693605)) (lf 3227973)) (node (node (lf 8191210140077751713934) (lf 9297942734051098345516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023060679) (lf 1062934733740933134) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943791) (lf 9076536752677232869390) (lf 16040943791) (lf 16040943791)) (lf 139651063988240)) (node (node (lf 3020201997) (lf 8265042160611307880494) (lf 3020201997) (lf 3020201997)) (node (lf 14430134419) (lf 1130533259983028262) (lf 14430134419) (lf 14430134419)) (node (lf 140204444672183) (lf 7674737337554715590692) (lf 140204444672183) (lf 140204444672183)) (lf 963886874261880867))) (node (node (node (lf 4899086345) (lf 13422362640) (lf 4899086345) (lf 4899086345)) (node (lf 105015642742935) (lf 9371954901322555981888) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338135) (lf 9076428662987640897544) (lf 6510338135) (lf 6510338135)) (lf 3219847)) (node (node (lf 12147990677) (lf 7379472335485979164702) (lf 12147990677) (lf 12147990677)) (node (lf 1564735) (lf 828747552714588168) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 7231763265011608305676) (lf 7047274567) (lf 7047274567)) (lf 3342681)) (node (node (lf 88255274414894044026257412) (lf 9298023798844391161900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528713) (lf 1071941933398343700) (lf 4899528713) (lf 4899528713)) (node (lf 15839592656) (lf 9076734911060837531662) (lf 15839592656) (lf 15839592656)) (lf 1116987276527599660)) (node (node (lf 7449468943) (lf 9150593962542034059310) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269653364884) (lf 1130534360702631992) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372058511608756486326) (lf 8560118003799113007142) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1135043458626453624))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783712100156669968) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131404458746023) (lf 9372080992216517935150) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839151127) (lf 936856485035114564) (lf 5839151127) (lf 5839151127)) (node (lf 8121147497) (lf 8560181054193896308774) (lf 8121147497) (lf 8121147497))) (node (node (lf 1006739467) (lf 15033171984) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 117661166649416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054815) (lf 7305550239107557474312) (lf 6376054815) (lf 6376054815)) (lf 3326211)) (node (node (lf 1237015) (lf 9297933719155262193694) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 1130512367248523272) (lf 8523341879) (lf 8523341879)) (node (lf 16040927463) (lf 7231790286609372577804) (lf 16040927463) (lf 16040927463)) (lf 3514795)) (node (node (lf 1026919682631049378) (lf 116559775957036) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047028805) (lf 828747553654112278) (lf 7047028805) (lf 7047028805)) (node (lf 16577880275) (lf 7674584206371291693076) (lf 16577880275) (lf 16577880275)) (lf 864786796906020910))) (node (node (node (lf 872488965) (lf 810742494416699408) (lf 872488965) (lf 872488965)) (node (lf 4362444817) (lf 139650057355316) (lf 4362444817) (lf 4362444817)) (node (lf 5839167561) (lf 1130534361642156102) (lf 5839167561) (lf 5839167561)) (node (lf 136905775456441) (lf 8560226100085774745656) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 95118293049477) (lf 8264852999531353325596) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416639157) (lf 117661971955796) (lf 12416639157) (lf 12416639157)) (node (lf 123709958095056) (lf 6125057697579801018376) (lf 123709958095056) (lf 123709958095056)) (lf 3277079)) (node (node (lf 1237129) (lf 7379562407478526738462) (lf 1237129) (lf 1237129)) (node (lf 532537) (lf 1130484879725854732) (lf 532537) (lf 532537)) (node (lf 15638241481) (lf 7305658327697637818380) (lf 15638241481) (lf 15638241481)) (lf 3449251)) (node (node (lf 2617548809) (lf 9371954890327439704108) (lf 2617548809) (lf 2617548809)) (node (lf 1044949476249747652) (lf 828752495148040219) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104664576181) (lf 8560117995003019984918) (lf 139104664576181) (lf 139104664576181)) (lf 1144021519816441908))) (node (node (node (lf 13221666949) (lf 963865983540641808) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337380) (lf 136351656640566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810643) (lf 1071984265065775208) (lf 1810643) (lf 1810643)) (node (lf 139104664527037) (lf 9076843028238220197958) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 95667109314694) (lf 9297942725255005323292) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564851) (lf 9298167936022699835476) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 7305739390291907379208) (lf 1990891) (lf 1990891)) (lf 3162419)) (node (node (lf 10478164998020038606868) (lf 9298167906335885885470) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377215173) (lf 738675560569667598) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104127639725) (lf 6051207674188580175886) (lf 139104127639725) (lf 139104127639725)) (lf 109962102112272)) (node (node (lf 860169) (lf 9371765740242601426990) (lf 860169) (lf 860169)) (node (lf 1712209) (lf 828753601303609382) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 9002758795676143108132) (lf 2023543) (lf 2023543)) (lf 13423370312))) (node (node (node (lf 13355786375) (lf 1008906378532012048) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508503) (lf 138551351017536) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389402717) (lf 5239505895649074839560) (lf 8389402717) (lf 8389402717)) (lf 8523849793)) (node (node (lf 12013707411) (lf 136349911810076) (lf 12013707411) (lf 12013707411)) (node (lf 8389107741) (lf 698134917183275016) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 9076689871766028861448) (lf 15638241477) (lf 15638241477)) (lf 3211591)) (node (node (lf 1843357) (lf 9297969755648862617644) (lf 1843357) (lf 1843357)) (node (lf 1035937878814244998) (lf 828747553519894548) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203773452463) (lf 8781397854696597929998) (lf 140203773452463) (lf 140203773452463)) (lf 963877533244899358)) (node (node (lf 130303739076749) (lf 138550143057966) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704818709) (lf 882806692436803640) (lf 5704818709) (lf 5704818709)) (node (lf 140204310421687) (lf 8560226089090658467876) (lf 140204310421687) (lf 140204310421687)) (lf 1135023667417153620)))) (node (node (node (node (lf 1335429) (lf 1134992876326060048) (lf 1335429) (lf 1335429)) (node (lf 1071952929991475342) (lf 7822284277342989189172) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 1062957274601717828) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147449) (lf 9003056034351061729318) (lf 8121147449) (lf 8121147449))) (node (node (lf 9597722763) (lf 1008922871206674448) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 7896161336625625464904) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 8781289765007005958152) (lf 15101321431) (lf 15101321431)) (lf 3211529)) (node (node (lf 10256777044238822162438) (lf 95668115193886) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953575607) (lf 1130531058946473992) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 6124994649384040972300) (lf 16577847527) (lf 16577847527)) (lf 3309929)) (node (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 5436416009) (lf 1130512368188047382) (lf 5436416009) (lf 5436416009)) (node (lf 2007157) (lf 9076861015148939018260) (lf 2007157) (lf 2007157)) (lf 1008901984982138926))) (node (node (node (lf 1409392645) (lf 11543085072) (lf 1409392645) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 9150593965840568942644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120885321) (lf 1044949473161969744) (lf 8120885321) (lf 8120885321)) (node (lf 1121531563521933496) (lf 8707755023276515573828) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 94568470126730) (lf 7822194192156302082076) (lf 94568470126730) (lf 94568470126730)) (node (lf 16711622839) (lf 139652204838996) (lf 16711622839) (lf 16711622839)) (node (lf 827427) (lf 7674584199774221926408) (lf 827427) (lf 827427)) (lf 3440925)) (node (node (lf 1515669) (lf 109961766567966) (lf 1515669) (lf 1515669)) (node (lf 565315) (lf 828747552983023628) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 7305793435686459179020) (lf 16040960235) (lf 16040960235)) (lf 3416479)) (node (node (lf 860199) (lf 98967723868206) (lf 860199) (lf 860199)) (node (lf 1044949476249747592) (lf 891802890870751259) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905641205973) (lf 8707754997987748134934) (lf 136905641205973) (lf 136905641205973)) (lf 900827140743299136))) (node (node (node (lf 1543577607) (lf 1144009971319816208) (lf 1543577607) (lf 1543577607)) (node (lf 103916265447589) (lf 9298167919530025418806) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827027) (lf 1130538761970434152) (lf 1827027) (lf 1827027)) (node (lf 1139548160517701820) (lf 9076861048134287851600) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 9346855575561) (lf 9297969746852769595420) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466539) (lf 9150593984532266614870) (lf 1466539) (lf 1466539)) (node (lf 8929278100447367282850) (lf 7305793433487435923464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567)) (node (node (lf 1302559) (lf 7084333445201925619756) (lf 1302559) (lf 1302559)) (node (lf 954873085387358340) (lf 1130504671069667342) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139104127590573) (lf 6125057700878335901710) (lf 139104127590573) (lf 139104127590573)) (lf 116561319460880)) (node (node (lf 11611234443) (lf 7896071250339426730030) (lf 11611234443) (lf 11611234443)) (node (lf 1513262256791027728) (lf 891803996086911014) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 113039213253971786519593014) (lf 7674674287159932289060) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 1135017070347386952))) (node (node (node (lf 11208417415) (lf 900825483422728208) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730988573316399126) (lf 9298113881832055013440) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369885) (lf 6124949611188743929864) (lf 8389369885) (lf 8389369885)) (lf 8389599329)) (node (node (lf 46731190509587) (lf 9298113862040845713436) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980123837) (lf 1130484879457419272) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 9076734907762302648328) (lf 15906676901) (lf 15906676901)) (lf 3457359)) (node (node (lf 319523) (lf 9150404810258172526636) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 1130512368053829652) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927441) (lf 9076626824669780443150) (lf 16040927441) (lf 16040927441)) (lf 878297596391964716)) (node (node (lf 1062952877763674252) (lf 9150539919346505515054) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704470319301) (lf 936849887965347896) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 9076734923155465437220) (lf 140204310192311) (lf 140204310192311)) (lf 1117015863829921888)))) (node (node (node (node (lf 1335431) (lf 864777994168942608) (lf 1335431) (lf 1335431)) (node (lf 385069) (lf 109963242962996) (lf 385069) (lf 385069)) (node (lf 135804116066455) (lf 1130537660042870852) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131113) (lf 7674728341350577111096) (lf 8121131113) (lf 8121131113))) (node (node (lf 13624270987) (lf 1117010363385823248) (lf 13624270987) (lf 13624270987)) (node (lf 4362543159) (lf 8265105225299742343240) (lf 4362543159) (lf 4362543159)) (node (lf 14967038111) (lf 7674512142180183867400) (lf 14967038111) (lf 14967038111)) (lf 3244301)) (node (node (lf 14429708439) (lf 9150368773764572102686) (lf 14429708439) (lf 14429708439)) (node (lf 12819292335) (lf 1130534357481406472) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 6125057699778824273932) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 127005875364007) (lf 9298113870836938735660) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 1130531059885998102) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528305913909) (lf 7674584207470803320854) (lf 66528305913909) (lf 66528305913909)) (lf 1135014320159031342))) (node (node (node (lf 9463472261) (lf 1116987273641295888) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 9372080995515052818484) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054145634376) (lf 1071971070926241872) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1040507) (lf 9002947964452679057476) (lf 1040507) (lf 1040507))) (node (node (lf 2080514063) (lf 9371720694350722990108) (lf 2080514063) (lf 2080514063)) (node (lf 16711688377) (lf 138553498501216) (lf 16711688377) (lf 16711688377)) (node (lf 1892581) (lf 6789149491433807593480) (lf 1892581) (lf 1892581)) (lf 3408159)) (node (node (lf 1269787) (lf 136350046027806) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 936833944040112140) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 8560181039900245147660) (lf 16040943787) (lf 16040943787)) (lf 107212987154448)) (node (node (lf 466981) (lf 9297969756748374245422) (lf 466981) (lf 466981)) (node (lf 5436432399) (lf 1044925283906158628) (lf 5436432399) (lf 5436432399)) (node (lf 139104664461493) (lf 9076861016248450646038) (lf 139104664461493) (lf 139104664461493)) (lf 1008911880586788928))) (node (node (node (lf 2617368583) (lf 1116991671687872528) (lf 2617368583) (lf 2617368583)) (node (lf 6936804533563976614036) (lf 109964048269376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728715) (lf 1130537662727225452) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 9076897092324469669996) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 44531361898505) (lf 9150404801462079504412) (lf 44531361898505) (lf 44531361898505)) (node (lf 2056363) (lf 9372062999808240975958) (lf 2056363) (lf 2056363)) (node (lf 7047258181) (lf 8781532959386884407304) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 10551960982613777399822) (lf 7895990184446622285868) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 1130517865209397262) (lf 1630279) (lf 1630279)) (node (lf 8523735087) (lf 7674584203072756809742) (lf 8523735087) (lf 8523735087)) (lf 136352529055760)) (node (node (lf 15771984011) (lf 9371810776238875213870) (lf 15771984011) (lf 15771984011)) (node (lf 16309199059) (lf 1044926383417786406) (lf 16309199059) (lf 16309199059)) (node (lf 136905775538359) (lf 7305793448880598712356) (lf 136905775538359) (lf 136905775538359)) (lf 16644595832))) (node (node (node (lf 1122313) (lf 1116998268757737488) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 9371909865326282195008) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 8559919828922833928200) (lf 14832803997) (lf 14832803997)) (lf 3162371)) (node (node (lf 10537312403) (lf 6420241643651337650206) (lf 10537312403) (lf 10537312403)) (node (lf 16980091053) (lf 1130493675550572552) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 9076842994153359736840) (lf 1892455) (lf 1892455)) (lf 3211609)) (node (node (lf 1466531) (lf 7896071249239915102252) (lf 1466531) (lf 1466531)) (node (lf 5436416071) (lf 1130531059751780372) (lf 5436416071) (lf 5436416071)) (node (lf 130857723298000) (lf 7674737325460087685134) (lf 130857723298000) (lf 130857723298000)) (lf 11544059948)) (node (node (lf 3154468903) (lf 9150548926545760272430) (lf 3154468903) (lf 3154468903)) (node (lf 134704470204565) (lf 1062950677531951160) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372063017957968232630) (lf 9076861023945032040484) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1144037461594194016)))) (node (node (node (node (lf 1597579) (lf 1116979577059786768) (lf 1597579) (lf 1597579)) (node (lf 385041) (lf 116560312827956) (lf 385041) (lf 385041)) (node (lf 1108003719927611542) (lf 1044943975603830854) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 991289) (lf 8560181064089500958776) (lf 991289) (lf 991289))) (node (node (lf 24740957921293) (lf 1135043453861691408) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524816023605) (lf 9371954905720602493000) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321745) (lf 7305586267904576503816) (lf 6510321745) (lf 6510321745)) (lf 3457297)) (node (node (lf 118209782210711) (lf 7822230222052832739358) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325167) (lf 1130538755527983112) (lf 17114325167) (lf 17114325167)) (node (lf 16712016103) (lf 8560027917512914272268) (lf 16712016103) (lf 16712016103)) (lf 3162487)) (node (node (lf 1035927981061849222) (lf 9298122878036193493036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 1130537656955863062) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104933028083) (lf 7674593214670058078230) (lf 139104933028083) (lf 139104933028083)) (lf 1008905283517022260))) (node (node (node (lf 10000375941) (lf 864786790262095888) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864357) (lf 7896107283534492270646) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549304248956256328) (lf 1107999867945271376) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 2056427) (lf 8707800060372300988486) (lf 2056427) (lf 2056427))) (node (node (lf 3154370575) (lf 7822203199355556839452) (lf 3154370575) (lf 3154370575)) (node (lf 1548467) (lf 139654889193596) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 8560036922513145774088) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 1302683) (lf 9150539910550412492830) (lf 1302683) (lf 1302683)) (node (lf 11953868501719538221060) (lf 1071941932861472780) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13429788191944845590572) (lf 8781695091172493295628) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 98966985670672)) (node (node (lf 7046897701) (lf 7896026214343152943150) (lf 7046897701) (lf 7046897701)) (node (lf 7449747471) (lf 1071946881670430756) (lf 7449747471) (lf 7449747471)) (node (lf 9298276040563618382004) (lf 7305658340891777351716) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 1135014321366990912))) (node (node (node (lf 4765048839) (lf 900819985864507408) (lf 4765048839) (lf 4765048839)) (node (lf 9002857884217955877012) (lf 116561118134336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 1130537662861443182) (lf 1663131) (lf 1663131)) (lf 1148555359906676926)) (node (node (lf 5435957257) (lf 109961632350236) (lf 5435957257) (lf 5435957257)) (node (lf 4094074925) (lf 9372081019704308629600) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 8560181037701221892104) (lf 7852564549) (lf 7852564549)) (lf 3260741)) (node (node (lf 1302685) (lf 9371729710346070769708) (lf 1302685) (lf 1302685)) (node (lf 118210990497927) (lf 1071941932995690510) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114718439) (lf 6789149494732342476814) (lf 17114718439) (lf 17114718439)) (lf 900809546141335580)) (node (node (lf 7315234853) (lf 9298059828740921819182) (lf 7315234853) (lf 7315234853)) (node (lf 8929188018558074372242) (lf 1071947981182058534) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775440087) (lf 8560181053094384680996) (lf 136905775440087) (lf 136905775440087)) (lf 963886879429279828))) (node (node (node (lf 9740205138888510980100) (lf 1008916274136809488) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135802505322663) (lf 9298276011418640646208) (lf 135802505322663) (lf 135802505322663)) (node (lf 794719) (lf 5534662808028219293704) (lf 794719) (lf 794719)) (lf 3260675)) (node (node (lf 14295474325) (lf 94568603549726) (lf 14295474325) (lf 14295474325)) (node (lf 4362592311) (lf 1130504670667014152) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 7305550241306580729868) (lf 7047274535) (lf 7047274535)) (lf 3359067)) (node (node (lf 99517413499013) (lf 9371810775139363586092) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 1130537656821645332) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986913395) (lf 9076861011850404134926) (lf 7986913395) (lf 7986913395)) (lf 1116999921515298860)) (node (node (lf 61026049777679) (lf 9298167915131978907694) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098995421161226388) (lf 1130537659237564472) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 8707691956389057855526) (lf 2039929) (lf 2039929)) (lf 1144050655733727352))))))
set_option maxRecDepth 524288 in
private def p23879 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9c0728343021e1b6403cc7290d49000e6f38003022201e479b84ab0c5237b426c84df1bd237647858f3489570444285807909a212b425484ab00ee14ac79e8dd909b637a438f856b1bde37ac0d6821f0c1219546e085591d3a1c5413187230e42173a68ec33300860d42088cddd00a6070c0d680d501b6373c6e08d571a3a05cc2868eb9033e365c13c81111bdd1b6e36d83e70e561bdc21f407980f23cd606d8d1c8a8314b42a04f298c122b5a372c40b06b501e603c8f308683162416c40e381ca043a03cc50d02e6067c1318079038603546e78d571d7209e40478d971bde04446ee83350682103436c87290d4a043c07180e50dca008a088c50d02e6067c1318f35081e1ba438b86a70222053c771415982b203121a0c50b066a0d047944f3586623c1c6cb81591dc53c2e19a84e300860e541a84eb588261182372c03f1b0d0d06016832f01b634741a183e71b0e00fc06a8f0b1aad000e6f3834100063cd475a80039e62134425484ab02e614340ce819f0a5607d41318f391bde070c6e78eb91b2e013c0018dd909b600b46f4856b0dca37aa001c3950006377279cc50d1e713d0e2e984ce9e83014c791427f8b0a0b6213dc27b04fe0b621a0cde706823ad479ac1c31b9e3cc43148ded1bde05cc286819f1d72098c6cb80031bba0cd4794804f1e69000e28180029d6b189c79b471f8a12070c0d68dcf1b8209e4370c173033d166e01683e50842166c342c6850dc11c66394871e8dcb01fc34986d50e323ad21a0cf310dca3cf46ec850b0386373c75c83411b2d3cfe347807e9e7305cc79c819e9e7b142c1ca8f3b89ce14aa1a0c04f065e00b403f868f0e561b6c1a04f3984f23cde0e18dce9e6b00b42108f339dae01fa372cddd0386373c3728f31835a3702001c0530662102c001835a8dcb014c19881730a1a3ae40cf8d9704c609e46f78f07081e000e37286e90e521c5c34686a700fe000c0874f2f84f2067a796c12f1b0d3cae35686b69e5337641ca83669daf3b5c36d4f27805a1082792c50d1d713c8e198850308120d6a790c04702693c7e37587050e1e186c28e4f1d8de61b9a78cc6eb1e32147278dc4c70ad13c66382870e9e2f3b4c3854421865e137c1f28342883f107c22784209e2b01cc7494f1387aa1072788c58109e2133a787c12d1b0d3c361f383428cf30ccc33c4f0b82963ba2784ceff0dd13c1e281840f06b50a2e28a806706d10a2614482c705153c1627286290a553c0e02a8087000d3c062c086250bf10d8e19a83629dff1c5c353426180da0d9a12ec261057e0972377c0730ddd3bf608b849708393bee07f847707f93be62258445063619722e2c5dd1d6d16fe2e284bb0b7d3bde2ca859714dd3bd61f8846084eb160427885bc84e709d413982d88bf70c5c14145f78bee130c2fd41a18a2e0682779c3111d193bc606381cf011e07c2777c33308e20d52367c7270d9d3bb60f581f3039e02aa775c5f50be60a0420d4ee9811e02aa773c143027a02aa772c3d70b193b8e04780c49dc305d40e780229dbf005c2674edd8662017c1ad4edb82e6144c2674ed99db221642c988549db316542cb88929daf1cac34746c58e461b1237cc6e50e521a3235fc0150df105f60e6820a82db05b435f817c9dab0cbc1a04ed38e521b92767c63d1d9d3b4619784d707060d02767c58308c116e62dc864c8cbf045c24b815c81631264190865e815f02bc00580b09d9b18ec24a85ef0cb93b2e09d8309017e055a764c5b50b4a133a327c63b062a124432e850f05de11cc327852f1d853b1e2488ec58c760c5432f4ec38c721934327858109d6133a760c171007613cc129818a9d7f011c1a7467d800e19f433d4ebd8a6a0ed21b5c07106d5105e31d85d30cba113c2c6436b866a105c28a836a9d77139c1a64eb982e609dc0cf4eb78636196a75ac6550ab10fce17c816a87df0fbc1f984609d67126c0b54eb18a1a067a757c5170c613ab604a820101851be600d80c48d031a0437c843a9d57396447346618c76198238ec33302e2012401146a1872a3a8a002c4ed06a9000600280010d411a16342871c96bf2d845af84609d5313d402483509d4f1c1437046a181ea1a8421d4ea587323a8e2858e9e8133050c04c4ea18e2e1be21b2c33506c93a7e19a83669d3b05cc74e4e93866a3a4a74ec19f0a1a14641d64e9b935619bc4d64e9986220cb274bc63b0cbd3a5631d81a10a26145c3304e938a320d9a748c517033d3a3e0b981a09d1b07341084e8b866a0daa744c3350a320daa743c1730a320682742c6dd0d2f1c8c34b46a38e2e1a8a388c7230e2139e62c085ba8d4339e43504e8388e60bcc740c6390c9d1bce39586da8ddf14640cf468b8d161bba344c6890de51afe37087050d7d39fe1758e689cfb10ec73dc6db1cf31cac37b4e778d961c9c357465b8c76196a73ac6db0e561c32739c13f02860312738c1cd041939be25b85f49cdb143c2fa4e6b82ea05dc16c4e69839a07ba733c2c10419399603080850016031217fc2ff0d811ab639786ac8d931cbc3644e63866e0ce423047478e921d1c0114e618496397272fc2311cbb073417882d88e1304e423781468d8308b4136467989e20d4a065c7290d8103260648013019512d633c87090969396e1ea83fc8e5b1cbc39646b58e621ad235ec7070d7939664c6809f1111) (q (ReplayFast.packedGroup 6 0x38c784835a8b9f000c093871b1d760434099803712620eec2e7485f806610822e7c0031b9a36546df826501b207e442f85cf1081355e2048d9a950f35446ac81b31a9d1cc61dd8dcc8e37043401b8ebb12621c6a392c44f094d1c6e00181331aad02f62848623017912c63928dd1035e36ea086c10d024e000c38d84b11a8e1cc46aa840b150d28fe78e835a8e63019c3818a3f1ab112c6001810d0e36049c2588eb5025a375402a80030776375c68d8d85065e00c404380e507ce0cfc36c87c50ced12c6001810d0e36049c3988dd500aa04cc09683bb1bae377c68d8d851b9a0cbc0188ed109ae188404380e50db21bcc33b870d096214726eac3bb1b293646205840d1bc91cc6001810d0e36049c033828b0e0a04b409982890e6201546ea8d9101a634640d98d169bab37d46e182691d7d36466c88dcb1b0637546dd832f09ae09a475e4d919b2236f46c08dc9065e135c1338ebd881a04426c8c26510bd1cc66cc8d930366364238dc71b00ce1c0c398410d9d7a04cc6a8810d0356353a51fcd4700ce0a2c3828d5d1a9e09a4206860d147e2a6415782889d7b3af4273803d06a13afe2068a3e821b01940864ebd82663aec01e80030776377c6e681b31b7e24c603280848cf30fdc33c4925924a0a6c4984ebb80ce0d9275cc4a1087d3ad603387029d63139c1a84d5786ee355a756c49902b93aa624884a69bc70eec1df8de29d2b2ec45da8460800f3bfc0034d579b7e06ac6e647298e523732398c38d0702376a1b4c51106d11cbe31985810c611cae27683508e5307146ef4727889e0ff2392c1c50356370a391c51303391c6e1c083771bad1c5e1c683771bbd1c1628c83688e07142c1b440c181a2030237fc5171dd5166e1c4859a8df705cc74a46d786663c42327c3311e0d16e631c85b8828f193c76341398272051a0a8c13b02a1055e09d81568c8b18d432241498272052219ec32f06790cfe197833e868b0cbc1a242ff85220bfa0aac13b02a9054e09d8152832705bc0c9435b86620d6a32bc6370cad1b561c38d568d671b5c35946938daa1a4a378c7050df51bae38286ea8d3f1c6c34f46cb8e4e1b2a15dc72f057519fe398867e8da31c5c39246c78e461bc234ac72b0d2908be394822e8cef1ca433b44438e06110a33fc6ff08850aee36882ba845f1b1c11740078cfe001a33bc677000d3a76288836285170cd41454e9386fa3d02130c33504c13a4631e8ee48cbf04fc32f4e87866e3af272fc48b1d9537be1998ebe800b0ccc0024ded86663aea6f5c06f1d7137a60358eac81d70504075458d8c7a16320ecc17503b1196631d86588cbb18ec32e419d82e606720cdc17303350ed619b83b4829b04f40a6418d82e206320c5c1710315061e0b88186831305c40c4419982e606621a7c333069d0d5619983548a7318fc29c464d8c721932325c6390c95192631c864886d30cd41b4423b82ee08ea1efc33907bd06160b8818482bb04fc0ae46518c7219421a8c33306a10d36199834c8ddb01bc3764de780de3c926eec31b1d9902c631d80b09bb301cc7434dcf86663aa26e0c05900be353a6cbc2cf05920a12380c023098a06722cec3d5083107ce13186c28007167400141ed83da0b040f946d388860aec36987008d0f0e1c3434d8780ce3a7a001c003038a373a6abc0330d0d32be03387218a223a7a38fc0671d251c562768d1c8e0f0c5c72f46b18d620aec369c7070da51bbe03284aa8b3b04cc2ce46ed82e60a0474846e58cfa1b9a352c3b11d3d1a660b982790a2e066a255c17309551a1e19784d71e1919ee19886e481d303a423043f587ea3bd21a1c32f068506860378173050206822cec003038e32ba13bc17304ee1bba268c06d1d1512ae28b8f2e86cf01cc744400389a2379c255850b066a000c1b681ad06ce32ba20ac4151d6913466f384ab0a160cd4001836d09a237021b3c06706cd134603983668957167465781330b3a32bc6e784d100ca12aa2cecddd06fa000a268cddd00060dc46ec836d06fa043465744ab83563702201c4df07da1672086c03d010900a60f084db0a81000e001802900ce32bc0398f308053000c0868133005103d607283e7006603d2014c0290005067e1f4843a817b16042f94029805237040d68cae80530434026806f00d6355c6578ddd01aa365c6578d5708163cb401480e5017a01fa086cddd033e01946e085051b9e018c6cb82650662013434340bd8d1a1ca435286930daa1bb4347872b0cf60cc41ad810d096202f4003419f9b9e070c65740039bce000c65786fd000632bc6f38133024e373c6ee819f1b2e100c205805d0746376438a8f0e8807098c1328402833f12ac6e7805d010a003c01e80391bb2361c26885ff0d323704205850d033e098c35344d1810a00e46c3803d1bb2003c02e8331081613446e082650e2b187c35344d18a1a067c295826309a2044237ec3350a160e741b346c382e61bba354c5e30511100e6e081731d610ffe1ff844708051a9e07283e7021e10ec35486d50df91a666e782650a0a0174198868788160d6c37487170d4e043c0728f0e8d07178c20f40c18a0a017c0b78331010e07e478186870d0619ec36a87050e561bb4361869906b6064c08480c086a70ccc1a945cf8bf60c5c167820a8ab3133c0ea855d0421136601b80848957049c6cb41118066) (ReplayFast.packedGroup 6 0x3646023872a9b1f13a40c34d8580e20d926bfc3e7006639f41a14d5b89d200ec0c44d53873a3ad2073c0e7047533e619084990cb9316e248865c888701b4390420387da366a02ac20308860154071c06b01c52ed627a8d528407080c02ace1300aa06b467c46eb808a2ed233fc04509e609540c5450180860d3a138c4f500920d52103c0931d0d080e02a8cf91afe110c28986eb1ca215bc72785011c52356c0ce85630cfe316c62c84430a261b84138819d040e080c16c805519f235fc06a84e9049e061c17582f7111a222c6aec66710e1356e03983bb1c95355e26384b90b813556129818a9aa701241a9415980d205626a3c4e7073e347233cc0470cf11be627386f89a8b043c6a1c4051d152ed62748bb384a2062a51fc50b147d2ebe081825a8e4701b4751444380aa33e42218baf0e46350c020867e975f015467c81b91bee01241c48e3a8e471bac728802500aa33e40d681c30372036c7098e291bee379c02480451b6e38ec6c7804f0e4528fe1cc82608e4701fc34786f3076d1c7e0378ba68df30e541a846eb80aa071c67c46878a320672221c05519f2110c33fc1b91bed110e02a8cf9088606b4709450180aa070c67c44439caa015467c8c5b18b2071c7288ba700e601ac72583c11afd10fe37c807e880f13cc0c543bd888a1072100c2f11cd1044608980ea818313a40c4408f87ce0d0a02ac1270182350c01b82011c96019c02a84431ca101561008e4b00ce015420284071d12384a02ac055035e384a02ac2011c9636dc0478d7f00aa0ef41b683971c760cbc26b86c304c6044421f43bd84021c7c7254201811e03046a1803704020ef44988e12877b06ac1de420186da36dc2058d7f00aa080472884fd06b61b9c37985011c9e0e8471d86d5087d14061dd8d7e840335fc1d283bb1c9d023e0608d43006e36dc030808506da023c709805b0402392c205850506b61b9c37586f30e1e06ac71481311b1e068c33f8df71ca23b041d18e5710be38ea100c39d035e3942047c0610182350c01b808f02e6080472583350a321b0c011819d062e08dc0998286840301840718e550182350c01b808506da023c6db8c5b18b20174205850106b61bac387867f1ca22e9c286819d040202b477482f503d503060608d7f0d0e0184042803b1bee06dc1de4687818235fc03086871c960e741cd8e510aee06bc0718e128d0f36dc0608d7f00c21a1c1ab840b083e221233fc1c5037638a46fb8ec11cae185c33f468786da0374727839b0dfa0e940968e4b1c7639446c7805d081600c427e8a3f0d0d03063918db7025a363c072802f077a0204041836d18b631640db8df7038a39441ce8ba71c9603047094ba78a1a13a4370819d03161c1c0c4489789ea062a394c2c903dd1c8e0998e29036e37dc01d808500ca06ac70946fd807a0e84042400781ca001c08746e580ce1bf2359c1e508161a0634086e88d4f0394043802f06621b940f2467b8076061233bc0671d45127e0338443873a021221fc12d1b1d101e0d983bd826638a21dbc033174d043644b8899084a2242071c2090e4502362058d5680af015c032808d01c63a246aa40e3811a015c086836d076e356c28081271a8e017420581e50dd23bfc032812d026635146a880e304c6099c37085171ab90ede198806506da144c3708263025a049c6a28d4700ba102c0718eff0dd2079425484fd022235641d18d5283cb017433d408d8006036400183bb011903ce2058d92811b049c099812d021a015c33b80650a1a1b840ce83a3073a0db40018dd71b0a37346ca8055076e0ef46e08203011a187c0728bb517662ebc5d882630d4e3644203827b05b600cc1f3833f087e1b7c24f86a3088603cc3598148811b02342b58de08123079429980908cef19dc09987289b1308e474847299b121ca20eac1d5099d37067448de29b7b10342e843f787ee0d526c4c05700ca3a22048c09103b1360e6c88d949b031b54398ce750a39023626d8087006207840508e851da9015e02b808d02663af2046c08d00ae000c1dd810d073a187c0998dcc811b015c099861b0c3e374202bc10d06da02341ce83a300ae353c6aa8d531b8214140938d4708160d6c3748ea10e612eae1f3843a8e6304b421d83e71a8910fe21f8e7b067d015e086808d073a000c398867700ad2e9e1f3833e8cef0eec0014057821a02341ce83a31bae0db400181271b2a04cc0968dcd1b0a099402b449d86360b62046c08d093a353a046c08d000619dc398c3bb1b7d19de09986768deb11cc324467f89aa147233bc08d000619dc1dd8dde8cef023400181b30e6102360468dc3021a0e5c6de800306da19dc0968d808cef128436d408d811a12766ac81b30266354205dc5111d150236099810d072e372c001836d024e02340968dd11b3209946c4805781ca00cc1f38eb9065e015c0b786f70dea1bcc33e807901960d0c08584a90176064a046c003021a0db41cb8dcb024e015c0b781b3025a364c5d38bab065e360c07280330daa0f9c36c86df0cee1a8c750808d010e03d4079843f08760b842348149093a101c33f86aa8db71b6c36a4dcb9bb606cc6e54ebd8c3e35426f2c47107f537560188ed09b37137c1a1471b857a0a322e7c5090c4e14aa086cebb0e36043401b81270b9e351c6aa840b00ba04b40998d45126235446a782650a0a))) (q (ReplayFast.packedGroup 6 0x2860e18bea813b009c7b38f7d00fd022e5df8bfb0dd62df203cc141027a050c59c8b0d185e307c0138f7d06f20cc4029807903ba2edc0b8871d0756302c46f87c50f8e0274011804516ea3cfc379867d01de0cfa03ccb39161a30bc60f8f7d00a60de40138141027a050c0dc8bb702e21c741d58c0b11be26043e38023008a05fc5ba8a1701e201fc76b833e804b3dc43508b0d004a050c0a0871d1ee900967b88f670d4230bc5868f7d0286050419a89e102e6008c012851918160e140dc8bb7008a2dd40458b9503e6013c072807f0d1a01e46a2408b84ee3e3a044c04f01ca01fc347868d0d221bcc34a80790d8a3b5419f80a10146043c085822b095a12bc1f583e301e2022c0448145090e0c0411786d28d43131c2b586a09e6b167c2c646a193c23d9c22a845b0d423e4c13b84ab083a3cd43814f939ece0b0c1658ea31f2614a419682cb08aa3a5c0e1844d08aa129c5f784a115722ad43358a629f273a8c57e82c3059614a419683270c3e29927c2c11b026927867c98af91f0a131c16a81410596113422d814303563d7c57e871d0dd62c0457683fb07ce15ac1068b1503f627827c9cf851ece05040a18f7d035a070c7af8b2b178e1c7401386eb1f262f2c5b283b70dc604a43498b83009e01fa7c9cbd3070a2f2a7c8c59f0c993e365d181dd13013e167b88b0d035a2f5a7b3cf671ee22c94586845508b606b40e18f8517ae2fcc28c82771ec53d9e7b88b251f120b541658c1f1ece3e327c7c1c317e53e367b88b251f12311c0a1813f078203345ac4b31804e00b45984f8b8372070c5d44f898ada131a7c3c02b004e2ca27c2c1ad03862f5c2558bf29f071d44212874e9f030e241be8c029ee3071c7bc8f710282050c38e8391070e2c027bfce73168d3df606f80db166d3dee10c882c9ee305040a18f71038e2c0438e8f7983762bd27b8c61b038e071426b8ae715fa00c40dd81af15ea2be47b886d508422bb433f8b189ee312ac58e84fb0e613db62978eda9ed70ccc19a83ac9ec71074745443f887e193a7acc40f0fd53d5e2d5864c8b37137c2cd4b458caa2a32592c571098d156619d836d1ee205b476a44c7898e0b0c16a81ef1eb21564588803b1eae2cf47398f6316b9156626382c305aa07bc7ac8011001e15640e38c428ab306e45dd84e908be0b5416581ad03862f6c5fb850d033a3dac267853901c61562263cf5905860b540f7844d08b6131c5928f6d007a00ec01c83fb03c2261c4178f7901a239cc5a24f79827a22b416182d101e2258c09982569eef021c06880a09edb3d6426382c305aa07bc59281e11ce62bac7b1c0d1105d3a9e06e882e964b2b9c01e803b00723d5c5928b31089a116c1fd83e7130d131e7b68f631ce6071c59c850716723d64007801105860b540f782cb035a06e40e18b2b16523a9c0ce84e9098e15627bac1b9176d3dce1be838f18353dc609e88ad089a116c07883fb130d3dbe337898c9edb036c0f082c305aa07bc4174f6b85a2116c2558f6a9d4f0b4422d8b2916722cbc274850d09563db2389c7131d4e3b527b6c4cf1ed73d542c64f69818a08427b1c2d505963d8c7b3ce7304213d8e16182d503de3d8c7ab8953043e20ba7b2c0cd16bd3d8e7ac82c305aa07bc01d8f63167e2c540f080db105d3d8e7ac803b05860b540f78f6315ce06b4595819d0a1a071c59c4f63828604fc0f089531ec603345ef4f6392a61154165819d0a2e19842ab89909eaf3d8c7ab8b3c9ec707740f08bba97bf3d8c0fe81f917bd3d8e22f8455089a116c5a481fb16bd3d860a1813f01993d6e0a081431ec53d667ad82c305aa07bc7ac814102863d840ef81e1165205c401181e116560b541658e7304162c840fc878a9ec706240b884bd00453d8616182d503de05040a187790eee008a7afcf5f034606e457c4f5f974606b457a4f5d9eba06ec0d78ba29ebb2edc0d18bd69eb70b0c16a81ef1eb205040a18bdb1eb6008c0b88f5c9eb70b0c16a81ef1eb22f6c7ad8f5d83462eea7adc4bd03113d660a0814302e6008c25e8f59167a3d6c0c48bba9eb707743bc4f599eb2077c3bc4f59897a3d640f087789eb306245944f5783be2ca22dcc47505e616e2340c4090d023c8a7aac253030d3d4e19c833508353d4627684eb07f13d3e24b85e3023e10727a6c2f908f23c94740859f1e813d2e31f8f498a6a11827a3c17502e6082a7a2c3d507f53d062a48543099d3ce62d385b7099d3cde26184b70b813cd61d883a90a163a2a798c46905c93cbe22b845108390b96172809f02913cb623b85ab1e4b0be43264ebf88f23afa6f8ccb31be206d46e24f1d89e60632788c31f0427176c24a865c841f084c164820e9e1f158c7854f0d81fe0fea6cbcd9704193c2e18f8e969e1316542cb8a929e0f11cc7404f038a2e066a77fc59904913bd607b8eeb87ba03aa772c2ef1d013b46223841c9d9b12547624ecb89de061a763c5dd0cb93afe17c8e809d7b158c2e245fb8b5a19320cac1950bf53ae62a58eb58a8a133a73ec2f71cf93a26239864c9d0f040c1fe4e858d9e1ae273ec4731c25395e27883509cab144c0cd4e518ac60c7c1068e4f80d60842725c1e91c7713bc0c54e2987aa106a709c54d1d0137de28a83629bc70b3c0f54dcb87aa0fe26e0c2c903d536de18882109b3714546c34d95876a11826c9c3fd07f2) (q (ReplayFast.packedGroup 6 0xeae19f8b3d00823b9a19fc09b07562d7419f843f17b50cfe19f845f835a2c4221fc06b098d0cfe1d5833f16b90eae0a0814301a610fc588845f17b60efc1dd8c5118460cd428880671d3e0e7462183ab0e96008a1d5c03b0755117e21f8b1101360194263443f813610fc01280730776308a044cde70a1a115422d8073011110fe0d68bda87d735540c583e384a20ff21d5c1a917750e16246815687072f6c0da8c4286f3147473a8dd4867f0184739410f821e21d444c866b1139043e087887b0cea2282087c66d0cd221da085c13f02160b54165810f004a01ac117c20d019108ae22a82cb1d2d042e085802500120b5408782cb042215c409e844d08b604fc0b583d1026604bc395808b07f6071c5ac8c4718162dd40fe83e7071227620fac0730d0d07ce039851904ee02220a2c4ab083904de41088170cce208a087c56d021704f422a844d027e129c0b540ef835a071c5eb40e585620cb2066c1c3178d022e012800901162bac03580cd05860b5407280cd004a022c575806d160a15ac58a857107722c22066c02501162bac586806b035e2be2045c025019a2c14039808b15f103960f780c11ebd033606683bb16110336012808b15f201bc578840b08aa116c1ab841b15ce0b54161813f019a07f458a856d03de2c440f080bf12050336012808b15f201bc578845508b60d5c20d80cd01ca102c573802705aa0b0c0f78b1103c220ca072c2d501660b2c2b68210819b00940378af10816115422d83570836009c423408b8166009c012800905aa0b2c226845b031e07e41058f5f035e06ac5868afd09d21bac0c58aed04a62c641fe83e91089013e2ed8418804f009c02780d101aa2b9a027c027004a013c5738b2100d606b4595404f804e036c57580db004e009403580dd1612009c57c802500120b541618f5f035e2c34060857103dd009e012806500c204cc01380d1169a06ac5a44027965e06ac5954025898e0094013804f00f313b401e83a106a1013e027808b004a033401d8079038a06ec0998ba8819b01e401281410286008c0e2833508aa113422d812d024e04cc1fd8b6708362e1c5f38beb07ce027620587e080f3009404e80e500f10276027808b82e205cc7ae407980f23e240134079809e009426380791ce60b541658211009e311c7b0868716b20f0460f4079988e302c16a81410596113422d814317ae08340fd8f5d035613bc01d818b17e6008c7608251189610045ba83ed0f19013e5928027898e01e402780270ad630ba013c025004e05cc072804f180e01e428984c702821154226845b02861b8404584ef0076062c0118335183607145f784ab1bd63b0412882a9187e2e442118c3b16e21004207860307da2b02045c04f0376000a027c1430282009c0b9809d0046013c045409d819a0274013802500f2038c01d81bb168e0eec5d840cd804e00940b980790a2605040a183350046020c74f409d898e009c012817301ca01e42b580e301160b540a082c30286302c018809d066a008c01d803903d22edc5ba81dd09c215641c08980813b2d641dd8c1e811701e4263808b0ad62ce2045c02700f2038c590802502e605040a1808b0076008c19a83bb1665022e0dd8b2880f301e42bd408989563d8a03cc02705aa0b2c0a1813f0a1a3da40ce4051855e046c2f18286804f39cc02884c701120b2c16a820b0f12009c04580dd05960b541058079058601440f4802501ca03341b6809d104a07745d68383176d027622f8455089a116c751809c81cb05040a18333007a008a066c08b05aa01e4161805103d2009422f8455089a116c7ae80cd073a027604e8bce819b3d7422f8455089a116c7518f8d013b068c74a408b80a22cac0d18b2880f3009c739807905aa39cc161805103d2009c04581dd1d4d022e1dd8b4681132f7c2b58f5c80a3009c01284c705aa0504165814302e200ec01180511ce6082c3c58bdf0ad602241dd8b48811307e40d78b5880f30eec5904051866a2ccc027c0dd0e99009e59b802701a239cc5aa40279ce62f4c59b802505aa050416182cb0286082c5aa81f90e7a1cec011803b03d2000c0ee8824804b0b541658143027e3d9c01280271836013c61b8051041a03341e08b5480a33d9c0138b09004a306c0288f7d1ee201e40298141028606e40e1800317de1c746f384ab180e2e4461f8375087d01460a081431f0e1c745984027804e0094582804f07722c52027c4c71ee23d9c012856b00f1009e7b380251ee63d9c2638f71004a01e40138b330ad60ee459f402783720094028804f1ece3df47b8802500f2022c0a181410e3a300c5718027026e06b40e18bcf17d614340ce86e11bce1bac0fa8263171a02245b6408b9ece013c7be8f71004a01e426381c3013a022c1dc83bb0ad6117c16a84550596113422d8143027e08347b240a388aa0b2c2b58e9718ba02f4630408b8286050438e8027026e14340ce86e11bce07d4131856b01460ee40458b9b15ca0222051c3b9182502760298027035a2f1c79f86951eee2d3407183b917f5013e0138f67098e3dc4012807909c6076c0ee804f0d1e1bcc0e180510ad6050c0a0871d1eb6011404e83b917d6300c5b68f55040630a204ecc1301162fec1018f5518b9014622f8455089a116c74a83bb1efd013e7b38f71004a01e404e805300a2013c5e78b8d1bce) (ReplayFast.packedGroup 6 0x21e1c9872a8073001c043803901de0224026802500e6021c01c8089009a0094077806b038e2d6460f83c10776311c2b68c2e8113071c7ba4039810e00e40458b0d009a3de2043c56b010e013401c808b011202740e18bfa813b00e4043804d01160224012809d00e6028403583c103862d32044c0890146138c043804d004a00240c584550596116c2b586270b9e042c74b82a50bee0d7c20d40898112028e01c8087009a022c012806f02520272044c087009a009401c82d5059604fc044850b0a1a141c11780748113021c026802500120304271818b003205c4168845b0112094c2c68eb4813b06b4066408985a2116c043804d004a002406084e3003200e40b88545099e163433f8134809b01040264087807211541658f5f013a2bd40db8afd1bce028c2b58b1501123a5c58e8af108aa116c04340a3807206dc57e8af108aa0b2c226845b0c4e107458e865d081a15c42b58b09094e2c54250865515a5027601c8f5f08aa116c0dc8f8b1bce2e0404e8627083a2f0c2068455089a15c42948003094e0e3c2508a96813b379c5c084550596116c2b58089177e3a5c0438bc281130b5416586991c9e12aa043c41d081a1954794405b8d0a100a026c4ef03ce062201cc127025a0134043813300b6028c1d1839d0072115422d841b013a06ac22d844d07f605040a18b65179e02245e540a38266021c02d845505960b4422d8931010a0a0c0308067083602740d58bcf08162d2427182d505860b2c168820b036e2e8c0c5818904b6079c2c7802710ca211c13381fd014502760d58b8280b70274498805b178d02765b38b8702821154226845b02860e8c1ce83fb17ce106c5f5808987ce102c3f087df0102008a02dcb8700b605bc5b3845508b602140308067169a106c5f5840b0a0a022403c871517de2cbc1bb86a681132d9c226845b07f62f9c1f38371151d01360268087801200dc012404d809a04cc5f9803903562f5a026c133007207140d78bc680730194017cee7004900ae1d38084800f0224619800706da00ac607802f177600d4270803916220e941cd8c43184613f40df8bf702562e640f286e70de6023c0988b78807300bc0dc8bba805f00bc0048041098d00be01c867f000e0db40178c43011230cc1cc8c23074a2c44029803916f200ac60783e7009a116c22683fb09d20b0c0c5825317ee01ec62c85811d0216ea03dc60f0d0101362ff86230d02015201cc0891866001c0178c43074a2c441cc8c2300a600ac607802d06da04f40a18c551e4e1b8c349807f0156009a017c1710056303c00380891866050422a844d08b6050c0178b110736308c01c8c5507f20f940268081024a008c5cc8f53013901360448c33000e00bc58880390056303c1cd8c2309fa135c0b8836d02820b0c168814316f200cc04786d91da607945cc8063004612f40c5812b04b500e60038089186600bc588839b184600ac60784d706da3b045fb86210cfe2de46bf81b30812102c5ed8c590dda2e62017c51b005e308c19a833f070500be01580770a36001c1ab83ac80571a1c0448c33000e0e4c61183a11622014c1cf8c4309fa0db40a08455089a116c0a1802b17761c7402484f5005e2de41c181c900d601bc5fb8b5d1732106c6aa840b0d4e31541fe83e90fb900be0158bbb09ea01240448c33000e0e84588839f188607240c5825117ed00ae0448c33000e0e84588839f0382310a003c03908be001c5ae806d00c212ba003c45f0072001c5cc806300e212ba003c0cf181e00e40048007005e2c440158bbb09ea0d42017c007009a117c0678c0f00f612b45888b3d005e0eaa026c03900ce1564611810717b6115416582d108b604cc20d8bf70506102c1328864800f00e41018b1100ce308c198855917b605bc0678c0f009a12b459e8087026604b45fb8b79081609940034687895a2cf22acc45f007201cc03284af98460df4588445f819e303c01c804d04062c44030806500ce018c5ae8bdb18462e64256812d02de141459e86a716f1080e22f82031885117e0678c0f00720024226845b038207245dd8bf709ea062c6aa83e306a5080e0678c0f007200240448c331a8e0b5416181ef037203045dd40cf8072013400480cf08be01ac0328b5d162203540e381b90386310c5dd8bf709d2080c0c5445f895e117c5ed44af97b6033c01c82d508aa0b2c22d806100ce018c5ae820b18462e6420d81f90816276a1d5c12d16f1033e06783891621033e01c806706e2308a01cc3ab188612bc6078387087e2cf47398b5d00722c44067887c807315642578c0f089a116c01c83fb16f219f61f38a848ab339cc2578c0f0756310c0a0814316ba19f41b98c23066a1c842ac80228cfb10fc59e814102861d1c0678085162112be21f8b3d0756310c16a8141058604f40a183330e3a07c425780231ce615643908c2306f61d1c3af809f0ee515665ae817317b60b541658c51042a07fc3c444af8286050438e8bbb0756310c01e81c1162112b60218ee6887f0b54161813d028602ac057804103d50eae0448c331d4a308c7398b5d078215bc628433f8282050c0b98073004502260448c23095a10fa044c3ab17760cfc59e8ee7006e2c440d381c1037a2f6c621808917ed12b61d58bbb1ce60184588806b034e2f6a21fc3bb16b9080e01686eb04a62de462a8f330405)))) (q (q (ReplayFast.packedGroup 6 0x225e2868a968d9716bc319446d85c211b407881388d4f0c1435346af8092225a122c6af0d960912136c109090e09b4742815497df13942de4beb97d6282414e8a3a97d70a4c14b8a10849339dc1244be78b5e133a5efc1ef03d62f6e020840697af007400780aa84af010401f82568acf15942b34bd3803e00440544385861a0e125e7cb1b0c862c4a5e5c35d075d256627484e504b9065e4ac8197045208944bc4959856225623dbc7b70cce1fda5e3ce8504d50276108809d04192c860628f4692b325645904489860e12242e6865697872de4037820a92b325645dfc2e91d311d1e1828746942f18f450b4b798422082c28986e095c70bcc2fd46c58d8a2b8a432ce6b08f204f475f88650a5e02c22c8c59109692b8e56f8b7914f51b1657186c497770c6c7634b9584ae13cc12d46c58d8a29f2571c6671729274657189d09667298c4d3cb33156d26964d28667134d2bd612c84ef15e92ec639a865693a3274410d8978975b14a4319411f892e047c0ae4b9b8a2a17d236dc6db0d552d7628b85f495d732dc65381bf197d280622c844b07f525660cb821f044a25620cbc229032e298a126c2cf049a07aa432c63919f202c424c850f16b91c261148b9a8bdb3704196419785620bc474c816105e2065c2e4c315065916de17885b70a9e192a0cbc19705e20cb41878a44853715342ba4197832e059413182f10a9a2db4740832d0c96112416485a70b6e07ac0f7817102fe02ac774801f043e27f414d85ed1cda17222f6c5790aea14e4267852107a5065e0cb85ed06222c82383c1c3038e06b46fe469985ce1c22348c51f0c6117b610f89e28b470f6c2ea85a315f10766093841e832f21940cb81d9140208a453e819717762ada0cbc865032e18ec3838865032e158c4328bb1032e0734586865a832f2ec41148a010f6e1ee443285ed032e1a445d645ed940208a42f687b70f7221945758bb110ca08a45008a7d039a2efc55b45ed940208a453e87b70f72219455b813f0bda1a645ca45ed827e28041148a7d17621edc3dc8865039a2adc2f68bbf95ca145c28686630c6229e25ddc2b517292ede24a8f0a976308a45008865176239c43db87b915d72bac2f64bb1845228043dc87b710ca39c409f85ec975b1c1c31e863f099d28061588a00974708c41414865975a2e8c4328ab6975b0ac45d143a98ade0ea25d4c0ab03d12e8e1148a011737087c4e84a0185e20cb23c5caff038a2c3a2e4ca010b921e2c6b74b999922190c6464b958cc629e2383c707172300e40138b8d8a7610fa5c3ce551e06196a5c1c2110416144c5c0c0650dc117b6348855d0ac21a3431e85ec84df3a1413746918a961a420cccf031bb20664037841e8d3308c459b87070c7a08c438383170c7e1a625bec5b3020609725bcc66b15b52dd629483ae96e316b42634b6d8a9a0e72101c0b10ab6080a5b3c61b1ad52d962a68ebe928f057c4a34b5d9cc63b0a5accf2b0e8d2d5611389a68db71ad472f424b844e26920ecc56304961b6c542853b03b11b6e18e81cd0ac6394436d84ab1ce12d36180874696933c5420f4b4782320d7c20f4b3f824e079c0b54b11839a0c7c2b18b1104c92cf614481f50d052ce631f81d105b12cde17881810b620962419c48d10652cce3338ab8966301840424b2f8b46096a595c1911abd2ca62d885250c65055e1848156964b049c0ae46d3816a0c243694b218452298a58ec17f1dd1016e2bf860300b52c66037819c962b16ec12d4b119ce22c3628b8ae4961309942ec85630b8a0c7c57ec1cd15c9075616782c105aa075257cc2350b19016e02d885e95eb096412d804503112bc62d8863295db1dcc573835495d704f40b545ed85e239747358235099d179e2f685e695cf1dcc004803d1d160eba572c20d152e08420eace6b03aa0b62571c221044e256256ec06b09552a5e03586e090cb21945314a8f8a5215ea542c31f1d19076631d80c9063e07340ec8e511dc5285e11a82d893c30ccc19a83a690cb0ad43ee4833816a055a0a8c10902a11f7e25d84b70bf11f763388ab48f8b0b6473581d1099d1c76178871c8f1702e405b891488ab06040f6424b85e218ec18f8563039a39c472881eb049612ac72e84550cc11e2602183548b0f161c267477387620e9c0338e8a8ebf01940cc41d9839a0bc401c8e6103d1025604a81d88e8f02dc24581568e3b07ac382c24b05b11b6e24c83210cc1159e2b384ce8bcf179c26746d3890e055a362c67115b91a9e084848702a91a8608183fe8d33133c2f08197050917862eb85e1099d1a5629486308d230bc40c0868f839a07aa346c55d0ac2133a1fbc31107ed04961c881248d0f0e1c36d408f87aa3c32019c033011d0e76179839c867f0b9c19f468589e63d52327c3891e4d183e274818a80bb017432740ef89e203ba2acc2ef1e0d131e23c8f24895f01cc38244ad9b9e1c540f4445f89220c6c32e445b88da0b92201c56301610fde733832c875716cc743439d8b5a192a1c1c2f11bc6096219fc46f02910b462ed862c854b0c5452b4265863e158c32d422f8bb23d0a101c321093202c432e855f1e85079e1908eac82b7056c18f80c8824b135c79386170e6103be02383f6819f033c0e381ad1ac9033e64181af1915033664181a31901028e0048e9e814301a4090409d80d63b8a044c0191dbd) (q (ReplayFast.packedGroup 6 0x15bc057837500b234f463b8caf1a6e0d6c68186851a3e077c37e882d016e02e447e895109460c7459246fd815e347c37e803d06e234ca37ec1a3126234a2342c3d11f5234a40d581331a590d6e2b78059015e0f441ba8c770d0a02bc69487050346347a02cc375015e0f4437e805906b60dec639405986ea02bc37e83d100b231cc1adcf15050306bc637405986ea02bc2b686fd18f2134c2b784fd1a1a319c0d7805918de144c30d851d0e163b4c1ad81e51e4610146358c7d03420a042b185f70bfa04a43974d0d86ea02bc37e81af0d0a31ba37ec6fd07a232bc057856d1a1a32bc6878dcf037606bc68b4d0f86f60e1c6974d0d815e34340d78d2a9a1b34340d78d269a1b13f426981af1e3e049c0f28d0e8dfb0f4465780af0ada3ea437e8fab09fa06ec69084d30c3614743858ed303ca049c6864fab9f5206ec68d46fd80ca0dec1c386fd1a5d3ea60328aea9a833c640f24375838e15bc0578375035a34a25d8c4f11f410dd6057856f0ada0f4478a83748d0b08247d4437581c6071c69e8d031a6e03540dc81c31a3e34b46e786851a6635041ba86430dea22022e8c2b31d31140e20485030ba117ee246830b1cbe155c35e8bb089c30bcc23985fa868700b426d834282db13840b64bdb84a62f6a7d4c16301913b76205843a8e27141476e402980621c4c0144cc7834a32f2662ccc506e2331a65cccbb06e232e27d3c0ed07fd3e966558371195937fe2478e289ba711c439283f89b8b37146598ccd034a33026e2cdd3037a06c46e24dd39ba6069c6ff416d82da0d122f6c2eb0bd93e8e177864a9f4311c472d4699856e2eb20aac6991e5605527cfc231054e2eba7cec31f0cb53e6e28583629f330b8409c454f85ee153a0a8c30502a13e5e16a80390a760b0c0f74307860e26ea7cac5e308311a0e08d86828f931f843e584250f913e4e28a85fc96fb0ad45be47e1885610c43f0470182e61c02088c0f902212516240848308fa2512423c4f106a9055e4238814816b02d40ab4c7581aa034406c8c749f23037c06e8c669f1f14642674f8d93e210944fc4f8b8dda10627c4c1c1034e382a0ebc1d70a713e1e6628373198d3dfe70c83751c3d3df611182291075006e00d800d01593de60d181b919792c7617881eb163a07ba7bac4790ca1378e39c82170e75095e055817f1bc6095a1ecc3d902413d96234880a8f171e2c0e181c717e923ee47d82291ec93dce277855082230f740884f718442254a5d1c11b17453da66e7834d1bde13c412e425989ca13a412c4f439e8621c27b3c4e706a524f67b3842d086624f27b3c93f084a250a126c2f104991c1e3838f67035e071465b4f678e0e32fc0d58cca846715241aa411184660442423c83d0d4e211a233c46708d223a27b2c813044623ea7b1c2c71d213d867b08229043e27227b0c86f1ebf087442047c585e21f127aec3db0bca1072477c46708d211944774f4789da0d323c4c4ed0f1137460338aeb80760212452c09f11491c1601d8b30849f093c382449d8c7608c424e438387063d1c6e881a903822baa7a3c383039206cc5754dd1995206d46dd4383870637440d281bd15d537466fe81a719950e0e6e88dc3036232c20c0c2f1030213940f58383059e04bc12f4a6b9e8e29d42198a6a9eb7045c20d4f5789d2173a4a7cf551e66253c112883e9eab08a47a1406980d2018409a4f539eaa08a47a94f55902a087440b4f53843e242a47dc8fb044a205a7a3c42d084a29b25cac25b0b022c565ca8b149e87087411188249e7f132c26285f89e67087c10b882a9e5311b479586a69e4f0054004810497cf16845f34de9899612f42e0431988ea0c62037c06f083509262cb8248958f1afc76f4a3189e616f2514ca29158e28c2514c5951451023e23b808e9adb37a413d4d6b8c3e184c6b64b678c3e2d9a648cc911ad6133a792c47707f52196190813d0c760be44324e6380160024062423b8316005425d823a8b0f398c2c384609e1b0a741508a789ad7022400f80c29aa3357c6a881a91ad53c1e11d82d88a9f153c77fc5a90c9509b61828293045a09b2773c2ab06593b7e2c4823a9daf171c763c22d1d6b0c141364ead88ea3a02753c47507f13a5627585c29d0f16cc5d74e85862230fa73bc133075939d609986309ce706a46744833861620ca514c5931451399e17782ad861e0ab2730c22d049139761778c469ca3171c3154e4f8baa177c75c41f783ee09aa6e0c1cb05be0aea322c2e30c8935be2618f1a9aab04b40a64d4585ee3e42590c01d002e2c82124c2e1049211b2648c01d002e030a04bc097076931862ed8f1284eb09d41fe4ac78b2e2b1a54bc2e108da39dc54b458b8b160f7411d4c3f856e0cb2504c54d17be192a14ccc3f14220a645044c3f98c20a6461f4c6194f20a5451d4c5d84720a12123c22d048d316611d8c55803600340554c518a76163c3224c4b8bc618c23dbc7b70fe50ab6156832c988f11d47ab424981e20922621c0c702b90a661488299145d30fe14f8a4c9877007400780a8986f0b0404e4c338b0217d2617c2ef0c9930a62d486489847142c2674c1f8b5618ca18cc5ab0c91047e18c811e9837160479b85f4982707347348c0f83d6302e020860e980f08e4601c5a11d212fee01d818a967b178c08d8b3c97ef13a40f64bf38b1e18b254bc0f11dfd) (ReplayFast.packedGroup 6 0x3d401480bd181a00cc5878065189a0f9432786d90dbe3b4c7508e931dba313c5cb86ed1e4503d601480bd181a0d5c01983ad00ca112c31c84590bfe032c1fc8c4d1e1218641f2860514322fd4627825100be2dda05ec03306ae18f4229863b08b202f42ff86170c1a032c58d8c65036a1bfc5f140cb89e609a205ec033017a071c58140bd817a13f4014835700660eb431e8639019603d4133c4f30cfe07961298a010b8503d6014803306ae0eb427e80bd0196135c03280f509de01140e38b1b15de064e398885e81eb116422583f9005200cc1ab83ad00ca03d40e38b1a81eb03d4092c1c7162503d631c83e50c862a4a065caff019604945ff40cb80ca19fc500867d16d102f627e802906ae00cc1d68065039206cc3108b0315f602f433f8a010cfa2bba05ecb03051e0d5c1d6844b08b20fe458d83e50d662a4457986ed0c5d00ce0148065006613cc33f82691d82032c05e80f5038a2da205ec065005200cc33f84f304d23b0405e80ca81eb019401480330cfe13cc13480cb09fa17fc26b8d80819717fc6068b7707ce049c5cb840b0d6612a46bf40018812000403d403380520194225845907f2032c6068c4d00661bf45fa861909be102c6bf812d16ed00ce1f284df06ae0194229863908b204c45bb80330dbe1a8c750812b08362e5c2058bab01ea165456140cb80ca13f418e80cb182e099c0f28b9f0256032c0c9426780ca1b9c379803316fe04c40c9c1c517fd032e18e84fd00ca185c6a080cb0c2e0c740c98127033f2e140d98b88832713f40328193025604c46c08b62832704ac5c540cb8c2e0c7427e845908960fe401480650196064c0f286e90da2067c1f283e918322dac2bf850304c6099c5c08be9096e01120cfc40b08a60d5c22c84190c562b020c9c45306ae116422583f9063a032c20c86170052064c0958ba1081218ac31c8ad5158216641f283e9145a09445b5419388b2112c1fc831d0196185c014862f038a114c1ab8459083230045f4840907c5032e27e80650dde1bb406581e5038a2e22065c61709fa019478c40bd838a2fa202fcc0d09be067c5ec805f0a0a05bc198844b0c7218ec22c80ed07da217c20086d901963b4c05e87130a1e101462485f704c6064c2ab855515961644566419f8c7a18ec28b82790be902f631e863b0be617d420282790e262f62022c045176502263038601189900a6146802900ca102474986e70dd21bcc75081c301121814327819f17d21bac5b5408980520a3404485c70a5213a413481c31d261b9c3798065182e2ffc05e86eb07ce2dfa05ec3430ae202f21f1c3e515810a36044852900520a341ab863d08a618ec22c8c190dfe06b45e6428d88b2112c274826907f200a41ab863f05ae18f422982cd0c7605c414685090dfe133c2b7820d07c606b45f143e387ca1d3c10f878c851b022422c844b09d209a41fc817118ca0f94290863f0c7a133c30987e4817b116422583f908a60d5c20c8c57182202f402a42698c7a18e433f8a010b750226014828d0ae2022428f85090a1a06b40e18bdd17ca2f241348d0f17c5022627480650c7e18f416282cd0c7218ec0b884cf0a5602243e787d118160ad419686670f5d0a36274856f0052019431f863d0c7205c42b88c53035a070c5f08bfd0a1a3c142678c5f0c861f3a044c4e90c7e0b5c31e82c502e2133c2b8801103de0622014c571011200a4589408989d20d5c31f82d70c7a114c166845900760e942b78705010a018c7d48215011214244df40bd87ca18142048ac080532c0c26d84e900ca18fc31e844b0c7218ec0b8856f162e00a45748c0b051a2c7c28484cf07c619fc05e86231e8a16ea1f1c63916362f3c3e785290c261ff2146cb0300ca112c31c863b08b2195414686eb04a610045778b1b179e0fb4566428d858a0b3431d8aff065a182c1938a5d0a522a02032c36d1a5601946e78b2484d3195431c863b0c02190c28f8ae080cb34ac01d80650c1e1abc498882d184101961668aeb00c2114c031815d00ca0064695863f05ae18f4169817112622d4c5e88b8f07c6308427484cf041614240fc828d185a09a441e80b712110f8e5758d2b00ca2f440d983e292630dec5a543e39a560db42258459105a24c45da8ec107c52d2e57582cd00c2114c03180651a560b5c22c820b1a7a3eb42848507137f108c09982cd05a60a344df8b8503562e224dfc9bf169606ac5a749bf9f5e2f245f28be1081e099c0fe89be9f5f0f040d58bfc9f5b04cc5ec81ab17e934f657580190c7e18f40b88375099e13a41b88c0c95d70db45754d2b86da34ac6e88d3c9f570b5c1628185031613bc0f74f8f9a4e05c427a8d211e4706b45ec4d2b9e46349c6958c0d06da373a791cd2b06da06d46e78f1517993c7e631860318bd34f6695836d1b9e2c0a695c3871a5534de0d78afa9a57349c1c48b0f06da3742693c17109d2308a352c3c70a3201cc3524d218c7e18f419a8f8e973718f431d8b9a9a1f18f431c8d0e9a3f30ac3018c2c9a1f094c5184d0d8c7e0b5c166863b0a22110c1058568984718fc31e833518452c965928b0306fa3012592c37107122c1a498c37b17d920b61bd838718091bf60938b968d0b2fb402f8bc889ab2f5402f8c1c86eb18fc31e8171066613d4267433d87ca0cf21adc4fd09fe2f4218ec4d709aa305a02cc3d10ada))) (q (q (ReplayFast.packedGroup 6 0xae014806b00562c1a018c3bf16a500ae014805b184201740148c0509ae016c032804d00562cd40ed80311baa1b7437986970e1a3ddc5a9807f01c6309c27c851d038a2fb40ff86ef1a3d01fe0d78bd080d705c4035808900fe2c4c2778d211a6d01fe02d83c700ce02f40658c530a2206bc5ee81c517f201fc3b9836881970cd431f863d02e213bc69084cf0a2206bc5f040bd82e202f460884ef1a420f8a05ec4f900b6019426b80cb0a3a1c343798dd50daa0514146867f0179051603284f909ae032c28e870d0de60cf2065c3350c7a05c42ff80cb0c2e183462b8c650056145475c408980d60cd402d863f05ae18f41668171188a01342778b3b1a42133c5ec851101ba312410681fb108501fe229845904ee0512035c53b00b601761e3857c80b700a402e806b00b601fc0f28c2080ff349c58383a50ade07cc613405b80d6017402d802900ca18fc31e844b0c7211640b88089180a308419784db09d2094437581ff16de1004615885f07da1b640b7807f099d05be27b85070a1214346138c2d17a214b42bf816f09690946014813183862fb2092cbed0a1a06c45e8408980d6349c606808917ea06c45ec8d2702e234842798c4d00e614645fa80650c9e0f9430c86df1d42350c21d408980ba016c693806b011231242968c0d09b607fc626864f0dba1c44321853c811301ac6938c0d005a017402d84db066a019431f863d089618e422c81710a22133c2798c4d07f20f9432184210c26166c44986dd09660894388853e80d701740e3851b0052022403581c517d901ae035878a811304940988088824b07fc02d84d3005201945838c2b024a1bcc38686170a3a13ec1ad86ef1859085628d878a83ff18f431c826683e700ec2a9806505ae114c1668fa9166202145e88b53042a018c0ff884102ba02dc486413188a611640f94125805230140328ec11856217c0988b6e80b700a40328125180a309427785711842098c583803b031608f40e281af17da2f443778ec104a230b4615805b16dd098e2b881c7184104960b88d27024a31142778d2117b206b40f2c06b161d064e78a8d0c824b05c40448d2109de3c541cd8124811306bc0e38afb00d70e6c6e8405d805230746938c31063a00a460e8d271862017461e86171812135c032806b17aa1b0c13b826304f22e4c620857f09f6147438587191b7901ae0148c1d00ba30f4604806b1a4e30c40da8131161501ae6938c3109fe185c26b806503262dca02ec029183a349c618863d0c7205c4279867f1a4207945ea81b317e100ae31f86391ee500a60148343005601ac6188089187a09a402e431d838a2fc2134c065009a13bc0e381c5035e2c2c5f88bd500761bbc0228fab1882137c5b9405d805201ac2bb802b00520d0c0358c31011230f426b84fd00ca071c0e281af16162fc45ea86ef0a2631046f586031726147478b805c8113071c0e28b0b1d822fc2035c02b068600a403284e900d619fc1988b7280d700a4015806509d202242b58c3907822d5c31f83570c7a114c22c8171187a0c74286806b0dc2133c008818b04d22b746f382a918822e4c21186011eb109a616282cd17e20cb4193861504d21eba18ec02b005230f4044856b18720d0c03282d7059a112c22c8bd5041a07ec0d58bf10dd62dcc20083ed13b21e3418e4089805215e40158029186a13a4032863f05ae18f416282cd0c7218ec0b88507099e004406081ef01122fc419683270f7e1ebc3e1866304d314a43dd408980560d0c014844b0c7211643758bdb16e6100461e83ed00ff190c3f3402b80ca18fc31e817100fe00ac274805f8a0e133c31c863b08b900ae03f805f0112013459d83bb164600a41ab80e304d201040d781c700562bea134c1af16590226014857c80bf00a42be8343077600c403f806509de017c04480dd04d22d6c0718bd884d30d0c032844b0c7218ec22c81ad03562c3c5fa8ec1008a09a4626840116ee3b541f686dd155e2ab43638665079d022627e84d706f1017e277807f081e02240d68089035e017c58740898bfe2f64308861d17c6343c5e4405f8bfe01940d781ab17ea3b040228c4d01122ddc02f8c4e881f18f431c863b1eda1f6c33187d880ff0d0c032863f0c7205c41dc807f18a60134277855116820eec5b0840f162e12a462484fd09ae37540e281af0de62ff45f0870d1d821bbc78f851c895318f431c863b08ba3ae4290851f15162a343318a8888bb1f1c3ed87d90a52198c3eb440f86ae18f42298459038e070c0d68c4917fa2f846f3850d15ba108c5ce8eb918c6103c3e9407f87720d0c03284db08ba2c5c029802d1daa1b8c34980df00fd117629d83b908ba114c22584590a0a12a41dd8b5e895312a4624450585ae0b146ad83bb16c207bc281c06100763ba40af8ee28953146c01483570951137e11e805a868700a46048343077230521a1c4df01c62f340d681ab0685137e0148c0907762d42254c03b0057018401543e3979a06cc0da834397d204cc5814331940218f431c85bb0b8617fc3118629047a31045f883e700010c7631f863d02e213a429084ce851b315c0268b4284d3135c26f8c4c81eb14a41d340bd96f6013459340338a522782014c02900ca18f431c8033017a3034587805301ea09a4279867f14022ddc2e183e704a604d43408bf5189e06c43768bd884d3) (ReplayFast.packedGroup 6 0x19943e8804f0f9611f42e482eb0eea05843a480c517a61d9405b8f31013e33fc355840b0d6a054a029c15d01c6013402987cd0f5e1e6c15b82e90cca17243e8405382ba1ecc07180530cca1a6415b816f0e821d742d9804f1f0505be3ce82e90ba2172410f879882db16cc350415d81c619cc3ea41458cea19cc3fe40e381c605a43d940e38262038c29487d702620f440a281250ce21f620a2c13101c614a43ed866b0fad00be00c8011005d038e0718131809a1f1a092c4731d51038e19a833307a20e9a065c48f08350306188817c811311cc03fc48f094d0136026836d00320044042404d809a0e241be8333066a01ac7c08b25003200440d681b91c022e9c6eb406b86fa0e441c48e2c809b0db426284bd009a14ac0354063892a1182026c0c1066a0ccc02684bd002201ac2b88063073a062c3148fa5036e3312035c335066601fc032c37106f6334a031c06301820224035804d098a12f419a801900220ccc19c8571073a19240c584451f4a106403286270dc233140d28cb8811316ac04440c1809a018c06080cb0fe2038c3fc804f0fd20cd419981250ade0d6403f41258fd20cd40108019066602c42e287690f5204840848c9f06e23272071c0630182032c3f887f506660134071837106f6334c2b8856f19aa335c321865519b2188c66d40e3866a0ccc667838719be15c42b78ce119c6190c32a8ce50c46339a065c06301821fd433886630f721fe4065842f0fd1032e19a833300c60ce46ee84950f52106420d8ec50ac606843c881911971030619a8333098a0064060842b086a1fac3fe86730cca1eec4008ddd092a1b843d58ec51972158c0c8879281831f6433280cb018210ac3f640c18196030433284c5066a006419982b70d06331437087ad19720a4c0c887a700ba1e62065c0c1009a018c26284bd00320044027842b00d60adc06586330c6216cc2ee818b0dc20e0a065c3150032007c2b8856f0162196c3b380c50c461d4405b8b988183199433987c3009e10ac3da40bd806a05b2044c33306723a9a035c7e10fd2109c3f1404f892a013a031c333066a2c94026806b06e20df4580806280ff333c03dc38719bd01ae0268333066a2c940358b0500c501ae0268333066a2c947c08063866e0ce40314065866a0ce47ca4063894a128c230404d809a0cd41998063199e0ddc668406387020dc466e404d8712013202fc2a71745017617485d080b702dc1c2404f866a0ce402740538eaa065c3d0404d866a0ccc1c7837d1c5501161d4852a805b0fec72b83fc805711cc61740298a2a1b5a000c02900fe0004015802d17e200a41ba8065008a30c469385090a1a307426a807b188101160158001005a0c72000c0291b9e00a402280010d5e094c1cf805c800300a4026839300c6017c02980290d5e011433f837500ca09c411e83e1039206cc5778b0715f6000428b8b1e809b016c02280290d5e019431c863b176a16cc026406380be014c01486af008a094c024806508a60b3422582d308b20e843828fa91ba202145da83ab00c638a4141819f02ba2a6452081091249017e02d80290d5e019422586390c76116402f83a1176a0eac026405f80a600a4357804504a60dd427a817100be02246938d2100d62c3a044cb07024a308202fc05300521abc02282530cfe0dd431e82c50c720b4c02f8bb5162a0e7c0448eaf17b102260d88b0e80bf014c01486af008a19fc1ba823d00ca0f842d9805f073e2ddc5878001189e145c035c1b117b1017e02d80650c7218ec026405380521abc022825306ea019402f8aff00a62fd469385090a1a0e7c0928c010d0a2ed41f0868080bf00a4357804504a60dd427b804900ca0e846e88085176a2fb403183e10d662e22029c0290d5e011412984f502e22bfc0298bed1a42017a029c04500521abc1298aff00ca014c0358c010d0201fe1f0827080d7011401486af04a60dd428b805f836a2f2202dc05b0051017630f861b17e9016e1e88dce809b2a6c55186651541011601484f508961164022802904e200a435782c505a62eba015c05b0056146c1e3857a805700ac02d802906ea144c02e402b80be013401484f508961164760802a80bf09c4014405d835e07145e4405b809a00a427a844b08b2016c7608045808a0ff4138405b809a00a402e83a300b6308427a83330c7e18f45fa81ab17b23b6c1dc8c4880bb373c014404d805a013401484f502e201745838d271a4234dc587405d809a00a410a8f8f026100b6014802d04e101361e3863f00520ccc31e84f5009a3b6c1ba850d0af50136014837500ba01341ab83c700be141c1d78dce80bf06b41dc8be0809b2c3c283804c80bb071c69b405b80520e5c6e8404d87722c5a018c41b0bed00b601484f50092112c22c83ea805701141fe4029805200b4693802b00ee1a9402d402d805600a469381c71e4500a6014802d1842071c015402d805600a4602802d00ca05c4274804d184a136c76a86dd0e2200c40ed854100ba309a018c029180a0134612802b005a019426d8ed50db213a4197863f0c7a05c46c780c10022133c286816f17a230ac0d8825317d900ae02d802900ca0b5c1628171005613a46938b071ab601340f7805d184e140c018405d8c7e18f402f404d8052349c27480650c7e18f431c863b02e215ac613845d099e14242908b451859)) (q (ReplayFast.packedGroup 6 0x2a427a873881530bb4007801d03c202a40b9817103be00cc0d58d1689bf05d40bb84df05b10e9601c8e6b09ea0ba40b98171065607fc39f84f7001e005c0b88739010a05ec0b483a5000612843a944f7865605c40b981ff02ea37142b5820d1bc513d60b0846089bf003c00b801d027a136e054802489ab0bac007817502e200745d444d3891e11c41ea8e5b0c4a107225ec169097a134c3de82290eb1134e3d882290cce1d6c23e821d0e75133e2e68eb489970f4454744c9845a2a5a262c3d1094d12f63a584bd1cfa089c3bb44bd82d21ec2046c08d1b0512d635586b500b512ce5ac846c8963046c35444a98b56396a24ec49518c1121609e863905f239aa23ec4911e1d0a0e15e828288c30894114821f0ee21db41888b2088bf17642e9832f063111761488ec688a7150c2298e97088a114474082c10a71114e15e82c91d02112429c443b867a3ada211c5eb078110861488e60882f158c330440f98ea3e4464480db1a0110060328cce87db065c44c40ab8026002405543eb82120a542e583050d8105b60b68dcf16f90656118819487cb08c4153825a87c712141e4835907890f862728e78879f17ac2f2824e879b120c05a43c1892a1962043c473091e129c18c85ab1f42372c7148047010d0eee179864c8773020c040802287571934222844d0cba39ac11743a985ee35142a78e810a8e093a1d1c50f1d0214bc12b43a18bba117a1cfc06d06c90e4e2978511049d0e2e294862a86ff311c18c82bf057a105c32d855f065d0de6247859c86eb17e424e85f286db010c3c4835509e21942049c53101260ed2008c0110f890da60088be686b7004472743438022159a0eac01103a9080e0088202867b00442f3422f802208ba19cc0111ed90cde0088eb8866b0044346433380221782198c0111e990cbe0088f40863b004479c427780223b82134c0111d91051e008814684af0044761424f8022133a011c0110045067674f84c10769063624a85db0cb1062601e834e8063114c31d8459173600c20bec50d1701051600081bb035e2e92098c1bb03462f62071c00115ee077c58940ad80020b5c16281e90e2a031a029c1a303722bea026c5090be5011625b85f2805f00bc5348675157900be334866d14c9004607187d5008a038c3ea827700221eca010c4910cb1007e18d8e9680330c54056401180320bac00f802102ca153400883310562095c0174011804200642a6816505d612f40088b6d03163bb2010c1690faa04c40108161056e01140298145100a171c33287970bf61daa017c7290659008600c82eb055a00bc262831115f9006600c81690faa00843ab80450639008600c81690faa0894022819c8033063417782b702c23a6402687c70a52131426484cb097a324400c80210022007c3808189049e05f4543424f898a132426584bd192200640108011003e1c040c4817d1aa206940df8d6483ff12c40db81bb034637f20a2c04d0d2a0512098c0450261068618a865a825704ac20f419d8f0a19a43bf418d80a61f62063c2d7018d05f60be873d016e1d8a0bec0bf01721cda0b7cf79000500be017816e81eb06e40d181bb197d00ce6dd81ad195100be017832f0342011433680f503fd00be0be8269005e00cc19781a1097a004400f863902ca0bbc0558e99049e0adc1588669031a0674001424f862212f400882eb039a3a640f4824f031500ce19781a10cd20ccc01987d686671d341e687c6865f01143ed41a1808a06843d982778cda1f6a134c045099213142b441ff83fe1f0c33487ba83ff19b433a88008343011426484c50ad205f42b68ee508ea0bbc7d18e99056e0ac46f4417d8fb201140be41458f9e19943e84131826219a433788048263200433287fc822b3c0432e40c7800207aa056c2ef0659013e174832e808b0114056804f018e04541148750818f02b402283250936006400f8403018e057c59f82690261045602280ad009e0c9424d816b03fe014c08a8277084a1f9a08ac2690f9102b608a81451d7e153417c84790022007c056814d01fa06820a2c14500890cc617b82d30a9a3ab46f44115808a0c9424d816b19f20cdc08b81151e7d094e1908212833b1e8c0bd877e81eb0cd4199804d01ea1eba022c019003e1d3419c80c50f6601140ce821f0ec5011600c801f018a02dc00c8045033b0c542b1826504a6083c25582c10b91011626284bd066a0064199819d067a172415b813305560cc402280ce867b0bac112821f0edd0ce60b087b2866f006400f84990642100c6214331862a3b1432d84951e7d0cbe159832c863b19a43ae41ff81fe07fa169c2f70a9a192a146c2f71c2506862638de901fe068213bc011003e11e417c8ebf0a9a02b46aa42698a523daa0f2c1e51efe332a133c47504c7153477242538ac60842128c54d0d1d085618a821283ff0ccc19c8f2483e70be40a641e59f0e0dfc1c58e14839308b414a85cb1d6906ce24b8f5a83430ccc19c847507f50576294857c80a7057402987b2833f04cc5d6405380a605be07187d480a705840be805302de0adc0cf804f0e6e1d4429486310b8e17741368742833f05f418a84bd0022014c11e816f03160adc320833509960ccc19c85290d320eb41d385c3025a0fec2228e970ada17b4112877882fb19943ed416f82ca038c02687cd056e0cd400c801f0ec2) (ReplayFast.packedGroup 6 0x29822eec8850c0a1774112899a8bbb221430285dd0cde08944ce45dd910a177430286010cca171411289a08c0b177444282eb0c0a087c31089f48c0b177417586050cca19bc2ee82eb110a182c15b85c9043e27ea305c21f13ed1776305816b110a177432282270ce6266a322c22512ed1776322813d0c16073417a85dd0cfa199c569863b063e196a33ec6730bbb1774322c67d1109182e442867d0d02100c30586448d03182c539467d8cfa088433989f48cfb087c4e746039d0a0584115860315b1197e17081488cb7027416c46518406149415a8af08c9f02ac77146458cce2b4a310ce85159e058411586208c0b3a140b0822b0c0918be1588bbe8bbb177453946218cc62b4a30ec0b50c333cac79846179312027c472461587a23aa2308c2eb055911ae23585990c8918361e8815c8c0f0e9c28a87728bbb1774303460b8806181a1baca1706e9181633286048bbb0c7c2b18e71039a19bc1328a750a2e177457246078cca19cc53b46058cde2b5a301c6690cca2b52300c21f044a255a2fcc9030436244a15dc5d9004107de35b86b905761b3c0fb42ab862a098c16984450032197474b850f05563c022e2c3150ac609942e28c3f0bb217de1608ae4813b073418f856304ca39c404e85890a2e0cd4734422b8ac608ac18f8e71150a099431d82eb1ada2c422fac2b70b91079e28a81e68b6b12541ea84750c72192474085b5057a0b0c0d18f491d2d0dae23a82570c91079e745836b00da079a18dc2af0bba171418d82650abe156c2fb85f5037117de29286308beb136c58c8c5c8be717745dd844f0bde3be42e2855f0ab60c7461481b88bdf08e479a45e78b460e742d682b5063a177c31643ab8c722b8c1ce82f30b5a111c22285490a860eac11782c70b1a19642af831c88c30ad423042958bbe17540dc4249845a0a5412445e18ab6114a0e7c1d1039e36522e8c4eb0b81173619785df0d2116f675f84c70a86095c211c55f084516ee2af818c8b370c8432f44a9856e1a521b6c2f908f20db400b804701de0d5427684a88b23123c78945878b3e0cca2bfc36306ca12dc00483508aef0d44176455586c637dc2aa456788e2129c22785ab0632374c6c883fc8aaf145413045558abe00822a3c4b9076915062f7841e8a631b1429886730cea19b457045318d8a14c453f866915050fb633883ec8a7f065c43a453d832e226a298c6650cde2a02297c8770cde21e2296c671113114160e68bde8a0701b438144ff945228bc562859915b5135620684091b4912fe6d284091b51003e00784be86ff003c1bf41a3801e068a22fc00f08bd10ee007843a8773003c1dc4393801e0e4a1e7c00f079d0e8e00783a28753003c1d44029801e00a225ec00f18450da6007858686b7003c1b44343801e0d6a19ec00f0685080e0078202866f003c19e422f801e08ba19ac00f066d0cce00783348663003c199432f801e0cc218ec00f065d09fe007831c84d3003c36b4257801e09a20a3c00f028d093e00782568373003c1274023801e008a012c27f0c99007615f86470b19003e012800f0039033606681ad0372353a007c4d5001d014e0d581b7194d007625e8053043a007427f878e80a7140c00ec0530039140e3c3821f0e8913560b284d489ff19cc3ca44fd9be213f470681a719e113f60e081a91981131617985c0803b00743db417188e21312012c1710e95007600e80250f8113ee798898e89ef19b445144f58d863e2a26fc57b0a5e15f211bc2371dd5136e2eb8239050d1336253812f0e4d12fe23a85ab063215242a1864d0c560afc28f8e91049d12c629286ca89530be47ba448589ca138c32444618b662eb40b6445f8b8a0abc2ee855b0abe0da4316437f88be16ac1bf406586fa0192000c0010e3d105e0008ba680ff11c403f43a5855e12c21cdc47509510cae1758e9886270c7c20b42ed88e2372a0eac2c903a90b162748bfa818f0b140634251873632ba0c0c4e30301083615a8e8683e30abc62541d585ae07520d1c495079e19720bac2390b1905ce18f82d8806700cc0d181b9196d014e0b9817500a505de17b825082e305dc17b817502e215340f88ebf17ad07ce09783fa82ef003c11482250ee105161ef8d94826315b410740e5997606a466f40e3855e2cf2029c31f00a502a676884a680a7158c10640258cca1ef200ec6730cda200a00bc47903e5003e0078311062611846f1400f82d2005c007863b004a00743f786630fed0096007801702d218e431d88030ff619a43f9401d8cde19943ff4017801e18e431d84bd002e1e043c186650ef5005e00780a902e605c400b853b0266014c07181ad1749005e00780250152005c313801d0c7218ec0b8813110061e9432a80e48263003c01284bd0152005c313801d0c7604c4112875a826305c433286550f3e03960bd8bbd0ad62f02054c00f058a0cb2012c00f058a039200ec17302e22f140d18be4802f05cc0b8814502622ee2007c00f02ea005c0bb801d004a0bbc24284db05b100960548175002e05dc1958024815302a417684bf0f0213341d2877c897f05cc0b881fe874b19bc0b4877a85db02a426f83a502e605c40ff82ed05d230ec25f84cd8a52003c00b8084804b0b6409e8c3b004912fe25f84cd02e216f427a81e103be346432186150ff513d60f081df1a4902a61d284df0656))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c0708b9100ea1a6c1948d6f05620bac18781650252107c2888569066a074459c8c5903dd01d607382b109360bac1878e551722125418a865d0abe156c09781290bca0f3c19a857d07a603ac20d8075075a0f74210834b04ed03ae24d80e705d60c3c24a83150cba17942af83350afa0f4c2ad83cf02ca18ec72a8b9108260d7c0758c551dbe0b640f180cf01ea035465381af196103ae0f481ed030603aa19cc51306721b6474740c7818e0bac38e832c8d3b0c540d1425184a2144436f469b9cda143c78d404b8246049c02586848cef3a0432584751e6d15062cb894083eb07d40cc811b0a81018e31d80628a5f138c5fb435d86ba142420f40eb859e03ac13b4481897639ba23dc2b118150b362f8828882eb0f6c0ba42cb9e2a366c1444237888e11141de8d9b0835081e052814b023b047411b41758bd205d2037c4950df6376403740e181ce0bac74280e705d60384385832d05922db450440e18936038410382ad8a520f4a103c0e705d61c2c15680e103320cb416482c7040e0d0c31185ed03de302c12d812d02b5081e07085290cee039c175870b055a06640adc3cb02b5038607382eb0e160cb417e82cd05960b24163852f02c2085431883430bbe17b42ba81ef0136081c38f80e1041a1c42070c631068615d42a9857d078e171c24d847b04e210541d680770d36120432b87330d3e038405b821f0c051a6e38c80e10d361a7435a86ad0d8e0cfc55f471f89361c2c318834307a615f238cc0b70172246a388c7110aea07bc0f58569008212e40c54713981e07ba388c54506860d6c31545b78c661c1c0ff8083080d056e0ad81c30b6d1c3638186328e170adc0734703874e1c0c1d7470580061c1466481a71bf51c160de8cc68e0700f4423470180061c040df81a51c151c0671381a91bf51bfe0b080e68dfb07341758e4b1cfd19de0938677083d04ae1ae863102560eb236fc57b09be15a236dc6270af9180e48d866512310a061408c768b6f06ac65e452f82ca039a0f4c1ef09de07a2210c4590b160b620d9c023014a0262073c49b01ce06cc0878ddd0a5e15341698b650b6a163c36f842110ee202442e887304922142210c675112221a4406842110ad14be29786750ce6227a2d3c859109a224c410880f0db611b20d9c0e70366153c169859f0dfa166e43884498cda22320d9c88b0ce621c2073c0e70366112416985b70b4e00bc282c5e1079e06e42af83c083671124169854d05ee1414073844905a60a3423a8d57088e153475f82f7093600bc0b58cf90b360f3c2798ef100da06ca224c0e7078b045c532866f14cd0c1e4ea866f13a5045e33a86731575039e24d80e716ca05ac073860307961bfc240828d089211142238b6d0ba6153c2a681171dfa3d3c20d85c7052a0c1c1ab81d10a72154c32b87330d160f1405c89ca8dff039c2a782d30b3e1bf43018a6881cf039c30182a483e307c429483a8854b299c3328a6881cf094c301849b079605ac2dd818d054a156c2ed849503720f6c07386ca854b084c24a8f0f04a6032437485db0a4a039c15283d30c5618c46bd84f102661bae1c8838719a1180e24d86eb16ca05ac375854f05a6167c37e828d088e163c5b6860316ca19b47a78a2711d62abc2108a4a8dfb16ec2f081b88dd71bac377c6730cda2afa375c6730dd512761ad849c8dd71254787822113cd1ba605b80b91215105e24a8f0e82ff0734178820103d62c742ba80ab02fe105a373c57b0af2147c19a46e3843a213a36fc2d30bc2108c13f46dd8a2a14241d746d9815607ba36bc3cf07811b461ea841900e23c4a24ec5db0c5614a424e46c791560f34464449d87aa12542ed849d0d8e0f02365c41d0d8f106408c87208d8b2ed40f646c19d3e155e7938134892f045c24b8efd0aae106a2e1c5c30c551a8e76c86a31121198650e88e101e22a5229ac1d103dd05ce31d81cd02e5082617a8023014a03ec0a640e78bb62d1c29480e7025218c20adccc9035a37ea07ecdcf09ce0e0a073c15f0bb6125431d82f5027a0ef420e8f2f01fa0f6c1ee80a5029a03ec01182770132056c064866105b208241d280e6812f14d404b468d8d1a24fa359c0b712311aa63548a1314fe166453646a99dee28542c98a0e8d4b21a4219886287531a0c78a83a482232284219889481fb0bd407e811107510ef622383bc8d47227c2cc88568d4314e40dc4697903610cc40f430b8c1e1abc1d6430786160c1a349c3db08391a46357840707f116361ed858c8d0b046434243a9829a029605283a88d1f07340f4468d8b32164c49046858226008a305c60b114219bc451460b8cca19a444f44f789ee252c337894c89ef1994334894885570aac33984f6855721ec332887882ef177430082ef0a9a0b4c1558e691d322f6c0bb430f861e3b9a155c88505561a1455986690c150aae2ee82ab0c011a162ee82d30c0215341778b6d187e0b245ef468182ca180233ec5c704c9196e19b82648c8b08bc2af81a08c070bdc62345d385ee153428282d288a7158c2298f0f088a09942ec85d30c060c746144417882e083a310c54f045d180e1178f9c8753029c011433d8a9e0ea46a2833d0bb23e722eec8850bba180c112899e8c0718040b485dd0c02221431082eb0c062b42115c4030455188610f89f88c0b145c2fe45dd8bba05a4300c8850452) (q (ReplayFast.packedGroup 6 0x16cc192866d1372094c1bf8601084a26c2316c3ab0cda27a22d9c5b30c5a19cc4db462d856a19b4339873f140d16ce2d982210e81175e2eb8c068b6719cc3368651157d083615a85b3041a3e7c3168633046a147c2fe47418ce6216239fcb2904050fde2b183f685030a040d681c71a511cf60da8d4e82a304245e381508e6308b40c886a702122f1a38dc731196a37cc0da8dc682430afc38d400d801a002409047318e6206a40e08cc28e63383c0d38cf48dd71cf437587308e7b0e041c6838f19a51cee674837b19b91c5e023835084eb1c5c00141f3825e09d40f947278a1e06e232ec7271d3d0a0e15f82828c8b178467c80b10a1e0daa310c5430a920c7414a85a684af178421d825684df042413786a68b4b0c9478682a3145d108e2f082651e1e111412743378bc2191428281a3079e16947b142578bc20dac12b8549066e0c72196c42306590406148824681f303e40808022867b0c7c19e84451e1619742b286208c8b0f543224337866e362239cc51f066a1c4a2ecc56304ca176457247379e5602d21fec47107f9122624486a68e6714942a5857c873f0e7c1b144cf845a133a226c31d1d010aee2af82ba818f073418882eb04c61534169844d018e2f7a0aac1550d6d05be0b78ecc849b09345ef47319c6a0e24674439f873e1c9a200c06b08011c9e2888f15041d1c7e09e82f502e500862ed80208e3b297c2148a648e23288c33a8a0c8e1728e433a8a468dff24a433a8936887712dc2af843a88b72224555898d08b6239a154cb6d05511bf6430809f12d51bee4c782e511151b66475866511d11a7649b86691275153e2f0828d05a6153c31084450d391b1e17585c88d4b271433789c285530bcc2d6839d055208c457a44898d7a1cd424441558d5a1cb40aa469f882619a4519465b8bc2196c2a48e808d3b167c32c855f0371027604e81728d370b4c2f08cf90162143c13f425b859e0b0412d469793f227ac72e89f68caf183c0f642858c620a1c142851f1631191623a8f510b6916c62a9855d0b6117be2f7897f0ce626b22f7c66d0cca25f22d8c65706b639422d3c3db1e6906be2d381af12fd169e336866912f5168e74d86650cd226a2297c85b0cca2162293c86d0cca21aa13bc56104ed144e4088665101d132648c866f122d12e64f4866913c9060e0c1866f0cd2281a256c8eb0cd2239a250c9910cd2263224fcf6f131d1276441824910150cfe41b866f107105561738155067e03b404d825b18a207ba23dc9070cde241222aca550cde294a21ac9650cde259a210c9710cde25ba209ca350cde28da1f0c54b08a90ace17785ad073a2db402782b3058e2bd213bc5210af507d638c81f4836709dc0d943b3898219121cccb6d0ba505de01881768697175c2f743418c460f8219cc031105d0cb62f082f3065a09fc223864b0a920c741e78af886530ca40c6432d85e609fc32643298b76156c24e42ad94e21994537423b8cd2275a0ebc21b12f506be33a89aa8223168c2d881b881cf0ecc0eb403181ce0bac01881610c5e05941878311039a06bc5bc800901561bf2070c23b16f101be01c8b8d1f2d00c6073816101920384088816504ce0f5401882eb09360c3c0cc860b038a125418a8ec50b92157c0ad806f02de04a471482ad0a4e02fc06742ad9d3e152c1e980ab0a5e15f2070c0e702220584133803105d6085415b8611187e0b1c10680c901c20ab41948665109a216416c886a8653213c42d886d05b30a4c59542ad83ea199442680bf104107d642780bf10450766434866f10d50716425866f1099044601881d903ea07145b6811104a319a444441c58062076430580e703ea0ac40b08031038a19944268821112617ec2e38695086222020e2c0e703ea0ac4175830f01c2058406481d90062126c427882310da064405f8d5f094207146b182ad1ac907d60ec80e705d60c3c0fa826305a60a6c60d8251065a04a41de429b85d630fc128c2c9141107d607382eb061e05840ec803102ca07d433285a683eb216c0fa829310d907d6451886d112a216c264881083b3039c0188215092a3b146ee816f02c2056c06481f503b20b4c27984e5019e1a5c35280f503c610cc30d88450322370a0f1c0bf1095076607382eb0b9205841588165051e377410a80310b4e19bc4488869101a132442b4199903e19bc41040e181c60662060c0a502963baa020cdcf095a07aa018c0e7008203845c886ff03b2105c1958311039a0bac77980c10ac237ac18786c3083e00c41a08b5c83b305940d7ce630c9e18bc37e416f8ab61a720adc2eb02661722020c0e700823b3407082eb02c20c3c064815b033205bc131854d05a60a6c22384450af214841cc81ae82df13dc05b81d9157a05bc332865514a2280c0c88d6683b319a43378abe82df2af433285fb1405056e24d83d30af215340b7815a835f30cc20c416f8cd219bc21a8aa482b705bc0ad4183940a1994501416f8cca087c501415b843e2812075c0b9016e245a020c04101ce058406440758cde2af2020c0e101ce0bac18780750a0e15ac075869b1ade15a42b784b903a207bc0f5804108f6059419c815b093e0762075c07501ce0bac18a832d02660ac40fa856f081e302c1e5816e80eb039c175830f01c201d4099832d024e0c5434d8251083d01d607382eb061e395438380e705d6) (ReplayFast.packedGroup 6 0x2c603d86c701920c545c380b1044a23da058c0b9042e0b6447c409782ca01ee09f887101ea04fc0d7840310ca079c0588cf90a1e025c3008ddd0bca0c742da807b139a274c45c82491375025e201886503ce02c467c849b080a0a4412b84750fbe0a340578096852310142018a6b03cf14142a7837f139621c410d8650835f079c6ee81af027e03d412b8a6a83cf04fc0f3881710ba06bc43b80f50392180424d816b0b7a10cc43941e780f604fc0f38601082e272a0f3c1af027e24a453281c90e1501ee0f38601027e06bc07a833700f5079e09f855f080a06bc09f80f50bc208f417b854d0cee0dac53541af827e03d4282837f0c3904fe0f3813f035d079e09f80f508a6153c7a1413f8cea079c14884030442279204bc50f093204fc2f0863b08ea19141b4856d012e1a62148c1e70cea0a443008177082e088416942918cea079c07a849b052210ec12b8221068e0fcc2114347884a27ba148c1e704421c2c0f3867501ea08f414882d304ca171c22e86fe85a7089c4ad429183222792101c67d08b9079e07a85050c020dfc2a784530442089c212895481eb0f1407a80311e22253a07ac31b01ea1774759840303ce10ac2128291068e087c101852510de0b4c4394347840614944e489cd05a71a5c1a38e76852319cc080c229043a213207ac5dd02be03d458482650b8e188411688fb05263ad207ac0f50b4e28e43398221138903d634280f505260b4c4e540f58d4e1ae436786b70d920424182822d0856117414885c71ec209ac294818f0c6218ac099858f01ea0402342c9290ce624e2310ca390ce629222d3c86b0ce62172011c6851dea008a122c2451f3114162dd8213058e0af42d386211dfe14120e5c22d03961ac4236401d889e00722b2c8a911b2054605f815085bb236c33288d885a70c2439841418282199416941f78d4e042409d82dd052208b40fb41e783ce33e2169c8b502f6233a0a0c141116d098e1478ed6822b0c5417782630a9a0b4c22286770229068e5db85650345064617b854d0cee108a0c6c5db0d9606320a8c191045a0a4c0a845238dde1b4a095c5230255054618281508e8b0c5c6cb424d859e0932266c4710999040616e81008e870bbc74c445b880a116a21dc4c10875169e2ea85a6876712dc1d94321822e26ca181c23d0641038616780e083ef0c0c0fb474185ee2822012c63d00491cfe483883900b626b203dc07b14c904ae2ef812a8e0f04bc00b42df85be05ec34f46fb81fe0e6a377c425085a2aaa369cab108662a9a34fc293048d1a6e15e8c36828305ec46840e9820a05040744699967e103a34bc4b1040519ee6d9840b1c85186630c86d28ca325d4212897685fb20c417e882b084a0854442461d94c217f62128a5e8bf322bc21988b2821b10b408644ad914a23fa035c6c300d61b82233c50b0a55096612c852a88031b84107407b8866297a035c517083d0196200806b00ca01ea232c4bb096e17f2190c17708b60c8408b80950bba05942dc8885047625142fc80b50d6e1ab44728f31132626842188669130626742d6869888b711942418321022e00c411d845b02ca119c2568665111623a405a8f2b0df512b630e88ea88b700c424181650b72179c256861d0cd2116c39b88888c3b120c446861d132108ee158823a88ab1154334866514a112d625a866f0cca2b2a25acacd0cd22b22232c117012a00c440c821b11fd0c86300832105a2179c37782d10bce0a92190c3c5065a00ba17ec831086620da0aac5250c55045e4d78117056a025419082e90cf612d45b68611009e00c40bb8165058e0b2417e8945041a11947c686651236271c46486a70212055225ac4b50cca27a225ac90f0ca211a434b895d140e213425a82e48d2f17fc2d68e5d0bce1a6434d86970856276234dc4250862276a328c165118e2dc42d685e70ca21a644608427117519ee1908117062a013a328c8c71cba22fa190c117064219cc33289d708c20b444e68425139d0b4615a85bb05a206342ad81108643045c2308095093605ac08b82b516e2275419089f108623e344ef827f8bb61a5208bc27f022d12e633489f284ff0ac425c823b85d2172208bc23b022e27942dc8675139e10a44e6423b822e0cb411d827f13a508ee1968675047511962348465117d1466153811b0be20a2428c841e860f231433788c6822f0c1c33a811683af1ba441f409583ae02540b089ca8c972314798895a83af075c04a816114190dd621683748c5b027c4b144138826199434f45ef83fe19ec38342ad943a199450d42ab92ce19944b441d782c2025415581d70c0219442168a6483af094c0b08031065a075c33782ad10f1075e0eb8876855b086c4be42ab8556058401742ab82c2025415586011e660bc45b6820d084a0ab22afc21b12e50aae01885e70bde086c1554449884a10ac52c4375884a28aa190c66d0ce6281a13fc66d1409045e3398a02812b045c22480950cea26d204ac11708920c9424d866d0cea19cc502884b14061a6c4328094822f112408b86751445045e2248117035f19d44444117822e112419281af0d3600ba0d7c11708920c9424d815f035e025667c80b1064202bc179813f0bc20cb42af837504fe02543258b3f0ada103a0d7c21b035d045e22481168b6719b451344498c5a16cc42983ab089118b62d982210c5a))) (q (ReplayFast.packedGroup 6 0x64305805d06060ba400d845b041a063a027c0190036104c15b804f055618440bb832b08560ab425485291e0616da027c019044a006c2974019809e0144158801880a3013c17785f500a2013c00d807502ee258a03ac42d06ea099c4b24051844a0142027c31500ea013c03a83150162006c4b1801b00ea171408b821b00a101d611d80510036089403a822b00f7087c08b4075803610d2028c05101c6221400d807b0a9e0eac1bf8075104d01ee02880e300f62212071c01b065a214a03dc05100f6101424d810c8123006c429407b803616e4429405182ae0c54058832500360144413846105f901460ab82150bba014403ac01b084a215402e8217022d014600d846110a5006e00d805101220e6403d807501c607144b940e3844a01ec03a859a812301d403d802e80eb006c02880c705de3a1403a822500f6128203ac07b00a2006c1778e8503410146028807b0305014609f801b0622024411e81651d0a0adc03a82bf05b60b040b081990bba014408a81cb0d7e398c082806901c612a429485df0dc217ba071c0e3044a240421888fc81c7120c05988ef00f608f435f8e63020a06145988135020e054c35b86b90d5a1b3c071814105ba08b41498305195206b413540e380f604ec33280e283972de45c18bc30aad0456477807b0a26045429380f1045a0a4c54b824502f620e20ccc09100f6109455786651559063e2128114827f01ec0c78177027d063e048807b084a12d2048c07b0122060e0cc82a481230594048866d00f6060a048c091039601d600d832b051e0bac0bb807b02c23a1418784f708aa0724267807515c1024603d82a5012201ec36c807b02c207640f38665031e13ec35586b5044a1cfa0f3c5dd00360c4474282bf00a2058403d888d13223cc435586b514961d1c49d41d980f604fe2d182250c15024609f866511d2006c0c7866509f602440b08e8505820adc35586b503b214a4258872f066636dc05983851271024633284fb0d561ad403d805b0121076635586b50856016c499413f80f6223411289908037006c0bb807b03b219b409f828d08ea1094557413f83b204fc03d81998cda06620ecc01b02ee04fc0ec828d08ea17f20ecc13f039701ec15241c58cda26420ccca69030719cc55f413f847a060c0e2801b04ce05dc14d807b084a12e44f7401b838a04fc00d418380f607140c181610c0606640bb861103960a4c26789e88397271433289c6833301ec0e28199044a006a0e2c21f003506664af866512b904ee172846d132d038e172846d133102460b084f68037006c0b0807b0b35006e0c7863900f608f424d80e3021e04ec09e832f1e5a0be475f8b65098612dc260851f033206bc19184250c021734383801b01223c1a0d7c2af066218c209dceb301c7059440c8843035e063c72e81c5110a038c0ec880b0c6e0c2409d82e1067221840e5888283b301ec44641c5835e063c72e8425110506be03d81a184a222320ccc8730cda22520c7c07b111a199444541159126199444a40f5817e213205acd7d081235da04bc2e1047a05e43578fa7048901ee04b816100f5025e03d809705de17d411e807b012e03d408a80b5031e06640d081af122e105c4a141af886606bc20b8337122106be11289028343087c0c74199816a10b449b40b580f6059404b80f5031e066405a823d00f604540d081af082e22f20d7c225116106860cc80b5047a01ec08a81a10d561ad40d784170e8e26f20d7c7471485066605a807b033210b446288d704ca098c3a14199847a01ec08a8469085a396432f86ab0d6a1a9c52340b580f6059411e807b016a04560188114816b120c05a86b70d5a06640d081af066e086c2fc41af843622c20d0c4690cbe3cc42368617066e261a0ccc1990342086c45941a18392234a0ccc483016a1adc35684690c32197c4c681c90df9063e07a8097103201ec0b2818f0342066444241a1882e0cdc41e884b100e0924422419980f6066413287430b8e0a3c7638860833320f40e4884a831f01ec11e8199110a063c08ac1150d8d066619b8861093a22220c7c18f085a20320c7cf651cbe1adc35c86ad0d9e197c75583eb10c103d603d809705de0c3a04bc09701ea055e445866f111103d618d809700f603d40ec819902ae099420b85c70bba3b1c0d7828f031e0fda0abc09701ea07640e28157042e0cfa0abc19902a205da07ac07b062a03d42fa82c10bb103d603d83150162025c10a82b701ea17740d0884d02ae20f441282e30d6e09b4149817b0d92171c5f982468343054410b882881eb205410b881281630bac61f409780f602c404b80f5044a127a07ac2eb061d025e07a80b100f6025c13284170456171c0d085dc835f08b4182826e834309b41128420812f03d40588097034206bc35283070e8e1adc356864b1e6219bc4ae41af8436127a0d0c07b062a2e1c06480f5016205dc363815b051e04a40d786a502123b1c2e383cb016e0684067856f1a9506be2168151148d03d6058807b062a03d4363847b0436132413285631d320fdc1608b0c81eb02c411e80f504ca3c3c20b844f088a07cc49e40f5843e1322058c31b00f60ecc18a80b10ac617dc2fa40b180f60adc058807b0d8e08542ee809701ea04fe112895281eb11fc05a86b7061204ec36380f50c32159431a8dc1045a234a07ac15112d5) (q (ReplayFast.packedGroup 6 0x16ac6c9831880c704cc319402582ce005c02e8681004a1bec00c8a6300320ca44d3405180322ada012c019004a059c00b804f00ba1a04443801914c60144788806880a3089c00c89a4804b00640b3805d0d02005c1b6802500a221fc26385cd0c5204cc1e986ea80a30db4012816700ba1a0400b84c70b9a18a409983d304520142012c05d0d02005c095832e8047008c48f85931245008e2ca8540802f059c011801700ba1a040128706802f005c011c531009e01743408417129d005e039805d0d02008c0968017004b009400c807a8047131c75f84eb00ba1a0401180630246005c38a808f1e6e14ac263805d0d023afc00b8715011e3cdc031804f00ba1a0403680a503c9018e75f8543098e13ac17c847900ba1a0409e813501fe19e479b85c1049e0f6c797806307a614ac37580808047006402e86811d7e008c290847905f2150c127856b078201ea011c01900ba1a040118123002e009403dc04f013a3df4087866b044e268a012c4950b7a01ea011cebf0a86131c275804f05f211e402e8681027a04d407d814b01fe03bc79b85c1075a093c2c2835f1e5e008c03481d3004a026410285ee80d301a400c89d0814b046474f409d803225e411288748103006452d807580322a6c3358a9e80e700642d28a7905422842036c01914b6088c4c24069803221d441a82191091018600c8a5b10fe08844ee404f82ca013a028c0190dd6296a027c05d0d0201d417a816702be014405281cd009e0d0c73481eb014e052c771806d00c201a41858072809f0294028815f00ba1a0404082f51cc61afc771809d009d0296028815f0191020608c806d083d01ce1e986da80a300640b38b651666020402e868100ea0bd424a85db00e601440918113014a053422384190b763a7a039c01900ba1a0403a80730bb612540b38119083a162c38f8709027501ce2ed849502360e94341807300a1020603a82f500ba1a0407181cd0182178c04083431cd2013c0f580a7029603840898eea81c30b1c0704081839a00241af808106160d0c0f540c180ea03d402e8681168e038c0e682f51e5e0ef407b814d040e03041638b7881eb04a434a40e380322d9407181670e12006443a80f51135041e29485c281ef03ec07b81b281c701743408075092a176c5a38051025209fa028c41d1e5e0ef41ee805080eb059c03a40918d1a252203acb650a6201d40af82f500ba1a0409e8173092a37742b18313158e2a1203ac07516ca0254110801913fa19c44ff4075803221d444c8b650ce2226a02ec165003202440b381970032059c43a8075003202440b381970032041c0b3887501ea017458480e2820f041c0488167022d041e0488b7101c70064071809102ce041c08b40e3803202440b38115047a038c086410582a60502048c167020a0594048815784520252048c019012a0244333817702ae0174433889d1612100c7878265106a207422785c702120bfc36686c905be163c2cc8efb111d05de0ab809501220174333822900323af444e4157803202543ee8090813b38ec3474091803205dc048801902ae02740af89350032060c522417782be00640ab892b02ee28ec0c1c01917d6133a0bbc01914f6027604e84c71d7e0cbc2d485430a3e06ba0abc019013a01740ab817715be251c00c8ebd0406293a0bbc05d0032114c55c4157803229ec2298a7c813b027404a866b0127006455a407b88f204f42638ebf1e6e024c03d409d82be00640bb809d02ae2d5453e415782ae006414c805d030624d400c82650b8e3b1c113896c82af00640ab824b14f5027600c805d05ea073404e8adf098e15345ef4183803228ec53c81c91255027617a805d027a02720bbc019103a226c44c889d02ae0724433415785f211e432d805d82ce01720a9c6670ce228d20a0ca370cd628ca02ec05d020a04fe00c8197027700644434117803214f208ac019032d04362dc888e820f0fb400c853e820b006451040e381c600640cb84291131038e00c8429145d01760af805c80f73b3c18e405d82ce017400c893480bb017411481670032038c02e807b01eb199c44e40e380ba038c03d81670032212431a81f70636219a071c16700f6017407180190ce208844fe40e3803214b204ac01914c501ee0b3801900ba01ec048c229113501ee02e822900ba2d9400c8075844620d202ec1650032059c53140518412002c0d9404f85ea02947344031904202e448c402f816e03d200dc0b90d650066018805d0cda014400d802f0b5a0ad45d680190bce18042dc8425009d01760178051003616b42dc8019056a179c5d684490c01013e2158a94805f00c400c802e803700c400d85b3009d01460188019030500c6018801900a20b4430084610756109430e8673155901460188019003601441bf85050c02109450f40518036013c3398a24809f006400d8a0c8063013c0288031051a11d4291405180ba013c02884170b72148a02ec04f0032006c08b80510b720c0c38e867504322632028c01900361c42027c3c50033013c02e82b300a2017400d862f012a006434e405d82c2014400d891c80a3013c02882b300a218bc00d8117043e00640d04051809e014414d81650122006c02782ef00a23a1408b8963079a1adc3568f311195014600c801b144e19a4511404f80a2006c02782e905623a6403d4051809e) (ReplayFast.packedGroup 6 0x2ee2398639012e1bac03284a306c6130c26080f6814f0b0c0858e80812f0d347a380968097190404e80c702d2012c0538641013a031c73e804b0a3e14940b4847300d2129c22880bb063a167c32682bd05822b944a740bb88e61bd4740859f05821a82053c641013a031c73e80bb129d012e320809d018e059c0b4802902c639f42708069183e1cbc31986310b5202bc1a68117014e049c0878601052a150c07381870095043e2028605001a043a053c641013a031c31886330b52045c60f80a70946059c73e872f09c204f430285ee827b00a4320809d018e11cc2708069052a177c2a18e81058214e422b841b1b0e1b0208bc5e1045d044e2568818814f190404e80c70c6618c439781631cfa138404481250c0a029c0068127021f3c741c140a78c82027406386330b5239f427081870052190404e80c70c6616a460f834d0c6202246fb872f024a18140b4860109c2029c10b82750e0206fc0d28e0706de380a053ca3d014e0a4c14b8a0a8053190404e80c708e639f403483d10a52185404485730a92150c0878c1f0c6618c43868029048d043e0b480890c02058c270813302520ec4765810f06aa16ac266410f875e0d9c5738e630a2a043c089840d19f633bc1df8c928227329465083bf18fd043e0878113022e10340e08dc8822f367c6a483bf1b45044e708840d1b41043e0da810f081a069c6fa410f834e3662086cc7d081a31aa04fc8e3013e261a07dc0fb07220e246c540fb99320e1c64a40f786ca004c00a81448177190404e80c708e601a42b8851f1d020af42fb409d8176150c2a481af013a11cc05d85710a3e0c74392834a813b399c05d854d013902ee0348e670af215d429480bb013a01a42ba851f0a4a11cc37a8e810b3e18a431182bf057a0b040dc8287050a08440738158817739f41e940698c8201a406385f3055202ec28f8e67013a0e643a085370ad1027604e813a8177190403480c7021a15242a181ae80d3043c2a1854901ee01a40448e7d0aa602ec2b38e9d0226045c07d8169129d045e1028473094e124c092808909c2131c015862b0c6602bc07f8601066204bc51e81170cc2122449741179a12071c6344113821e03dc089864700c5044e07b8473074639d205dc10f0176067c2d5859f048a0c7205dc10f0a9203dc0348089075e0ec405d83930012167c39784cd0465043e07b810d80d215f207bce7d0ad6043437a40698ada190403480c71cfa03dc086c55901f6253a034c0f701f6399c0348e7d129d03fe124898080d303dc2d4856d1cce03ec1ce856f035e14dc3a0806881ef15b432086f5018e0abc5d680f681f716a42c340f78dea0f4a066c3d10a52132c13b87330b622bb205cc2291ebd02c646f8147016211f44e48841044e39f44a840b182c613840a383a1147a14141bf86010162282c4938f2914bd02c673e82211ef5025e2d486f481270d445d8834e809f04ec175830f018e19040b0804f022a11bc10f80b101260c542e4822b02b617d414780b901920c840c7814101ee2e1c11681c9019a033c2ee809709ca05ba049c21f05d60c3c11c80931d0a03fa058c2eb061e057c742822b04720532027c13b022a02c402781170456097a058c65305d60c3c0638161022a013c11c813d02a6043415b8e85016203ec16382c910661adc364872d0226043c13185c70bf5044e08982e30b3211ac29d85ed02f21a7a131c63118061ce211cc0c70cc603ba0c2c293099d006600c8a230d520c045558599002e12cc47a401982d20062052c11b0bd208e478980a4818f014409d811504a2013c0c28267018e1d0416480b104be087c0a0c15f01ee0504190425f843e03ea0c2c13b00a2045412885d303090946112812a82cb059401240b9816e02e40c7420b80e6082a125c73306661b9a04ec2290139011625d804483ab0754446424990fa027c46f417b932a05ec515424787a214a41d386310e5e3e4a122c52907a214442878703071508f602385768477299c0d0c66314d1065e4b9809f11b9011e17680471f41060e1f38182828309240a041858342061410e8196843700f479042199bde0d3c01e8134842f085c70b838d1c31085e1c383811c4d038e33380e2841b08346458d65034e3562106c20d190606a4640420d83821cf2104c2091c0e069c6ef4209838206d46df420780063e247398cbc840b08141c7838d06ee337a102c73b07220df471e420389aa38920fbc409081636d20f9c27104be072e27681ca83d70a9c7c241cf85aa073a0c6c18d088e3aa2043c08702460e6a0f3c473077507960218eb083b33d1c362409182c6204a011c0230121075604f88ea8397011c1aa41c586861a4c19a41b3846a0ad45974183870e1b5473d81828033006427f41a180321c220ccc0190d0d065e00c8848831f006448a4185803221d20c1c019086d05de00c843882e7006421e415f803227020a9c01911a9053600c8a4c829700645544141803227b209ec019114d04ae00c898a822f0064479411380322332087c01911d9043600c88f081ff00644f140fb8032230a07bc01913f903ce00c8a9c81df006455c40e380322a7a070c01910fd030600c8984814f029c06081a91b4e102c70f40c19bf2102c6ce40a781e63732052c5bf0b19026605584d8811f0ccc040c1d5042101ee31e863f037101ce15e872880db)))) (q (q (ReplayFast.packedGroup 6 0x4cc0f68dd100763ea404281ab002a058425184a5025a080c0f682c505e207bc16781d104b604f4063858307be147c088402780f203046e78027015a07b408b84ed1b2215b42b8872b0a8a002c0048e63076a128c1f7823d02ae18041b280b302c207dc63f840b190d02ce34782bd1d1901e603c80c11b9e07b202cc0b30082033c02c8123830a0354091405980b2033c0bb804f1f522e040be851706f2049c30080f303760232091c18502b6036c67f4059819e013c238817700b2064c30083fb0246032a0c9c17707aa180402cc0cf01660104027817702ce02540c980d102c2083c0d58058832701040c9807d026606120d5c131039a082a0c9c0a90355061611780d10273321c0a38c84819f02cc020804f02ee0254361813902c206141ea8ebb1f36033a0c2c04f02ee01040598139129e02540b086c308e20fec1fc867f03da15c409680ce82731b0c23880270cba0e7c1078013091e0f5436881931e9603b61da8414816702cc0278177012a032423e8217045208ac5338a69125228e423782e7070a1adc35681390cc603b45328de502da0f5450681850c0108be638814718e508ae0b388dc842f39f40604041809e059c04a864f0081085631282b88083013c0b380990081084e05580848423054c0d5cd61035635a2102c2051af6054c6bc4205828205646bb4203840635c40c38d788407051c0ac8d74808708a44e540418086013c0bb8167012a02ac0b080d901aa1974020808719ba051c0f28cd080832e4405781cd00822de415e8205028e05641018cd2840b333c0c38cdf040715bc2b8817f1825058611486e88087013c0b3816101be010c05581f983f201840ad81451ae23a8c6ba41f99a8e347425b8e9f03ef056c0a28d78808701840ad81451ae635dc0218d7a82c3013c0b3809502c101060e6804101560af45bc416182c232240a9810f0282321c6428c8b0087010c37c4161813602ac0fb8c85028e061c6438ea302c107de6a38715191615d40ac8721190d079e67e81871a05078e0ac81871a5d077e69881871a7505de0b4804e82af3e841ec83fc809f055c027825080bb017434041619916193c63b414b829608a4112816102ee165c73e896082ef39f44bd4161844a08a473e8974829708a4354409582c608a40b08094806b0f9c01a84dd02ee1bdc3798344820301fc7a340ef8052032a063cb1509860962028c3250cd619c408080ef00a2031c6ee82570c0210a40a541019cfa19c43358abf08fa0402095c12b0cd6264423e8f5483b307640fe81f91b4507666a481fb1a99063e25f840b040500ae0c7802a83ab05a409d41c98c6618c40e4857a839f01cc74641af8a8a06ba0aac55d0ac20ccc1ad81548393160439341c7807a024a0dfc447077a366c06541b59a6a102c68941a5841e253a0cfc03d005a0d3a0ccc19902a6051c71b41999c66043c720402d88e200b20c8cddf028e376a0c7c40b081236e20c6ce1b028e388a030c38900c1061e1c3806080fb01f40304179879201820b9c38f00c105be217806082bf109c030415b86fa01820acc37b00c1054e1bb8060829b0dcc030414786e201820a2c39100c105061c6806081e707dc079413d85ae073a08bc50103b1045615f824c81eb079c09f401180f60042038c07b06d101b6036866b0ce22afa036cabd0cce2aea018cebb1f3602e2017c4e70e2d00960178030804301c4012821305920af4788802105a208542ed806d0ade15b43158bdf129d01c60128615004a008424a85db088e0ef420c807101ea1c82087c38100c10096129821502d60b4410a802481ff3a04262864881f7180477285dc81ef1754349402b9c9a36c420f840d0c0200ac2ee40f39b5a103472340f187c60182075c1d51321038e221857a816302c446540e1844e3dc2060c225045225ca05dc0eb03c6207a05cc6eb07620182054c35900c1027604e8d1b03be34e204ec1dd03c2378204bc0971146227c3358878812f025c450866710ed025e331867110f5021e1d7820500c101d626d808e80cb0194030c06114ae05a40708225009e0302030c061017101b6248818c80d315142ad857880c301840348a8c80c311f403040698cce01a4114888080d3003c3358a8880c30384113806901e60184007807480c301a407980c1064a01840708115067a0642034c0c10ce22a2419280e316120182025c6130c3618247294029888e1c9200ec48f0151003e320809d018e11cc014804b001e147c3138f050dea19342b8831d003a129a007c04b056e00a4320809d018e39f42708167026604bc057800f080a021c04b806901f601b404f80bb115a08941118808817703c4058c62d10a5027e04f888280db01b4699838918ed01b60c1839118e101a6320809d018e00a40078087012e01a42028e7d02ce02bc025812f026617fc07f806c814f0c7437a406d82e61bc4387806d1a0e342c68484d709f21472036c1730dee1bcc03683b71a6501b60c181c718e1003e320809d018e39f40b380af009604a409782b70052058c2ff8601014e28f407f800f012e24bc0848d151a220664682400f813a1904063804b0052059c05380b11cfa03fc057813308e6003c03683d70c0a0a02053c641013a031c239804b056e39f40b380af014e04bc099802902c602ec2d58c4706320ffc15e82c10e5600247318b79129d) (q (ReplayFast.packedGroup 6 0x3bc25385f11b3602cc74f800300123c9c04980b8804705cc0a9810f199d00663518019004500d60a586a28027010c1d4811b091e00d40098f131c5217a42f88f151d3e0024016813502060a0c0708a3117de0e0a016c3d5025e00b2009c0350752046c04a82a71aae3cdc7828013083e09a403240138b7e11cc79b8d57091e3c54009841d02420f6c2e88e8080273a7c00984730c72093c16180ec812b00d41d4811b026a059c33c809500ca3c5414485f11d3e3c9c12a8382812b0254078857101dd03c678a8ea30a160a2479385e901e20d0204ac48f012a3c5475182891e4e3a0c1a0409589ca107c20d85e90682111c07f4035891e0ea408d81bf094e04cc165841f1bfe17a40a48035090a15c407f40358292046c09982cb083e17c42f48dff02ce123c0df84a7025a058c1d48405043203c418e8e7d0b82025405784f31cca00d40288113003e2d9a01ac1e3032234b46848d330c3e00d20a4c11b02660b2c20f85e91bfe05a409683a90b7e08c458a82f10277030405f40f185e6038202fc2a7025a0f9412e82bd1f52017a05fc0f103aa21c433580bf111903c644480f1001e222a078c0bf111a07546ae40bf83aa21c409d847d02c902de26f81c8812307544158837016e07540488885106e04ec239882b091e058c25388130cd6005c41d4091812207544154091906e024405bc671107102460488827106e16e42148830812320dc09d829f016e20a42e5822d1d6a024205bc8370ce219ac21488391076095c418409b8cce222a00fc0b7003e21c4111882e80a339f40078eaa804302fc41e401f82d2016200bc01708fa016200bc04302ce007c0278161002e18040af816f1396299452f845f08c228e40a88a0c803f058400b8601009e02a40b580b7090e010c24883c7169a1aec35c868b0d1203c41e185530882196400f85c70822042411089bc802f00840b5809b044227941138051002d0386239844c8137058404d89cb02c2010c5338e7d01c1026e0b088dd02c20b9c23789cb016e122c0218ddd004205840a780c90922397c02d86b712e629943568149013605ec62d8e970bd617942b7855b03722d9c1f082b882f7124415e82c900e607a42a2856d079e19620b5c16110e2059610e884282c305a402141578ae206ba09fc2f11f2e07bc2ba82cf0a3e004209ec21b01d1004659b801082631b8c43d40e181c2157a056c167027e059204ac095015a0564717411f95760144533401b8e32198c00d4117822e33640a38ce4822f056c0308e3282230444668815b1c550446030814719b904060308c8c81c7005c4b940df8e2e0fd425b854700263a7a06ecd991946069c6d040db9c62056c66b40cf819e05640a28ce081b3123c36184f50195033e678815b1c8903360668cd5030e33c2066c061028a38e205ec0bd19c2051c66a40bd80c2056c71740ad812a38e200bc12b1319000e00b80030bc6046c1de4017888e11c423b80cd02d5000e6ee80b3088a111c6f680170236106c20e85e9019a05ac2398bef1d463c9c09a80ad012e01f405e80cf021e33b40018c9707d2184c0bd40bd83b6033c0878ced0006325c1f482430179033e64a8cab19b2090c3098a22819b125c08f40b3827e11c4223811b088a107425282a7043202cc05c841b019a3c5402f40cd854e178c28c8231057a0962059c13f023606fa056c445088e3d5c2748467083102860278a8e812b061c0a38e4480d7056c04e405b8e6e0b9202cc3d3009f0f44021c04f0275010633d840d081236aa013c6ed00d500560bb80150452087c4e54015845202540bb8929009e05dc00a847d07a229a4060848d061a016c73e86bd14ce1cd43318a650a521ccc066860d09be072413b848f0252071200ac01501b2009c021817d0266025473286e5042100560138043002a01040278177012a00a409386e5019618040da80d11cca35dc2058d4a8087009c00a804102ee013c04a840f00b2010c05080ad19ba051c66884e70a56142467784090c02123c2ce8e631ecd02b6391840e8143036c030815b1a623cf469a404380820054027802700b2103c05080db00c2056c69880431a6902860138525009e010400a8059081e0254050844319ba051c6688e6306a10286013804f0082005402c840f02ee02542bc80ad19ba051c66881010c02102c35f80a1194102b628f8261081d016620780df01ba054c0878c7318e2010e2818443020215e2013c0150082009c20780e3010d009e00a8041012a010c0338085007a009c73281e701ba35cc0c38d7a80870054020809500863994102404381b2034469a81591a75009e06c80d103bd005600a8095009e05dc020802700b215bc2b88079015a034402181230192225c06080731ce1010e3618a3f041e323c64181fb008502b603c822f0d8628fc107816118cd01e606d80d500c202b451f8cfc80b3009c02c80db00c205146994059804e01e405980c902c20162059c6c308fa02cc0d580c08167110c13085150166031c32a822914d1031e67b818719b502ce66b818719e501e603c80ad016501e60ac814700f102ce667818719bd02b606d806102b634ba03cccd301b634ca02ccc85030e322a00ac1770182013c04a8e65026605dc020802700b200542b6857100f202cc3af81fe80f315c47328dd11f5204c40b08202802b013c73e80951cca) (ReplayFast.packedGroup 6 0x18e0b780ba809b04bc094804100c60132038c50d034901ae035802303ca021a035c00300ba02ac1b2400582c2253a001c0bf000a000c00a40698e36083410384fd01a6035c3218025049602bc0a84013845202fa002c069009e05840028529011237740094005809e00142be406387ae160409e4061807a062475883510b5e018a02ac0e51959007664e81871945001e03884848003001c0ad8007003a00040b98e3e809307b404e8090800f000400e8ce102a633aa000c01d019e007405e801d00c200046a381611b9e01ac0f680e28003351c030801d0002056c69c4001800200bc030801d0c46189c2ff815b1b1a38847248241015a351c6e78ded03da020a000c06102b60074042804900aa37b407080f901f610346d780070002382409481b11c410216030815b003a01546f680e101f203ec2068daf1bc2069c0de8e091bce3882030c061003a033c05e84e719c237b42e780e100aa03e420480fa81073aac0b680b080c300740678ccd014e058405e8d4718f2373c7588cb31cc607b4646832701a20774415401d803a0cec066850b04c2007405f8101010601840688c7881073a8c05680aa803b021404b80071e2a00742bf80e70106024c00580091d3e067425b834d07de049204bcc451822139c25e4085828a335428d8dcf1e2a13f2041c0df1bdd01ee2ee807101f5017e02f8ce702b233da02fc15b028a391a01fc05f028e036a01cc039007d019e6f6834d03120d3c25b80a3010d01960bc80be8047008c088405f81b60184671404782c2180201cc039028e386201cc357029a00e201fce1f030e3852019c03d00ce0e5c04240278066050401340338066054c0878e2c806700cc71a403982b23852019c1471c79009e0ac81871c55007666a81ad1c0900160138127000a1b940774005804e04b4019807b000a025c02f8083008e049c044801d09be00e40dc855100ca16245c0803f05e22e5201fc03f03fd00e60138005008e13bc01c8ddd170207fa01cc54b015a02240b08027025a00cc03d8005012e049c00e809f09de097417d80e7012a112c02f80470a7600e424086df023a0ee40e9827b03fd027e2758e78812f18cc27580b680f70f540a1405f804e049c07382370129011e0138127003a009c093851501dd00ce01380e7007a13b40748094804f011c013805f1e8d009e023800501ce01ec1ca805f0052032c20c82710232046c013803280f7011c002805f0052072c1388135023603641c14047808e07c4034c015017d011e0448161017215ac27180ad014e011c03485450dae004a034c0890149011e05c856b09c602240b080970dae01a40234065823617a400e4005814e05840568133025202240a78065000a01ec271809f066a029404b8047808e253a052c0af081e032407f8012813f052c009407b826604a40a78065017213b40028089025e01ec153809f09be154204fc0e7066a0bc41ed814b046a107461980f103e501ee0998129029e019405c84ed00f600140448161015a039c15c80a5066a06e405782fb0a66042c139801c800b04cc094814f00ca022409780a7015a039c5ba80fd055e0ad407b8529038a3a5476586c3017202bc0028e6309da0e4c0ae80af0e36081c10683bf02be222c0588599013d057e69f8c7b0382348a0aec207041a034c06b815198ee31b40d48c6e829f04cc0a7805f1e8e02e20a7c12909c6173c00e414b81ce3d72032c35d1795010e021815300c9010e70b81471c3900d601a804280a3014402140d981b2010a077c0ef008500ae01580428197032c0214149833e010a0a1cde5008504f61fe8042805300a402140938126010a092c23d0085007600e80428113022402141218576010a08bc5550085044e0b88042820b133402140ff88fa010a07ec4d3008503e61bc804281eb049402140f19f42010a076ce7d008503a6777804281cf123c02140e188e2010a059c4910085029e0b18042812b129c021407f8946010a038c473008501960878e1480bf01fc0214059808611c43484053875a0192023c31f034500ce01981c300a500fe71d860f0af900b6027815c803716841c9401380da08ec53240038036000c1e98013023616446ff80471b3600b478a82ed01fa08f200dc11b0752004c0018059003604cc165841f0be204b402f81691bba05d40e380a7007e01b4354403f823604cc16580130752063430f8a65053a041200dc01b000612940b48163015a004c1d4811b00e200fc09780e1012a3a942b88ded0dea00d408b40959bba10140598e9f096e17c40908e89012e01f41a68094816701941388f470dea02ca070c279169100fe247811b026a00fc07080cb00ca115c22c813c81c33c541668e9e807f046c09a848f02c63774001801302ea0ea475280cb083e115c22c85f101d2029c10d803f1cc6048c04b40718036000c2528169091e377400983a902360a9c0f580f50a3203e404b8e9f0286032c20f8f6908ae01942b7857101ce01c40c080c0803705a40b180ad1bba004c1d4811b01c204bc79380f5032a032404b801b00da299200dc01b1ad50386004816902c602b46ee8003002605d41d481eb01c2183c2b880ab03da1bd4060809681c300241a78169080a01941b080a7012e01f404ac095193633640c18cf481671c6c04ac6130031000e08d81610086123c0b3807f003a))) (q (q (ReplayFast.packedGroup 5 0x342b7857100ba2994010801f000e3994731808b027605fc32b40078032000c02e800d0ae215bc7cd8011014e05845328021003e03fc10781cf0a1a3aac295822f09d213940038045024e04b4099802b07fe097401a402193ca088405f4011800600640068f9b0ade017403b803f002202ac0b080a71dc607e406a81fd002f02bc076856f0ae2007c40a884d03ae005c3338130803f10fc05781cd02fe1a6c38940118032003403c80be801b000c02e800d00223aec1b28df7022e3614055801d02c205bc00f807d017d007e0868a6500a201b200ec003008d004600180470022003400e8161026600e40b7832714c9007600e8011001a000c01e8dcf06a213c40228127025a04cc025808d005609740c7823f144500760538011001a006407f801701920584099806316ce207c4968221122d004600180bf002205dc3004011815202fc0298dcf00fa32b40dd8cde801b000c008800d0c6218cc6fb80531b9e19e409a86ed070500360088003001e177415b82b5055e003402984af06ca37dc08b83631b0a002425b818b014e007420680c700fa007c0848136803b00740a280dc803f2174435866710d9003615782b5056e0044001800f0bba373c2bf800d0c5600841a884b708ca03fc0cd801e804318ac6e780090956007e00f820900a9007e0ac840b02b604a4651400d8afe08542788351014e0034079815901e6017c0a2840d193d00460998633002200f472b4015832e02fa008c0190006017475d8161014e004473282030132049c39786330c6215d4275801f0006003c2ee833502ae048428b801503563d4c01281f50042199c08481d9107d0046732820301321cbc31986310ada143c00f811503da01cc037803b0022101a00fc01f11f50066001801900460184099802f004e0a2c318402f814e008c7328019004604cc03080031aa6010c292851f025a00dc0db8057058a356c17881b303720cd429a40298cce20e2011c0190062000c7cd8023014e00a40338eb1005e373c09e8e630b4218a431180650436003438285250a3e2c6413e8155010100c60018033010d00660018019026600c47cd80338afe02e2018c0190266008c0438031016602540708dec8063006409980870046000c0b086011bda0194026401982c2019400c80311e7a00cc00184af06ca0d8c6c28009096e04d41a9810307e2016438040318006180400c80a7006201ac043403180063ac479d800b0012086c284850d0a0e00343a280c300c602d200cc0a70006180401880270046010c093812d0082142429584e5000e25641ff819900320a8c354406b825a00a40a4403780d600dc001805d0425) (ReplayFast.packedGroup 4 0x1c0998b7506aa0414016801b014100260028007056a00040998529001e013c0018ae70692130c36e8106800f00040028529009e2eb427880b6800b029c000804f000a03d40038939000e0004027800501ea2aec0038001000a013c07a80ad11d20024003800501660004027809508c603d407f801d017e05844f3848700b6047c0954009800e0004002804f01ea05845334007800a05840038a65000202cc089801d02c210a452f40078ce2001407f8020800b00140098161017e068453380ed044a25ca002c01302c22992000c019000600342b8807b000a006400680011d62002c6f680a7001203142b88dcf1a8e07b427380031f3600442b7816100e2001c200894e802302a402440078bae253c18b808e800b006400680011b9e15c46a381ed02ee0302000c16f0022000c00c800d1f3615bc02e8161014e001c00080c9000a026401f813903fa005c11481d6800b029c00c8011000e0004064800d00063e6c2b78571000a005409180be802b01cc0f6812d02660b1409f82f10365000600685250a3e003c0538161003201fc0018f9b0ade15c402e8f0f003e000410781cf002a049c0998b81062e01d200ac22f024603ac04d8014800339947318001045e078401180eb002a0304014402383da08043074007814e058400880030032)) (q (ReplayFast.packedGroup 1 0xec43038e74800f00040028529001e029c05f80ad009e000c0038133055e0ad45ba86c30d5e002425d84b709e213b4268806880130024000804f000a) (ReplayFast.packedGroup 0 0x1000a14a40278003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23879 : (runProg 6 (evenMask 217) (s23879,get4 s23879 0) p23879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h24 h38 h39 h44 h64 h72 h76 h80 h102 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4728,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1186,Z5580,Z1186,Z1186⟩,⟨Z2187,Z6528,Z2187,Z2187⟩,⟨(R u64 Z3053 64),Z7588,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4866 u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1406,Z5751,Z1406,Z1406⟩,⟨(R u45 Z2385 45),Z6734,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3324⟩,⟨⟨(R u76 Z499 76),Z5215,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1556 29),Z5990,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2587 49),Z6893,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3739⟩,⟨⟨Z927,(R (R Z5464 u38 38) u102 102),Z927,Z927⟩,⟨(R u44 Z1829 44),Z6238,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2921 113),Z7202,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4782 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1209 24),(R (R Z5620 u38 38) u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2240 u108 108),Z6580,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3072 44),Z7700,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4902 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u20 Z1428 20),Z5786,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6771,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3413⟩,⟨⟨Z564,Z5244,Z564,Z564⟩,⟨(R u93 Z1595 93),Z6030,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 Z2660 120),Z6954,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3853⟩,⟨⟨Z988,Z5498,Z988,Z988⟩,⟨Z1857,Z6288,Z1857,Z1857⟩,⟨Z2975,Z7326,Z2975,Z2975⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4816 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1323,Z5669,Z1323,Z1323⟩,⟨(R u45 Z2306 45),Z6624,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,Z7773,Z3158,Z3158⟩⟩,⟨⟨Z321,Z5109,Z321,Z321⟩,⟨(R u93 Z1486 93),Z5840,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),Z6813,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5296,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1735 u38 38),Z6088,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2757 u38 38) u56 56),Z7024,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u20 Z1005 20),Z5527,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u39 Z1996 39),Z6388,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2996,Z7493,Z2996,Z2996⟩,Z4550⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4840 u38 38) u72 72) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1359,(R (R Z5719 u38 38) u102 102),Z1359,Z1359⟩,⟨(R u109 Z2328 109),Z6694,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3263⟩,⟨⟨(R Z375 u16 16),Z5156,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1506 29),Z5872,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2532 49),Z6851,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3639⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5432,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1811,Z6156,Z1811,Z1811⟩,⟨(R u120 Z2820 120),Z7098,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4152⟩,⟨⟨(R u24 Z1111 24),(R (R Z5552 u38 38) u102 102),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2136,Z6436,Z2136,Z2136⟩,⟨Z3034,Z7534,Z3034,Z3034⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4757 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1193,Z5593,Z1193,Z1193⟩,⟨(R u44 Z2197 44),Z6540,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z7600,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4873 u38 38) u72 72) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1410,(R (R Z5758 u38 38) u102 102),Z1410,Z1410⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6740,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3333⟩,⟨⟨Z531,Z5223,Z531,Z531⟩,⟨(R u29 Z1567 29),Z5998,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2603 113),Z6911,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3765⟩,⟨⟨(R Z932 u84 84),(R (R Z5475 u38 38) u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u44 Z1833 44),Z6252,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2934 113),Z7209,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4386 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4801 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 (R u20 Z1218 20) 24),Z5633,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R u44 Z2245 44),Z6590,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3093,Z7725,Z3093,Z3093⟩⟩,⟨⟨(R Z294 u72 72),Z5071,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1443,(R (R Z5797 u38 38) u102 102),Z1443,Z1443⟩,⟨(R u49 Z2490 49),Z6795,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3430⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5259 u38 38) u102 102),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u80 Z1638 80),Z6046,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u120 Z2671 120),Z6965,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3866⟩,⟨⟨(R u20 Z993 20),Z5506,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1866 u108 108),Z6358,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2983,Z7351,Z2983,Z2983⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4821 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1330,(R (R Z5678 u38 38) u102 102),Z1330,Z1330⟩,⟨(R u109 Z2315 109),Z6660,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3205 u128 128),Z7788,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5114,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1490 93),Z5850,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),Z6831,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3564⟩,⟨⟨(R Z695 u16 16),Z5310,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1753,Z6118,Z1753,Z1753⟩,⟨(R u120 Z2771 120),Z7055,(R u120 Z2771 120),(R u120 Z2771 120)⟩,(R Z4012 u72 72)⟩,⟨⟨(R u20 Z1009 20),Z5532,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u39 Z2037 39),Z6408,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3006,Z7499,Z3006,Z3006⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4846 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1380,(R (R Z5724 u38 38) u102 102),Z1380,Z1380⟩,⟨(R u45 Z2333 45),Z6714,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u65 Z441 65),(R (R Z5163 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1527 93),Z5956,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),Z6857,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3647⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5442,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1815,Z6192,Z1815,Z1815⟩,⟨(R Z2839 u103 103),Z7119,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4236⟩,⟨⟨(R Z1142 u88 88),(R (R Z5558 u38 38) u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u44 Z2152 44),Z6496,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3041,Z7541,Z3041,Z3041⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4767 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1198 u88 88),Z5603,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2215,Z6552,Z2215,Z2215⟩,⟨(R u64 Z3063 64),Z7621,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4886 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1414,Z5771,Z1414,Z1414⟩,⟨(R u109 Z2411 109),Z6745,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3353⟩,⟨⟨(R Z537 u12 12),Z5228,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1581 93),Z6010,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),Z6922,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3813⟩,⟨⟨(R u20 Z941 20),(R (R Z5480 u38 38) u102 102),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u44 Z1838 44),Z6262,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2947,Z7307,Z2947,Z2947⟩,Z4404⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4806 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),Z5645,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2253 44),Z6608,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7737,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z5096,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u76 Z1451 76),(R (R Z5804 u38 38) u102 102),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u49 Z2498 49),Z6800,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3456⟩,⟨⟨(R u76 Z605 76),Z5274,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6062,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2713 113),Z6993,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3881⟩,⟨⟨(R u20 Z997 20),Z5514,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1870 u108 108),Z6366,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2987,Z7367,Z2987,Z2987⟩,(R (R Z4518 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4827 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1347,Z5705,Z1347,Z1347⟩,⟨(R u109 Z2319 109),Z6674,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,Z7835,Z3209,Z3209⟩⟩,⟨⟨(R u24 Z356 24),Z5126,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1494 93),Z5855,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2522,Z6840,Z2522,Z2522⟩,Z3591⟩,⟨⟨(R Z745 u16 16),Z5421,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1761 u102 102),Z6132,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2785 u102 102),Z7084,(R Z2785 u102 102),(R Z2785 u102 102)⟩,(R Z4028 u72 72)⟩,⟨⟨(R u93 Z1077 93),Z5537,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u120 Z2073 120),Z6416,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3023,Z7516,Z3023,Z3023⟩,Z4588⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4850 u38 38) u72 72) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1388,Z5737,Z1388,Z1388⟩,⟨(R u109 Z2356 109),Z6721,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u64 Z3277 64)⟩,⟨⟨Z478,Z5184,Z478,Z478⟩,⟨(R u93 Z1531 93),Z5966,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2556 113),Z6869,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5452,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1820 44),Z6202,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 Z2878 120),Z7128,(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z4326⟩,⟨⟨Z1146,Z5570,Z1146,Z1146⟩,⟨Z2171,Z6504,Z2171,Z2171⟩,⟨Z3045,Z7552,Z3045,Z3045⟩,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4775 u38 38) u72 72) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1203 24),Z5610,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2236 u108 108),Z6564,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3068 44),Z7691,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z244,(R Z4895 u72 72),Z244,Z244⟩,⟨Z1420,Z5776,Z1420,Z1420⟩,⟨(R u109 Z2424 109),Z6758,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3384⟩,⟨⟨(R u76 Z547 76),Z5233,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1591 93),Z6018,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2617 113),Z6948,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3825⟩,⟨⟨(R Z983 u84 84),Z5493,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1850,Z6274,Z1850,Z1850⟩,⟨Z2965,Z7314,Z2965,Z2965⟩,Z4420⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4811 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),(R (R Z5654 u38 38) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6616,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7754,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u39 Z310 39),Z5104,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1461 u84 84),(R (R Z5810 u38 38) u102 102),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u113 Z2507 113),Z6808,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5283 u38 38) u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6078,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2731,Z7004,Z2731,Z2731⟩,(R Z3990 u72 72)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z5520,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R u39 Z1983 39),Z6380,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2991,Z7395,Z2991,Z2991⟩,Z4536⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4836 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1355,Z5710,Z1355,Z1355⟩,⟨(R u109 Z2323 109),Z6682,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u24 Z363 24),Z5136,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1499 93),Z5862,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2527 49),Z6845,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3632⟩,⟨⟨(R u80 Z755 80),Z5426,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u39 Z1770 39),Z6146,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2809 u56 56),Z7089,(R Z2809 u56 56),(R Z2809 u56 56)⟩,(R Z4042 u72 72)⟩,⟨⟨Z1091,Z5544,Z1091,Z1091⟩,⟨(R u109 Z2116 109),Z6428,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3030,Z7523,Z3030,Z3030⟩,(R (R Z4616 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4857 u72 72),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1395,Z5744,Z1395,Z1395⟩,⟨(R u109 Z2365 109),Z6726,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3318⟩,⟨⟨(R u76 Z488 76),Z5210,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1536 93),Z5978,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2576 49),Z6876,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3729⟩,⟨⟨Z883,Z5459,Z883,Z883⟩,⟨Z1825,Z6214,Z1825,Z1825⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7139,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R u24 Z1154 24),Z5575,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2183 u108 108),Z6516,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3049,Z7579,Z3049,Z3049⟩,Z4708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4730,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1187,Z5584,Z1187,Z1187⟩,⟨(R Z2188 u108 108),Z6534,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3054,Z7591,Z3054,Z3054⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z4869 u38 38) u72 72) u102 102),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1407,Z5752,Z1407,Z1407⟩,⟨(R u45 Z2386 45),Z6735,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3325⟩,⟨⟨(R u76 Z501 76),Z5216,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1564 29),Z5992,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),Z6895,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3741⟩,⟨⟨Z928,Z5467,Z928,Z928⟩,⟨Z1830,Z6242,Z1830,Z1830⟩,⟨(R u113 Z2927 113),Z7204,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4783 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R Z5622 u38 38) u102 102),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2241,Z6582,Z2241,Z2241⟩,⟨Z3080,Z7702,Z3080,Z3080⟩⟩,⟨⟨(R Z273 u38 38),(R Z4903 u72 72),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u20 Z1431 20),Z5787,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u80 Z2470 80),Z6773,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3417⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5245,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1604,Z6032,Z1604,Z1604⟩,⟨Z2662,Z6955,Z2662,Z2662⟩,Z3854⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z5500,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1860,Z6350,Z1860,Z1860⟩,⟨Z2976,Z7328,Z2976,Z2976⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4817 u38 38) u72 72) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,(R (R Z5674 u38 38) u102 102),Z1327,Z1327⟩,⟨(R u45 Z2312 45),Z6654,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3169 64),Z7774,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z347 u72 72),Z5110,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1487 93),Z5841,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),Z6815,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3505⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5300,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1736,Z6092,Z1736,Z1736⟩,⟨(R u120 Z2762 120),Z7029,(R u120 Z2762 120),(R u120 Z2762 120)⟩,(R Z4004 u72 72)⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z5529,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u39 Z1999 39),Z6394,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2997,Z7495,Z2997,Z2997⟩,Z4552⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4842 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,(R (R Z5720 u38 38) u102 102),Z1360,Z1360⟩,⟨Z2329,Z6696,Z2329,Z2329⟩,(R u64 Z3265 64)⟩,⟨⟨Z406,(R (R Z5158 u38 38) u102 102),Z406,Z406⟩,⟨(R u29 Z1507 29),Z5919,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),Z6852,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3641⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5434 u38 38) u102 102),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1812 u103 103),Z6172,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2822 120),Z7099,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z4200⟩,⟨⟨Z1127,(R (R Z5554 u38 38) u102 102),Z1127,Z1127⟩,⟨Z2145,Z6440,Z2145,Z2145⟩,⟨Z3035,Z7535,Z3035,Z3035⟩,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4759 u38 38) u72 72) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1195 u88 88),Z5598,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 Z2198 44),Z6546,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u64 Z3059 64),Z7606,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4874 u38 38) u72 72) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1411,(R (R Z5759 u38 38) u102 102),Z1411,Z1411⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6742,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3335⟩,⟨⟨(R Z533 u12 12),Z5224,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1568 29),Z6000,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2604 113),Z6913,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3793⟩,⟨⟨(R Z933 u84 84),(R (R Z5476 u38 38) u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1834,Z6256,Z1834,Z1834⟩,⟨(R u113 Z2939 113),Z7251,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4388 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4802 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u24 Z1225 24) u56 56),Z5635,(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨(R u44 Z2247 44),Z6592,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7733,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5072,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u76 Z1445 76),(R (R Z5799 u38 38) u102 102),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u49 Z2491 49),Z6796,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3451⟩,⟨⟨(R u76 Z599 76),Z5263,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u80 Z1644 80),Z6050,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2678 u84 84),Z6966,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3868⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z5507,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1867,Z6359,Z1867,Z1867⟩,⟨Z2984,Z7362,Z2984,Z2984⟩,Z4504⟩⟩,⟨⟨⟨Z87,(R Z4823 u72 72),Z87,Z87⟩,⟨Z1335,(R (R Z5679 u38 38) u102 102),Z1335,Z1335⟩,⟨(R u109 Z2316 109),Z6662,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3206 u128 128),Z7789,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5118 u38 38) u102 102),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1491 93),Z5851,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2518 113),Z6833,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3566⟩,⟨⟨(R u80 Z708 80),Z5311,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1754,Z6120,Z1754,Z1754⟩,⟨(R u120 Z2773 120),Z7060,(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R (R (R Z4014 u38 38) u72 72) u102 102)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5533 u38 38) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2039 39),Z6410,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3009,Z7512,Z3009,Z3009⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4847 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1381,Z5732,Z1381,Z1381⟩,⟨(R u45 Z2335 45),Z6715,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 Z3271 64)⟩,⟨⟨Z455,(R (R Z5164 u38 38) u102 102),Z455,Z455⟩,⟨(R u93 Z1528 93),Z5958,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),Z6858,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3649⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z5445 u38 38) u102 102),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R Z1817 u103 103),Z6196,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2867 120),Z7122,(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4248⟩,⟨⟨(R Z1143 u88 88),Z5566,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2154,Z6498,Z2154,Z2154⟩,⟨Z3042,Z7542,Z3042,Z3042⟩,Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4769 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1199 u88 88),Z5605,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2229,Z6554,Z2229,Z2229⟩,⟨(R u64 (R u44 Z3064 44) 64),Z7625,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4887 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1415 20),Z5772,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2412 109),Z6746,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3359⟩,⟨⟨(R u76 Z542 76),Z5229,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1582 93),Z6012,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),Z6924,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3816⟩,⟨⟨Z962,Z5488,Z962,Z962⟩,⟨Z1845,Z6264,Z1845,Z1845⟩,⟨Z2958,Z7309,Z2958,Z2958⟩,Z4412⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4807 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),Z5650,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2254 44),Z6610,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7738,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z300,Z5099,Z300,Z300⟩,⟨Z1452,(R (R Z5806 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2499 49),Z6801,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5275,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6066,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2714 113),Z6995,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3884⟩,⟨⟨(R u20 Z998 20),Z5516,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u109 Z1917 109),Z6367,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2988,Z7375,Z2988,Z2988⟩,(R (R Z4520 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4829 u38 38) u72 72) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1348,Z5706,Z1348,Z1348⟩,⟨(R u109 Z2320 109),Z6676,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,Z7840,Z3211,Z3211⟩⟩,⟨⟨Z357,(R (R Z5129 u38 38) u102 102),Z357,Z357⟩,⟨(R u93 Z1495 93),Z5856,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2523 49),Z6842,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3595⟩,⟨⟨(R Z746 u16 16),(R (R Z5422 u38 38) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1762,Z6136,Z1762,Z1762⟩,⟨Z2787,Z7085,Z2787,Z2787⟩,(R Z4030 u72 72)⟩,⟨⟨(R u93 Z1082 93),Z5539,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z6418,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z3026,Z7517,Z3026,Z3026⟩,(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4852 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,Z5738,Z1390,Z1390⟩,⟨(R u109 Z2358 109),Z6722,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 Z3280 64)⟩,⟨⟨(R Z481 u12 12),Z5186,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1533 93),Z5968,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),Z6870,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5455 u38 38) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z6204,Z1821,Z1821⟩,⟨(R (R u120 Z2887 120) u128 128),Z7129,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,Z4330⟩,⟨⟨(R Z1147 u88 88),Z5571,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2179,Z6510,Z2179,Z2179⟩,⟨Z3046,Z7554,Z3046,Z3046⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4777 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1204 24),Z5615,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2237 u108 108),Z6570,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7694,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨Z247,(R Z4896 u72 72),Z247,Z247⟩,⟨(R u20 Z1422 20),Z5780,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2435,Z6761,Z2435,Z2435⟩,Z3392⟩,⟨⟨(R u76 Z548 76),Z5234,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1592 93),Z6020,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2628,Z6950,Z2628,Z2628⟩,Z3830⟩,⟨⟨(R Z984 u84 84),Z5494,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1851,Z6278,Z1851,Z1851⟩,⟨Z2967,Z7318,Z2967,Z2967⟩,Z4432⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4812 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1304,Z5658,Z1304,Z1304⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6618,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7761,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z314,Z5105,Z314,Z314⟩,⟨(R u29 Z1483 29),(R (R Z5814 u38 38) u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2508 113),Z6809,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3464⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5284 u38 38) u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨Z2734,Z7010,Z2734,Z2734⟩,(R Z3994 u72 72)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z5521,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u39 Z1984 39),Z6382,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2993,Z7490,Z2993,Z2993⟩,Z4544⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4837 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1356,Z5712,Z1356,Z1356⟩,⟨(R u109 Z2324 109),Z6684,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u24 Z365 24),Z5137,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1500,Z5866,Z1500,Z1500⟩,⟨(R u49 Z2528 49),Z6846,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩,⟨⟨(R u80 Z758 80),Z5428,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1789,Z6148,Z1789,Z1789⟩,⟨(R u120 Z2815 120),Z7091,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z4046 u72 72)⟩,⟨⟨Z1095,Z5545,Z1095,Z1095⟩,⟨(R u109 Z2121 109),Z6430,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3031,Z7525,Z3031,Z3031⟩,(R (R Z4620 u38 38) u102 102)⟩⟩,⟨⟨⟨Z154,(R Z4858 u72 72),Z154,Z154⟩,⟨Z1401,Z5745,Z1401,Z1401⟩,⟨(R Z2381 u102 102),Z6727,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3319⟩,⟨⟨(R u76 Z496 76),Z5211,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1552,Z5980,Z1552,Z1552⟩,⟨(R u49 Z2577 49),Z6879,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3730⟩,⟨⟨(R u20 Z894 20),Z5461,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u44 Z1826 44),Z6216,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7146,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,Z4350⟩,⟨⟨(R u24 Z1155 24),Z5576,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2184 u108 108),Z6518,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3050,Z7580,Z3050,Z3050⟩,Z4722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4732,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1191,Z5585,Z1191,Z1191⟩,⟨Z2189,Z6536,Z2189,Z2189⟩,⟨(R u44 Z3055 44),Z7592,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4870 u38 38) u72 72) u102 102),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1408,(R (R Z5754 u38 38) u102 102),Z1408,Z1408⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6738,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3326⟩,⟨⟨Z510,Z5219,Z510,Z510⟩,⟨(R u29 Z1565 29),Z5994,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2591 49),Z6901,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3756⟩,⟨⟨(R Z930 u84 84),Z5468,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1831,Z6244,Z1831,Z1831⟩,⟨(R u113 Z2928 113),Z7206,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4368⟩⟩,⟨⟨⟨Z35,(R Z4799 u72 72),Z35,Z35⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R Z5623 u38 38) u102 102),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R u44 Z2243 44),Z6584,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3082,Z7703,Z3082,Z3082⟩⟩,⟨⟨Z281,(R (R Z5064 u38 38) u102 102),Z281,Z281⟩,⟨Z1440,Z5788,Z1440,Z1440⟩,⟨(R u80 Z2476 80),Z6775,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3422⟩,⟨⟨(R u76 Z593 76),Z5248,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1606,Z6034,Z1606,Z1606⟩,⟨(R u120 Z2665 120),Z6956,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3855⟩,⟨⟨(R u20 Z991 20),Z5501,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1863,Z6352,Z1863,Z1863⟩,⟨Z2978,Z7344,Z2978,Z2978⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4819 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1328,(R (R Z5675 u38 38) u102 102),Z1328,Z1328⟩,⟨(R u109 Z2313 109),Z6656,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,Z7782,Z3183,Z3183⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5112,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1488 93),Z5844,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),Z6829,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3547⟩,⟨⟨Z688,Z5302,Z688,Z688⟩,⟨(R Z1737 u38 38),Z6102,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 Z2764 120),Z7039,(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R Z4006 u72 72)⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z5530,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u39 Z2002 39),Z6396,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2998,Z7496,Z2998,Z2998⟩,(R (R Z4553 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4843 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1368,(R (R Z5722 u38 38) u102 102),Z1368,Z1368⟩,⟨(R u45 Z2330 45),Z6704,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u1 Z408 1),(R (R Z5159 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1508 29),Z5939,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2550 113),Z6853,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3642⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5440,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R Z1813 u103 103),Z6182,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2828,Z7101,Z2828,Z2828⟩,Z4216⟩,⟨⟨Z1131,(R (R Z5556 u38 38) u102 102),Z1131,Z1131⟩,⟨(R u44 Z2150 44),Z6444,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3037,Z7537,Z3037,Z3037⟩,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4765 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1196 u88 88),(R (R Z5599 u38 38) u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 Z2199 44),Z6548,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u44 Z3060 44),Z7618,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1412,(R (R Z5760 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u45 Z2398 45),Z6743,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3351⟩,⟨⟨(R Z534 u12 12),Z5225,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1569 29),Z6006,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2605 113),Z6918,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3794⟩,⟨⟨Z934,(R (R Z5478 u38 38) u102 102),Z934,Z934⟩,⟨(R u44 Z1835 44),Z6258,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2942,Z7260,Z2942,Z2942⟩,Z4396⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4803 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),Z5640,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2248 44),Z6596,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7735,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5093 u38 38) u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1446,(R (R Z5800 u38 38) u102 102),Z1446,Z1446⟩,⟨(R u49 Z2492 49),Z6797,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3452⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5265,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6052,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2682 49),Z6986,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3874⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5508,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R Z1868 u108 108),Z6362,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2985,Z7364,Z2985,Z2985⟩,Z4512⟩⟩,⟨⟨⟨Z88,(R Z4824 u72 72),Z88,Z88⟩,⟨Z1342,Z5699,Z1342,Z1342⟩,⟨(R u109 Z2317 109),Z6664,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3207 u128 128),Z7794,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z352 u103 103),Z5122,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1492 93),Z5852,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),Z6834,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3574⟩,⟨⟨Z722,Z5312,Z722,Z722⟩,⟨(R Z1759 u102 102),Z6126,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 Z2775 120),Z7064,(R u120 Z2775 120),(R u120 Z2775 120)⟩,(R (R (R Z4016 u38 38) u72 72) u102 102)⟩,⟨⟨(R u93 Z1070 93),Z5535,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2048,Z6412,Z2048,Z2048⟩,⟨Z3018,Z7513,Z3018,Z3018⟩,Z4572⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4848 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,Z5735,Z1383,Z1383⟩,⟨(R u45 Z2336 45),Z6717,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u64 Z3274 64)⟩,⟨⟨Z459,Z5173,Z459,Z459⟩,⟨(R u93 Z1529 93),Z5962,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2554 113),Z6860,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5449,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,Z6198,Z1818,Z1818⟩,⟨(R u120 Z2869 120),Z7125,(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z4314⟩,⟨⟨(R Z1144 u88 88),Z5567,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2156,Z6500,Z2156,Z2156⟩,⟨Z3043,Z7543,Z3043,Z3043⟩,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4770 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1200,Z5606,Z1200,Z1200⟩,⟨Z2232,Z6556,Z2232,Z2232⟩,⟨(R u64 Z3065 64),Z7688,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4888 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1417,Z5773,Z1417,Z1417⟩,⟨(R u109 Z2420 109),Z6754,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3373⟩,⟨⟨(R u76 Z544 76),Z5230,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1583 93),Z6014,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2615 113),Z6926,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3821⟩,⟨⟨Z979,Z5491,Z979,Z979⟩,⟨Z1847,Z6270,Z1847,Z1847⟩,⟨Z2959,Z7311,Z2959,Z2959⟩,Z4414⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4808 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),Z5651,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2259 44),Z6612,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7742,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z308,Z5100,Z308,Z308⟩,⟨(R u76 Z1455 76),(R (R Z5808 u38 38) u102 102),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2505 49),Z6803,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5280 u38 38) u102 102),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6068,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2719 113),Z7001,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3885⟩,⟨⟨(R u20 Z999 20),Z5518,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6368,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2989,Z7386,Z2989,Z2989⟩,Z4532⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4831 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1353,Z5707,Z1353,Z1353⟩,⟨(R u109 Z2321 109),Z6678,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3216 64),Z7844,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u24 Z359 24),Z5133,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1496 93),Z5860,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2524 49),Z6843,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩,⟨⟨(R Z747 u16 16),Z5424,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1763 u102 102),Z6138,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u39 Z2803 39),Z7086,(R u39 Z2803 39),(R u39 Z2803 39)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u93 Z1083 93),Z5540,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2110 109),Z6420,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3028,Z7520,Z3028,Z3028⟩,(R (R Z4604 u38 38) u102 102)⟩⟩,⟨⟨⟨Z139,(R Z4854 u72 72),Z139,Z139⟩,⟨Z1393,Z5740,Z1393,Z1393⟩,⟨(R u109 Z2361 109),Z6723,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z483 u12 12),Z5190,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1534 93),Z5974,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2558 113),Z6871,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3725⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5457,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,Z6210,Z1822,Z1822⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7131,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,Z4332⟩,⟨⟨Z1148,Z5572,Z1148,Z1148⟩,⟨Z2180,Z6512,Z2180,Z2180⟩,⟨Z3047,Z7555,Z3047,Z3047⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4779 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5616,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R Z2238 u108 108),Z6572,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 Z3070 64),Z7697,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z255,(R Z4897 u72 72),Z255,Z255⟩,⟨(R u20 Z1424 20),Z5781,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 Z2440 44),Z6769,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3393⟩,⟨⟨Z554,(R (R Z5238 u38 38) u102 102),Z554,Z554⟩,⟨(R u93 Z1593 93),Z6022,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2649 u56 56),Z6951,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3848⟩,⟨⟨(R Z985 u84 84),Z5496,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1854,Z6280,Z1854,Z1854⟩,⟨Z2970,Z7321,Z2970,Z2970⟩,(R (R Z4436 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4814 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,(R (R Z5663 u38 38) u102 102),Z1307,Z1307⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6620,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7770,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z5106 u38 38) u102 102),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1484 93),(R (R Z5815 u38 38) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),Z6810,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5292,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1733 u38 38),Z6082,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2755 u38 38) u56 56),Z7022,(R (R Z2755 u38 38) u56 56),(R (R Z2755 u38 38) u56 56)⟩,(R Z3996 u72 72)⟩,⟨⟨(R u20 Z1003 20),(R (R Z5523 u38 38) u102 102),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u39 Z1986 39),Z6384,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2994,Z7491,Z2994,Z2994⟩,Z4546⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4838 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1357,Z5716,Z1357,Z1357⟩,⟨(R u109 Z2325 109),Z6690,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u24 Z369 24),(R (R Z5139 u38 38) u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u29 Z1501 29),Z5867,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),Z6848,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩,⟨⟨Z776,Z5429,Z776,Z776⟩,⟨Z1799,Z6150,Z1799,Z1799⟩,⟨(R u120 Z2817 120),Z7093,(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z4048 u72 72)⟩,⟨⟨(R u24 Z1107 24),Z5546,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2122 109),Z6432,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3032,Z7531,Z3032,Z3032⟩,Z4649⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4859 u38 38) u72 72) u102 102),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1403,Z5746,Z1403,Z1403⟩,⟨(R u45 Z2383 45),Z6729,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3320⟩,⟨⟨(R u76 Z497 76),Z5212,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1553,Z5986,Z1553,Z1553⟩,⟨(R u49 Z2578 49),Z6891,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3732⟩,⟨⟨Z908,Z5462,Z908,Z908⟩,⟨(R u44 Z1827 44),Z6218,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7150,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,Z4358⟩,⟨⟨(R u24 Z1158 24),Z5578,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2185 u108 108),Z6520,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3051,Z7582,Z3051,Z3051⟩,Z4724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4754 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1192,Z5586,Z1192,Z1192⟩,⟨(R u44 Z2193 44),Z6538,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u64 Z3057 64),Z7599,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4871 u38 38) u72 72) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,(R (R Z5755 u38 38) u102 102),Z1409,Z1409⟩,⟨(R u45 Z2395 45),Z6739,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3327⟩,⟨⟨Z512,Z5220,Z512,Z512⟩,⟨(R u29 Z1566 29),Z5996,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2602 113),Z6907,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3763⟩,⟨⟨(R Z931 u84 84),(R (R Z5474 u38 38) u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u44 Z1832 44),Z6250,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2933 113),Z7207,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4378⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4800 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1215 24),(R (R Z5624 u38 38) u102 102),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u44 Z2244 44),Z6588,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3087,Z7706,Z3087,Z3087⟩⟩,⟨⟨Z290,Z5068,Z290,Z290⟩,⟨(R u76 Z1442 76),(R (R Z5796 u38 38) u102 102),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6793,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5258,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u64 (R u24 Z1624 24) 64),Z6036,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u120 Z2666 120),Z6962,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3861⟩,⟨⟨(R u20 Z992 20),Z5502,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1865 u108 108),Z6357,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2979,Z7347,Z2979,Z2979⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4820 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1329,(R (R Z5677 u38 38) u102 102),Z1329,Z1329⟩,⟨(R u109 Z2314 109),Z6658,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3202,Z7785,Z3202,Z3202⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5113,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1489 93),Z5845,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z6830,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3553⟩,⟨⟨(R Z694 u16 16),Z5305,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1752,Z6114,Z1752,Z1752⟩,⟨Z2769,Z7054,Z2769,Z2769⟩,(R Z4010 u72 72)⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z5531,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z2030,Z6406,Z2030,Z2030⟩,⟨Z2999,Z7498,Z2999,Z2999⟩,(R (R Z4556 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4844 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1370,(R (R Z5723 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u45 Z2332 45),Z6713,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5162 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1510 29),Z5954,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2551 113),Z6854,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3644⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5441,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R Z1814 u103 103),Z6190,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2831,Z7103,Z2831,Z2831⟩,Z4232⟩,⟨⟨Z1140,(R (R Z5557 u38 38) u102 102),Z1140,Z1140⟩,⟨(R u44 Z2151 44),Z6494,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3038,Z7540,Z3038,Z3038⟩,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4766 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1197 u88 88),Z5601,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,Z6550,Z2209,Z2209⟩,⟨(R u44 Z3062 44),Z7620,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4884 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1413,Z5768,Z1413,Z1413⟩,⟨(R u109 Z2409 109),Z6744,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3352⟩,⟨⟨(R Z536 u12 12),(R (R Z5226 u38 38) u102 102),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1580 93),Z6008,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),Z6919,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3799⟩,⟨⟨Z936,(R (R Z5479 u38 38) u102 102),Z936,Z936⟩,⟨(R u44 Z1836 44),Z6260,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2946,Z7285,Z2946,Z2946⟩,Z4402⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4804 u38 38) u72 72) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1278,Z5644,Z1278,Z1278⟩,⟨(R u44 Z2250 44),Z6606,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3102 u108 108),Z7736,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5095,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u76 Z1449 76),(R (R Z5801 u38 38) u102 102),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u49 Z2494 49),Z6798,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3454⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5268 u38 38) u102 102),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6058,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2708 113),Z6992,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3875⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R Z5512 u38 38) u102 102),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R Z1869 u108 108),Z6365,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2986,Z7365,Z2986,Z2986⟩,Z4516⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4825 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1344,Z5700,Z1344,Z1344⟩,⟨(R u109 Z2318 109),Z6668,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3208 u128 128),Z7810,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z354,Z5125,Z354,Z354⟩,⟨(R u93 Z1493 93),Z5854,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2521 113),Z6839,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3575⟩,⟨⟨Z724,Z5420,Z724,Z724⟩,⟨(R Z1760 u102 102),Z6128,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2778,Z7082,Z2778,Z2778⟩,(R Z4024 u72 72)⟩,⟨⟨(R u93 Z1076 93),Z5536,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6414,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z3021,Z7514,Z3021,Z3021⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4849 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1386,Z5736,Z1386,Z1386⟩,⟨(R u45 Z2339 45),Z6718,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3276 64)⟩,⟨⟨Z466,Z5176,Z466,Z466⟩,⟨(R u93 Z1530 93),Z5964,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2555 113),Z6861,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5451,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,Z6200,Z1819,Z1819⟩,⟨(R u120 Z2872 120),Z7126,(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z4316⟩,⟨⟨(R Z1145 u88 88),Z5569,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2170,Z6502,Z2170,Z2170⟩,⟨Z3044,Z7544,Z3044,Z3044⟩,Z4698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4773 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R Z5608 u38 38) u102 102),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2235,Z6560,Z2235,Z2235⟩,⟨(R u44 Z3066 44),Z7689,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4891 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1418 20),Z5774,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2421 109),Z6756,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3375⟩,⟨⟨(R u76 Z545 76),Z5232,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1590 93),Z6016,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),Z6946,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3823⟩,⟨⟨Z980,Z5492,Z980,Z980⟩,⟨Z1848,Z6272,Z1848,Z1848⟩,⟨Z2962,Z7312,Z2962,Z2962⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4810 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1292 93),Z5652,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6614,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7745,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u39 Z309 39),Z5101,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u76 Z1458 76),(R (R Z5809 u38 38) u102 102),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u113 Z2506 113),Z6807,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩,⟨⟨Z618,(R (R Z5282 u38 38) u102 102),Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6070,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2720 113),Z7003,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z3984 u72 72)⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z5519,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u39 Z1981 39),Z6378,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2990,Z7390,Z2990,Z2990⟩,Z4534⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4835 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1354,(R (R Z5708 u38 38) u102 102),Z1354,Z1354⟩,⟨(R u109 Z2322 109),Z6680,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,Z7846,Z3237,Z3237⟩⟩,⟨⟨Z360,Z5135,Z360,Z360⟩,⟨(R u93 Z1497 93),Z5861,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2525 49),Z6844,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩,⟨⟨(R Z748 u16 16),Z5425,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1765,Z6140,Z1765,Z1765⟩,⟨(R u39 Z2807 39),Z7087,(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R Z4040 u72 72)⟩,⟨⟨(R u93 Z1088 93),Z5541,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2115 109),Z6426,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3029,Z7522,Z3029,Z3029⟩,(R (R Z4612 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4856 u72 72),Z141,Z141⟩,⟨Z1394,Z5742,Z1394,Z1394⟩,⟨(R u109 Z2362 109),Z6725,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3317⟩,⟨⟨(R u76 Z486 76),Z5208,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1535 93),Z5976,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,Z6872,Z2575,Z2575⟩,Z3726⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5458,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1823 44),Z6212,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7137,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,(R (R Z4334 u38 38) u102 102)⟩,⟨⟨(R u24 Z1149 24),Z5574,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2182,Z6514,Z2182,Z2182⟩,⟨Z3048,Z7559,Z3048,Z3048⟩,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4781 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R (R Z5618 u38 38) u102 102),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R Z2239 u108 108),Z6578,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z7699,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨Z261,(R Z4901 u72 72),Z261,Z261⟩,⟨Z1426,Z5782,Z1426,Z1426⟩,⟨(R u44 Z2446 44),Z6770,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3395⟩,⟨⟨Z557,Z5240,Z557,Z557⟩,⟨(R u93 Z1594 93),Z6024,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 Z2659 120),Z6953,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3850⟩,⟨⟨(R Z986 u84 84),Z5497,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1856,Z6284,Z1856,Z1856⟩,⟨Z2973,Z7324,Z2973,Z2973⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4815 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1322,Z5666,Z1322,Z1322⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6622,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7771,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u39 Z320 39),Z5108,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1485 93),(R (R Z5816 u38 38) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),Z6812,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5295,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1734 u38 38),Z6086,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2756 u56 56),Z7023,(R Z2756 u56 56),(R Z2756 u56 56)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u20 Z1004 20),Z5526,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u39 Z1987 39),Z6386,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2995,Z7492,Z2995,Z2995⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4839 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1358,(R (R Z5718 u38 38) u102 102),Z1358,Z1358⟩,⟨(R u109 Z2326 109),Z6692,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u24 Z372 24),(R (R Z5148 u38 38) u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u29 Z1505 29),Z5868,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),Z6850,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3637⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5430,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1800,Z6154,Z1800,Z1800⟩,⟨(R u120 Z2818 120),Z7096,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z4150⟩,⟨⟨(R u24 Z1108 24),Z5549,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2133,Z6434,Z2133,Z2133⟩,⟨Z3033,Z7533,Z3033,Z3033⟩,Z4650⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4863 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1404,Z5750,Z1404,Z1404⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6732,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3323⟩,⟨⟨(R u76 Z498 76),(R (R Z5213 u38 38) u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1554 29),Z5988,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2579 49),Z6892,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3733⟩,⟨⟨Z926,Z5463,Z926,Z926⟩,⟨Z1828,Z6224,Z1828,Z1828⟩,⟨(R u49 Z2895 49),Z7165,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4360⟩,⟨⟨Z1167,Z5579,Z1167,Z1167⟩,⟨(R Z2186 u108 108),Z6524,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3052,Z7583,Z3052,Z3052⟩,Z4726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23879 ok23879)
