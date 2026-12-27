import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s36625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2089211) (lf 8560181053094384680996) (lf 57349)) (node (lf 12282355879) (lf 1080971123422527516) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 16913465464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 193520556769360) (lf 1044942876092203076) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 13355901063) (lf 3195173) (lf 9002947965552190685254) (lf 13355901063)) (node (lf 1071961176664227982) (lf 900827140072210486) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 42336231399437) (lf 8855337970971087274030) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040927463) (lf 138005084799084) (lf 16040927463) (lf 16040927463))) (node (node (lf 14026924173) (lf 3424599) (lf 14026924173) (lf 14026924173)) (node (lf 135802102669463) (lf 105563585773596) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 1130522262853320712) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374758) (lf 936823496532164616) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1269899) (lf 11543085091) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 139650057355316) (lf 16980091061) (lf 16980091061)) (node (lf 53332287348821) (lf 1130537656821645332) (lf 53332287348821) (lf 53332287348821)) (node (lf 69827109511283) (lf 118756785979406) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 1335431) (lf 1148555360443547838) (lf 107763280150566) (lf 1335431)) (node (lf 15637880997) (lf 1144021518340046878) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453641) (lf 1135001674700914718) (lf 44535120453641) (lf 44535120453641)) (node (lf 942183) (lf 1130517868967493702) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3195187) (lf 1071971067906326608) (lf 1006739467)) (node (lf 12282388627) (lf 138551351337024) (lf 12282388627) (lf 12282388627)) (node (lf 936861435992506508) (lf 900819986267308086) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13282160193960349040712) (lf 7969633025762309292040) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058262908980) (lf 109961766567966) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12544308436063486623764) (lf 1130511268005314572) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13577312605488510992464) (lf 6051171644292049518604) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14966579343) (lf 12885450816) (lf 14966579343) (lf 14966579343)) (node (lf 12953575599) (lf 117660629778496) (lf 12953575599) (lf 12953575599)) (node (lf 136904298930391) (lf 10403102742) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204444672183) (lf 936830093601931284) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 108863999754296) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 954870334929666092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 8855247897879028072492) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925283) (lf 1044949471014486096) (lf 1925283) (lf 1925283))) (node (node (lf 13758472331) (lf 3440961) (lf 135255500439656) (lf 13758472331)) (node (lf 99517816152213) (lf 1080976073842098252) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 1144052856703139904) (lf 1712209) (lf 1712209)) (node (lf 16712016073) (lf 6125057697579801018376) (lf 16712016073) (lf 16712016073))) (node (node (lf 954848892909928580) (lf 3285391) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516147) (lf 11543363628) (lf 516147) (lf 516147)) (node (lf 9003002017000365523092) (lf 1130485979371716622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306159701) (lf 108861046964236) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 352291) (lf 14362894422) (lf 352291) (lf 352291)) (node (lf 614467) (lf 116561923440716) (lf 614467) (lf 614467)) (node (lf 2056413) (lf 1130517866820010022) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 91269531746326) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617319431) (lf 3211543) (lf 9002947964452679057476) (lf 2617319431)) (node (lf 846771849111306380) (lf 1080971124630487086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311039013001) (lf 138550008463404) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241477) (lf 1130538760896692312) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863536647) (lf 3391821) (lf 43433863536647) (lf 43433863536647)) (node (lf 9002857885867424645268) (lf 138552827101251) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556937) (lf 1144046255204073550) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574799) (lf 101164197019656) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100615985488007) (lf 3416479) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 123156980039726) (lf 1400987) (lf 1400987)) (node (lf 122610110881991) (lf 1130534357884059662) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104933028053) (lf 7231862345302922264590) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15369347237) (lf 17046683683) (lf 15369347237) (lf 15369347237)) (node (lf 125907840344261) (lf 131955623329876) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 1130522266074546232) (lf 14832804045) (lf 14832804045)) (node (lf 136905775456473) (lf 135249997512726) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 155655) (lf 139105000128700) (lf 108862657576996) (lf 155655)) (node (lf 15503646887) (lf 774708756708950046) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575462789314) (lf 7527046286976412385308) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123710025179345) (lf 1071964473856475204) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 145136138895364) (lf 3326245) (lf 1044943972449714246) (lf 145136138895364)) (node (lf 7583834159) (lf 1080971125167358006) (lf 7583834159) (lf 7583834159)) (node (lf 59928551661581) (lf 9150666020136072118318) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 1130538762373087342) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155209) (lf 3342681) (lf 1155209) (lf 1155209)) (node (lf 7010591510958326464662) (lf 116558702215196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 9127026696) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788341934) (lf 8560262102494514708488) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1279055281468424204) (lf 11678277678) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1564735) (lf 12214452278) (lf 1564735) (lf 1564735)) (node (lf 66526963769431) (lf 1130494776001740822) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440279095) (lf 82473304375316) (lf 66528440279095) (lf 66528440279095)))) (node (node (node (lf 1597579) (lf 3187075) (lf 114360350015526) (lf 1597579)) (node (lf 127555698213028) (lf 810742495423397932) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933703852101) (lf 7896071241543333707806) (lf 48933703852101) (lf 48933703852101)) (node (lf 106994141370981130044981282) (lf 108862053908550) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 130855843250256) (lf 7453250302387237781643)) (node (lf 1482805) (lf 918844288233209928) (lf 1482805) (lf 1482805)) (node (lf 61028331806795) (lf 9150548930943806783542) (lf 61028331806795) (lf 61028331806795)) (node (lf 132506789404873) (lf 6051198663690790535176) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46731190509587) (lf 3309923) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416639157) (lf 117658348077086) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319301) (lf 1130517865075179532) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507124957392) (lf 6789140486433576091660) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1302685) (lf 13423370312) (lf 1302685) (lf 1302685)) (node (lf 12819292319) (lf 16913006656) (lf 12819292319) (lf 12819292319)) (node (lf 136903762026697) (lf 891802896575283236) (lf 136903762026697) (lf 136903762026697)) (node (lf 140204310421719) (lf 1044916484659019796) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 12348915768) (lf 11074084997)) (node (lf 7315234859) (lf 1080971124496269356) (lf 7315234859) (lf 7315234859)) (node (lf 128107132035271) (lf 7527091331768779194412) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 1130534362313244752) (lf 1876069) (lf 1876069))) (node (node (lf 13758472325) (lf 3178821) (lf 13758472325) (lf 13758472325)) (node (lf 134702859493557) (lf 131954482479182) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750412361) (lf 1080973869248528456) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943819) (lf 9002749773083725561864) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087519248516) (lf 3277173) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564861) (lf 131952938975276) (lf 1564861) (lf 1564861)) (node (lf 65426915254343) (lf 1130504671069667342) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305913909) (lf 972854492574449676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1400995) (lf 15033983072) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 136353133035596) (lf 1663171) (lf 1663171)) (node (lf 2056415) (lf 91269867864102) (lf 2056415) (lf 2056415)) (node (lf 66528440295481) (lf 107762206408726) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 972885278900027460) (lf 4764852231)) (node (lf 7449468971) (lf 900818892459933748) (lf 7449468971) (lf 7449468971)) (node (lf 8560226109437932765320) (lf 8855446056262632734764) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 16846094424) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593105864873598986) (lf 3440975) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 31339772698647) (lf 1117024657037197347) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206733) (lf 9372063005305799114848) (lf 15101206733) (lf 15101206733)) (node (lf 69826438324271) (lf 8560172030501967134728) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 819742003734659206) (lf 3441023) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548349) (lf 139649654702126) (lf 1548349) (lf 1548349)) (node (lf 135804116164807) (lf 1130485979774369812) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641074869) (lf 738668411462385678) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99517413499013) (lf 878288799225069596) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 123159664394326) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832738461) (lf 1130534360702631992) (lf 14832738461) (lf 14832738461)) (node (lf 136905641238713) (lf 8560036937906308562980) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089087) (lf 118758262374436) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 819744752982736926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 1135006072613273628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101305041) (lf 1107993270875504708) (lf 15101305041) (lf 15101305041))) (node (node (lf 145140366778374) (lf 3260711) (lf 134153707094086) (lf 145140366778374)) (node (lf 1466419) (lf 900827140743299136) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 1135007173735530548) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 16846323828) (lf 16577781927) (lf 16577781927))) (node (node (lf 114358739894408) (lf 3490139) (lf 114358739894408) (lf 114358739894408)) (node (lf 9076653869361651826838) (lf 136349911810076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135158341) (lf 698136016963354636) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584211053) (lf 127552476479496) (lf 7584211053) (lf 7584211053))) (node (node (lf 8117414155484147122316) (lf 12080144436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 131953610063926) (lf 8523358271) (lf 8523358271)) (node (lf 66526426865737) (lf 1130512368188047382) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975031351) (lf 828743702544842772) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1089541) (lf 3260675) (lf 127554489745446) (lf 1089541)) (node (lf 1400875) (lf 878307491996762156) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 1080950779504345118) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876163) (lf 1098987171132375110) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888517) (lf 3277113) (lf 127557845188696) (lf 24740957888517)) (node (lf 64325255864341) (lf 963880284506996808) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028331806735) (lf 900825483825446976) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905372803301) (lf 666607518889443336) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 99516339626131) (lf 3228009) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622839) (lf 16912728094) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771093) (lf 85221547278348) (lf 134704738771093) (lf 134704738771093)) (node (lf 1990771) (lf 9002749775282748817420) (lf 1990771) (lf 1990771))) (node (node (lf 1843359) (lf 1335374) (lf 1843359) (lf 1843359)) (node (lf 17114325151) (lf 116561655005256) (lf 17114325151) (lf 17114325151)) (node (lf 1117012018962530504) (lf 1071946881670430756) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 140204310192311) (lf 134150351650836) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 7674737355146901635140) (lf 13221601413)) (node (lf 4094009357) (lf 1144021519279570988) (lf 4094009357) (lf 4094009357)) (node (lf 128106595147913) (lf 9371810775139363586092) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258149) (lf 13959299099) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3342661) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996881045) (lf 963886874261880899) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843418185) (lf 1135024767264014408) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722662989) (lf 7969741112153366380552) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 47830836371463) (lf 3252619) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056381) (lf 98967723868206) (lf 2056381) (lf 2056381)) (node (lf 65426781003799) (lf 1130512367651176462) (lf 65426781003799) (lf 65426781003799)) (node (lf 13724918087123332661300) (lf 1098955282677858316) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 55528894341157) (lf 16107724912) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 14362001486) (lf 55531042086981) (lf 55531042086981)) (node (lf 1728667) (lf 1130537658029604902) (lf 1728667) (lf 1728667)) (node (lf 66527500640313) (lf 972859990132588566) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 13154222148) (lf 9597689991)) (node (lf 7449468943) (lf 954870335466537012) (lf 7449468943) (lf 7449468943)) (node (lf 1663051) (lf 7379517380278345973806) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1130534363923857512) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480967) (lf 3244369) (lf 10671480967) (lf 10671480967)) (node (lf 65424633159703) (lf 138555109695608) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 698139315229851656) (lf 16174948553) (lf 16174948553)) (node (lf 69826438094895) (lf 7674737322161552801800) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 963870386419851398) (lf 1335363) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074925) (lf 112162266251316) (lf 4094074925) (lf 4094074925)) (node (lf 135804116066455) (lf 882790749048438804) (lf 135804116066455) (lf 135804116066455)) (node (lf 134705544077493) (lf 90169483231246) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8412526040113556504708) (lf 878300893853155356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 139652339056726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114603743) (lf 16845832248) (lf 17114603743) (lf 17114603743)) (node (lf 1121531563521933496) (lf 7969822192339821985828) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1335429) (lf 14093884496544902529086) (lf 1098968476817391652) (lf 1335429)) (node (lf 12416508041) (lf 900827138461597726) (lf 12416508041) (lf 12416508041)) (node (lf 57729259987013) (lf 900805692616146972) (lf 57729259987013) (lf 57729259987013)) (node (lf 942181) (lf 13154345028) (lf 942181) (lf 942181))) (node (node (lf 1122437) (lf 3178801) (lf 118761215164496) (lf 1122437)) (node (lf 92487031301390908245950482) (lf 954868679756505152) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724033677) (lf 9150485879449511854132) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642343) (lf 630578721870413832) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 95668115193886) (lf 66524279136309) (lf 66524279136309)) (node (lf 64327403610133) (lf 747682759690207244) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695761) (lf 9003083039456151584776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1288063580369010702) (lf 12214362166) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4228243487) (lf 109964048269376) (lf 4228243487) (lf 4228243487)) (node (lf 123709622509781) (lf 137998776500246) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905775538391) (lf 7674737328758622568468) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 107764488110136) (lf 4630585349)) (node (lf 11611234443) (lf 918841537910636588) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 8855220876281263800364) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892547) (lf 13288562758) (lf 1892547) (lf 1892547))) (node (node (lf 9887797112474035109892) (lf 3522875) (lf 134154915053656) (lf 9887797112474035109892)) (node (lf 93091568025198314593337364) (lf 1144024269602144328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920481182758551622) (lf 1080969471202017344) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15638241481) (lf 7305586267904576503816) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108525670533) (lf 3391851) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 100067101294636) (lf 16711688377) (lf 16711688377)) (node (lf 9003002018649834406084) (lf 1107970729880502284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880275) (lf 101164465455116) (lf 16577880275) (lf 16577880275))) (node (node (lf 123158188507292) (lf 14227767363) (lf 123158188507292) (lf 123158188507292)) (node (lf 106115624304824) (lf 136352864600136) (lf 106115624304824) (lf 106115624304824)) (node (lf 1558312546783019034) (lf 882796796832153638) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 9372063017957968232630) (lf 8560027923010472411158) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 7231862348606289805445) (lf 3244303) (lf 7969930296323065118788) (lf 7231862348606289805445)) (node (lf 846771849111306380) (lf 918841538044854318) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906181) (lf 8855355984270085161004) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 1130531064315183192) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750411) (lf 3293511) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 1117009263874179139) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716465226540220488) (lf 9372062992111659581512) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826572574827) (lf 91268592222216) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10256777044239291965446) (lf 3449251) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056383) (lf 112161863598126) (lf 2056383) (lf 2056383)) (node (lf 12618104419557713788950) (lf 1044920335231418382) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 139104664576213) (lf 6051207674188580175886) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10773348927598900822020) (lf 2064419) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 2064462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305045) (lf 882806692436803640) (lf 15101305045) (lf 15101305045)) (node (lf 13872496542763149099064) (lf 1098960780235997206) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 7969930297422576746566) (lf 10134610055)) (node (lf 855780147877691534) (lf 1116999922052169780) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758980235) (lf 9150404811357684154414) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 16846225512) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3424597) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730988573316399126) (lf 94568469331996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839167571) (lf 882790748243132424) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 9002902895471056437256) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253979) (lf 13087506460) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 123157382692916) (lf 12953559213) (lf 12953559213)) (node (lf 9076770979996205891734) (lf 1130517865612050452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9150688575524852891828) (lf 108861181181966) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10847144912193109418018) (lf 918841536836894748) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 56630687948871) (lf 139653010145376) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114587295) (lf 936856482887630916) (lf 17114587295) (lf 17114587295)) (node (lf 1121530463204868280) (lf 7305793448880598712356) (lf 1121530463204868280) (lf 1121530463204868280)))))) (node (node (node (node (node (lf 155653) (lf 2056435) (lf 891802893421166628) (lf 155653)) (node (lf 11745419399) (lf 1116999920441557020) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768159698950) (lf 139654620758136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 23623114840) (lf 1130531062973005892) (lf 23623114840) (lf 23623114840))) (node (node (lf 13356032135) (lf 3227941) (lf 114362497499206) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 954863182198366262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 1116988373153202222) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 1269868) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171593) (lf 3490135) (lf 1171593) (lf 1171593)) (node (lf 100617327796375) (lf 109961632350236) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309199059) (lf 85221278842888) (lf 16309199059) (lf 16309199059)) (node (lf 9372026984762366017710) (lf 8781587002582412951560) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1286173) (lf 11544059948) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 105565330604086) (lf 12684992669) (lf 12684992669)) (node (lf 48934106603593) (lf 1130538756333289492) (lf 48934106603593) (lf 48934106603593)) (node (lf 69827109511271) (lf 127552879132686) (lf 69827109511271) (lf 69827109511271)))) (node (node (node (lf 1597575) (lf 1148555359906676926) (lf 7674737338654227218470) (lf 1597575)) (node (lf 15637717129) (lf 783720904101576748) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745223) (lf 7379481342685233922078) (lf 57730333745223) (lf 57730333745223)) (node (lf 843843) (lf 1130522267014070342) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3391797) (lf 1098992666073202768) (lf 9597722763)) (node (lf 16308953267) (lf 138551552901184) (lf 16308953267) (lf 16308953267)) (node (lf 990906280989769868) (lf 7896107283534492270646) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13282196222757368004680) (lf 639585921125171208) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058732695606) (lf 112160789856286) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12544308434414017740820) (lf 891797947766325260) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192074449) (lf 78074720927756) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14966841503) (lf 13087801408) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 123158187999296) (lf 12953575583) (lf 12953575583)) (node (lf 136903762043081) (lf 16845553686) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775440087) (lf 114359142055956) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 936849884811231288) (lf 4630683653)) (node (lf 1417261) (lf 963864889196724268) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 1135006073687015468) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 1130531063778312272) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093899) (lf 3506497) (lf 16375513196) (lf 112710479093899)) (node (lf 134702322573477) (lf 1117004870861127756) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523156041) (lf 918844280381472840) (lf 44535523156041) (lf 44535523156041)) (node (lf 9150666052579048063176) (lf 7305649318299359805448) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 954862087519248530) (lf 3457393) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516123) (lf 116559775957036) (lf 516123) (lf 516123)) (node (lf 9003002018649834291348) (lf 738675560569667598) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 66528306159669) (lf 7969930265536739541004) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 417827) (lf 15033172003) (lf 417827) (lf 417827)) (node (lf 680003) (lf 117661435084876) (lf 680003) (lf 680003)) (node (lf 1810587) (lf 1130522264866586662) (lf 1810587) (lf 1810587)) (node (lf 66528440393833) (lf 9076626829067826954262) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4764803079) (lf 3277079) (lf 9076734940747651481668) (lf 4764803079)) (node (lf 103365704188044) (lf 138551552753710) (lf 103365704188044) (lf 103365704188044)) (node (lf 128107668906121) (lf 1135023665873322028) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 14496235547) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3457357) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 138552827994198) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 9371954912317672259668) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574767) (lf 7305793433487435923464) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532423) (lf 3359103) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 131953073193006) (lf 2056363) (lf 2056363)) (node (lf 135804250415303) (lf 1130538755930636302) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028021) (lf 7305649321597894688782) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12148056197) (lf 17046986878) (lf 12148056197) (lf 12148056197)) (node (lf 112713432342661) (lf 136353669906516) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353237) (lf 1130531062167699512) (lf 16980353237) (lf 16980353237)) (node (lf 136905775456441) (lf 6789149506826970382372) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 548871) (lf 1139548161054572732) (lf 114360215797796) (lf 548871)) (node (lf 15503515783) (lf 878296495940796446) (lf 15503515783) (lf 15503515783)) (node (lf 963880284776317062) (lf 8264916049926136627228) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101321433) (lf 1130534361507938372) (lf 15101321433) (lf 15101321433))) (node (node (lf 1188989884648439812) (lf 3162407) (lf 127556637229126) (lf 1188989884648439812)) (node (lf 7583834157) (lf 1116999922186387510) (lf 7583834157) (lf 7583834157)) (node (lf 12249124497688531386436) (lf 1135039059170557998) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911047) (lf 15973179502) (lf 16040911047) (lf 16040911047))) (node (node (lf 14026907785) (lf 3359067) (lf 14026907785) (lf 14026907785)) (node (lf 9076653869361651925158) (lf 117658213859356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309182611) (lf 10402988040) (lf 16309182611) (lf 16309182611)) (node (lf 1144045712696983726) (lf 972852293551194120) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10478020865789331144716) (lf 11677491246) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 116560447045686) (lf 4362592311) (lf 4362592311)) (node (lf 66526426882121) (lf 1130504671606538262) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440148023) (lf 7305649324896429572116) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1335443) (lf 3195139) (lf 972868786225610790) (lf 1335443)) (node (lf 127554490237064) (lf 878300894926897196) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729796874309) (lf 9150449838557864919070) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892581) (lf 138001997725766) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3424567) (lf 134154378182736) (lf 1155085)) (node (lf 31339638579221) (lf 109956397858883) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523139599) (lf 1135024766056054838) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175145191) (lf 6124985639985762959368) (lf 16175145191) (lf 16175145191))) (node (node (lf 29139004465157) (lf 3342691) (lf 29139004465157) (lf 29139004465157)) (node (lf 136901614297269) (lf 123155906297886) (lf 136901614297269) (lf 136901614297269)) (node (lf 117112149942421) (lf 972862741059141644) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175186128) (lf 7305649320498383061004) (lf 16175186128) (lf 16175186128))) (node (node (lf 12953313437) (lf 13691543628) (lf 12953313437) (lf 12953313437)) (node (lf 17114325175) (lf 139650862661696) (lf 17114325175) (lf 17114325175)) (node (lf 136904298930377) (lf 1130512369127571492) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310421687) (lf 127553281785876) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 130854232637496) (lf 13221568645)) (node (lf 24741897609229) (lf 1116999921515298860) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 7896026213243641315372) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 1130537660848177232) (lf 7315726437) (lf 7315726437))) (node (node (lf 11611119757) (lf 3195205) (lf 11611119757) (lf 11611119757)) (node (lf 101716973625493) (lf 136352529055822) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843434569) (lf 1117002666804363336) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943787) (lf 90169080578056) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 3342709) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 136350985551916) (lf 1548467) (lf 1548467)) (node (lf 48934106488855) (lf 882790748645785614) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724918087124272316468) (lf 118756651761676) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1466531) (lf 16107044899) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 16913104972) (lf 1728707) (lf 1728707)) (node (lf 1826971) (lf 137999850242086) (lf 1826971) (lf 1826971)) (node (lf 66528440164409) (lf 108861718052886) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 2617434119) (lf 3440925) (lf 118760409858116) (lf 2617434119)) (node (lf 3154436111) (lf 900827139937992756) (lf 3154436111) (lf 3154436111)) (node (lf 8560262138234951729288) (lf 1135030262943186988) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 127553751580776) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598982) (lf 3457359) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 65424767508519) (lf 1117024662070427760) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948557) (lf 9372063014101892137072) (lf 16174948557) (lf 16174948557)) (node (lf 61030076637231) (lf 882780301003620360) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 963857191810515078) (lf 3473791) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575925) (lf 100067638165556) (lf 4362575925) (lf 4362575925)) (node (lf 118211661586583) (lf 747682760227078164) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 8781388847497343172622) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125906229502117) (lf 774708756574732316) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 131955757547606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353181) (lf 1130537659237564472) (lf 16980353181) (lf 16980353181)) (node (lf 136905641107641) (lf 9076545771971115532324) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1106053) (lf 1720444884832141422) (lf 1044925280752042020) (lf 1106053)) (node (lf 12416508069) (lf 878301993499017246) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 9371765730346996776988) (lf 1646665) (lf 1646665)) (node (lf 15101272273) (lf 1130538759554515012) (lf 15101272273) (lf 15101272273))) (node (node (lf 145140366778372) (lf 3309863) (lf 135253218738246) (lf 145140366778372)) (node (lf 3691421747) (lf 918841539252813888) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 7896071253637961613364) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 16510050422) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 3539291) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 16912711708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 46734814781461) (lf 698139315498287116) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856913489) (lf 1071931485487726600) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 13087703092) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 136351656640566) (lf 4228309039) (lf 4228309039)) (node (lf 66526963769417) (lf 1130517865746268182) (lf 66526963769417) (lf 66526963769417)) (node (lf 113039213253971786519593014) (lf 101165002326036) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 872488965) (lf 3293443) (lf 11140956198) (lf 872488965)) (node (lf 3154485291) (lf 900814494413422636) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 6641611587432091074604) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876131) (lf 1130537660177088582) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932933) (lf 3359035) (lf 1098997064119713880) (lf 42333143932933)) (node (lf 64324987297813) (lf 1080973874818842696) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028197556295) (lf 8265042170506912530496) (lf 61028197556295) (lf 61028197556295)) (node (lf 132506789388489) (lf 8781316786604770230280) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117108525670547) (lf 3260777) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526453) (lf 139648580960286) (lf 12953526453) (lf 12953526453)) (node (lf 134705007206597) (lf 1071941932861472780) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 90169349013516) (lf 7986913395) (lf 7986913395))) (node (node (lf 1581213) (lf 639043) (lf 1581213) (lf 1581213)) (node (lf 1581121) (lf 117661166649416) (lf 1581121) (lf 1581121)) (node (lf 1117015867454570696) (lf 11007123492) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 135805189939383) (lf 6125057705276382412822) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074183301) (lf 3293453) (lf 7969885260326791331908) (lf 11074183301)) (node (lf 7315234829) (lf 864786796906020910) (lf 7315234829) (lf 7315234829)) (node (lf 119311039013061) (lf 7527172396562072010796) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852630117) (lf 13959913552) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 3162439) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859460773) (lf 963886881576763476) (lf 134702859460773) (lf 134702859460773)) (node (lf 62128917192781) (lf 9371909869724328706120) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722466349) (lf 747672312182259720) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447049751) (lf 3277175) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 100067235512366) (lf 1564851) (lf 1564851)) (node (lf 65426780905495) (lf 936833944174329870) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028083) (lf 9396125708) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10773132750418740527108) (lf 16644333688) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412128261) (lf 15033172046) (lf 46734412128261) (lf 46734412128261)) (node (lf 2056395) (lf 1130538757541249062) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164312) (lf 118757322850326) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 130855037943876) (lf 10134560903)) (node (lf 61026049777679) (lf 963869282075697204) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 7896026214343152943150) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 1130537662458789992) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222791) (lf 3293521) (lf 11745222791) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 1144050657881211000) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16175079633) (lf 738675560167014408) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735787) (lf 7969885227341442498568) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7896026205551422750854) (lf 10469269532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 12080234548) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571270) (lf 1130511268542185492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298276040563618513108) (lf 91268994875406) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1368103) (lf 878301993364799516) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 131956428636256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321375) (lf 891820488761327684) (lf 15101321375) (lf 15101321375)) (node (lf 1121531563521802424) (lf 8560118002699601379364) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1597573) (lf 140204310388959) (lf 130852890460196) (lf 1597573)) (node (lf 15637880999) (lf 918841536971112478) (lf 15637880999) (lf 15637880999)) (node (lf 40136939708425) (lf 1135024764311224348) (lf 40136939708425) (lf 40136939708425)) (node (lf 827459) (lf 16845930564) (lf 827459) (lf 827459))) (node (node (lf 13490004101) (lf 3211569) (lf 1044949470007853136) (lf 13490004101)) (node (lf 12282405043) (lf 963875879145463872) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 9371954894725486215220) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642313) (lf 76974940848136) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013707411) (lf 3440993) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 98966650126366) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327135043605) (lf 828747552983023628) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194665) (lf 130851011411976) (lf 7584194665) (lf 7584194665))) (node (node (lf 10551816850382935736334) (lf 13087719478) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341871) (lf 112163071557696) (lf 8523341871) (lf 8523341871)) (node (lf 119311441764553) (lf 1130534358420930582) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905775538359) (lf 7969885233938512265236) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 7674737348549831868472) (lf 1409392645)) (node (lf 15772000427) (lf 94568939372588) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 7379508371979579588652) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892515) (lf 16845946950) (lf 1892515) (lf 1892515))) (node (node (lf 9887797121270128132100) (lf 3350935) (lf 135254426697816) (lf 9887797121270128132100)) (node (lf 93091568025198314593222676) (lf 112163272900684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12322785372643846045710) (lf 1144019866924728384) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 136905372803273) (lf 7674521149379438624776) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117110136348821) (lf 3195245) (lf 117110136348821) (lf 117110136348821)) (node (lf 1116998273120780468) (lf 105564659515436) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8117540287063797563540) (lf 1130538755796418572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 7969876222341210996748) (lf 16577880243) (lf 16577880243))) (node (node (lf 1335331) (lf 14228676692) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 16913072200) (lf 1597507) (lf 1597507)) (node (lf 1827037) (lf 1130511269750145062) (lf 1827037) (lf 1827037)) (node (lf 9150697582724241866934) (lf 90170020102166) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1105927) (lf 3195157) (lf 8560226106682844512324) (lf 1105927)) (node (lf 103365704237220) (lf 107214061289518) (lf 103365704237220) (lf 103365704237220)) (node (lf 119310502109321) (lf 1135019267826745388) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 138003205685336) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794827) (lf 3342663) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857885867424759956) (lf 138552692867139) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078771788) (lf 138552155947084) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856929871) (lf 7231952413996934955016) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 100615985488019) (lf 3506553) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 11677581358) (lf 1466539) (lf 1466539)) (node (lf 12618104419557713690646) (lf 1130531059349127182) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 139104664576181) (lf 82472901722126) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88255274414894044026257412) (lf 2064547) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 17046683726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305037) (lf 1130511270958104632) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554793) (lf 10067214358) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 8560226107782356140102) (lf 11208351879)) (node (lf 1071961176664260774) (lf 1144021519816441908) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1053954476615417994) (lf 9371765740242601426990) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 130852286480492) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206178758790) (lf 3539285) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107957927) (lf 95667980976156) (lf 101717107957927) (lf 101717107957927)) (node (lf 7718215763) (lf 891797947497889800) (lf 7718215763) (lf 7718215763)) (node (lf 140203907735727) (lf 108860778528776) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286299) (lf 10940039198) (lf 1286299) (lf 1286299)) (node (lf 16980123837) (lf 131953475846196) (lf 16980123837) (lf 16980123837)) (node (lf 9076798002144061472918) (lf 1044920335634071572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298262528114529304756) (lf 936826795067047950) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10847144907794593103878) (lf 107212853329948) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834057990151) (lf 136355548954736) (lf 47834057990151) (lf 47834057990151)) (node (lf 1144037465621446814) (lf 1130517868833275972) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1040507) (lf 8560172045895129923620) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 548869) (lf 2056427) (lf 9002902910864219226148) (lf 548869)) (node (lf 15503581351) (lf 138551552606236) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 17047715966) (lf 127008023060679) (lf 127008023060679)) (node (lf 23623114832) (lf 107762542280772) (lf 23623114832) (lf 23623114832))) (node (node (lf 7305658333200028598407) (lf 3260709) (lf 8560262136579375169606) (lf 7305658333200028598407)) (node (lf 4362461229) (lf 963870381587324982) (lf 4362461229) (lf 4362461229)) (node (lf 44535388872717) (lf 1144009971320078382) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 2056300) (lf 15638257863) (lf 15638257863))) (node (node (lf 14026924169) (lf 3539287) (lf 14026924169) (lf 14026924169)) (node (lf 135801968418967) (lf 112160655638556) (lf 135801968418967) (lf 135801968418967)) (node (lf 14295916691) (lf 137997836976136) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 9002947931467330224136) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1279038238836817932) (lf 11543273516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16980091053) (lf 109963377180726) (lf 16980091053) (lf 16980091053)) (node (lf 66526426882133) (lf 16845537300) (lf 66526426882133) (lf 66526426882133)) (node (lf 69827109511255) (lf 9530343438) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1204363) (lf 9408965512754617893054) (lf 108862791794726) (lf 1204363)) (node (lf 15637880969) (lf 878297596391964716) (lf 15637880969) (lf 15637880969)) (node (lf 48933166964745) (lf 864777995108745246) (lf 48933166964745) (lf 48933166964745)) (node (lf 942187) (lf 1044943975603830854) (lf 942187) (lf 942187))) (node (node (lf 13624254603) (lf 3424565) (lf 13959528528) (lf 13624254603)) (node (lf 16308920467) (lf 1144019869408149568) (lf 16308920467) (lf 16308920467)) (node (lf 990904631520952460) (lf 1135017069474545718) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13282196226605860044872) (lf 9002650693891923230728) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1220629) (lf 3162467) (lf 1220629) (lf 1220629)) (node (lf 1405189058732695604) (lf 10603839518) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 12544308436063486509076) (lf 1130512367516958732) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507124957392) (lf 81373255860236) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 122606218043535) (lf 13423108168) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 131954281152576) (lf 17114341567) (lf 17114341567)) (node (lf 123709622493385) (lf 747687708499165220) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905775440055) (lf 972858890620960788) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 114361557975096) (lf 4630814725)) (node (lf 3020251173) (lf 1008900885470511148) (lf 3020251173) (lf 3020251173)) (node (lf 110514274869385) (lf 9371756731943835041836) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 114359612047440) (lf 1990819) (lf 1990819))) (node (node (lf 10537246853) (lf 3522881) (lf 16509747308) (lf 10537246853)) (node (lf 134702322573461) (lf 138552156905548) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412365) (lf 8855355999663247949896) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976939) (lf 738665112927502344) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087049461892) (lf 3482023) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007679) (lf 117659287601196) (lf 1007679) (lf 1007679)) (node (lf 1761367) (lf 747682759824424974) (lf 1761367) (lf 1761367)) (node (lf 64329148440629) (lf 936825695555420172) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1351843) (lf 15033720928) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 123158993305676) (lf 1614019) (lf 1614019)) (node (lf 1827027) (lf 1044926383417786406) (lf 1827027) (lf 1827027)) (node (lf 66528440393785) (lf 101165136543766) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1543626759) (lf 3326231) (lf 114362363281476) (lf 1543626759)) (node (lf 1433647) (lf 1144021519413788718) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 8855401020266358947884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 14496784472) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448981879698046982) (lf 3359055) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339772796951) (lf 1144031966183538774) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432137) (lf 9371954913417183887446) (lf 14027432137) (lf 14027432137)) (node (lf 62129856700463) (lf 7674728314962298044424) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782210711) (lf 3383707) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 136351119769646) (lf 2056347) (lf 2056347)) (node (lf 119311441649815) (lf 10403037198) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641205973) (lf 7969732108252646506510) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15369412773) (lf 17046683715) (lf 15369412773) (lf 15369412773)) (node (lf 125908377215173) (lf 16913170516) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832803997) (lf 138001058201656) (lf 14832803997) (lf 14832803997)) (node (lf 136905775325369) (lf 7305658340891777351716) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 155659) (lf 139104999932092) (lf 8560262117887677497380) (lf 155659)) (node (lf 100617059360903) (lf 783713201077731358) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 1135001674566696988) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101321425) (lf 1098986071620747332) (lf 15101321425) (lf 15101321425))) (node (node (lf 1188989884648439812) (lf 3211559) (lf 13288439878) (lf 1188989884648439812)) (node (lf 167133283991596) (lf 138551552819254) (lf 167133283991596) (lf 167133283991596)) (node (lf 12248998395249496195084) (lf 7896026217641687826484) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040911015) (lf 16846274670) (lf 16040911015) (lf 16040911015))) (node (node (lf 1712269) (lf 3391835) (lf 1712269) (lf 1712269)) (node (lf 9076653869361651925142) (lf 123155772080156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 9127813128) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 118756383326216) (lf 1974385) (lf 1974385))) (node (node (lf 10537312397) (lf 13087653934) (lf 10537312397) (lf 10537312397)) (node (lf 4362592303) (lf 117659958689846) (lf 4362592303) (lf 4362592303)) (node (lf 53332287332425) (lf 882790749182656534) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975260727) (lf 8560027921910960783380) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1597587) (lf 3219847) (lf 118758396592166) (lf 1597587)) (node (lf 127555698213000) (lf 878301994438541356) (lf 127555698213000) (lf 127555698213000)) (node (lf 44535120437257) (lf 9371810767442782191646) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925349) (lf 1071965573368102982) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888523) (lf 3178809) (lf 135253889826896) (lf 24740957888523)) (node (lf 31339638464533) (lf 109964249645128) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806791) (lf 9371954895824997842998) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712016103) (lf 7305577260705321746440) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801187861) (lf 3178857) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 131951999451166) (lf 12953526455) (lf 12953526455)) (node (lf 134704738771141) (lf 1130522263121756172) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507124957392) (lf 7969732107153134878732) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 15100797085) (lf 13690830915) (lf 15100797085) (lf 15100797085)) (node (lf 12819226783) (lf 112163608428616) (lf 12819226783) (lf 12819226783)) (node (lf 1008925627905638600) (lf 1044925283906158628) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310323415) (lf 1098959680724369428) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 134152767569976) (lf 10000375941)) (node (lf 3020201997) (lf 138550009159724) (lf 3020201997) (lf 3020201997)) (node (lf 128107668906183) (lf 9371765739143089799212) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852597349) (lf 1107999867945271376) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758603405) (lf 3227973) (lf 13758603405) (lf 13758603405)) (node (lf 134702591025317) (lf 16913031246) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192783) (lf 1144024264971239496) (lf 62128917192783) (lf 62128917192783)) (node (lf 1126030764498567338) (lf 7305658325498614562824) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 30238650327059) (lf 3162487) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 16912842796) (lf 1548459) (lf 1548459)) (node (lf 65426915254295) (lf 1130511268139532302) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724918087124272185396) (lf 1044912086612508684) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1351717) (lf 16107462768) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 139651667968076) (lf 1613893) (lf 1613893)) (node (lf 1728715) (lf 1071947981182058534) (lf 1728715) (lf 1728715)) (node (lf 66528306077785) (lf 936831193113559062) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 4764917767) (lf 3473693) (lf 1044942872938086468) (lf 4764917767)) (node (lf 7449468967) (lf 918841538447507508) (lf 7449468967) (lf 7449468967)) (node (lf 8560262142083443769480) (lf 9150666019036560490540) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 138004279427176) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480971) (lf 3178833) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508503) (lf 138554572824688) (lf 65424767508503) (lf 65424767508503)) (node (lf 132506252353737) (lf 10402881644) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438291535) (lf 9002893888271801679880) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 963870386419851410) (lf 3506559) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575917) (lf 105565196386356) (lf 4362575917) (lf 4362575917)) (node (lf 135804653068487) (lf 1130494775867523092) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 9002749776382260445198) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125905692565637) (lf 878296495806578716) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 136353804124246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9298167940976408625308) (lf 1130538758749208632) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 136904835801273) (lf 91270471270436) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1138821) (lf 1720444884832141374) (lf 9003056033251550101540) (lf 1138821)) (node (lf 11208532105) (lf 864780749256523806) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 1135012669683138588) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714764496) (lf 13153894427) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1122439) (lf 3326247) (lf 8560262142076933308496) (lf 1122439)) (node (lf 3557187603) (lf 105564055650368) (lf 3557187603) (lf 3557187603)) (node (lf 112713566560397) (lf 900818886755680308) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 16846340214) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 139648446742556) (lf 1515577) (lf 1515577)) (node (lf 64327403610181) (lf 698140415009931276) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211049) (lf 1098953083654602760) (lf 7584211049) (lf 7584211049))) (node (node (lf 1288046537603203086) (lf 12214255651) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4228309023) (lf 16912924726) (lf 4228309023) (lf 4228309023)) (node (lf 12691900407449987498068) (lf 1130522263792844822) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113038991888536552793096246) (lf 7674728321559367811092) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 7305793459875714990136) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 900827139401121836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333810761) (lf 7527055302971760164908) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925351) (lf 1130538759688732742) (lf 1925351) (lf 1925351))) (node (node (lf 42334217674757) (lf 3391803) (lf 14496399448) (lf 42334217674757)) (node (lf 93089501971846011145191444) (lf 1117002671837872200) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 61028197556239) (lf 8855337980866691924032) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175145189) (lf 81372987424776) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136283283) (lf 3309929) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184565) (lf 95669054717996) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510330671253) (lf 1130534357749841932) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896979) (lf 91268860657676) (lf 7986896979) (lf 7986896979))) (node (node (lf 1843357) (lf 1597518) (lf 1843357) (lf 1843357)) (node (lf 4362575929) (lf 123158724870216) (lf 4362575929) (lf 4362575929)) (node (lf 1117015867454554312) (lf 16845668388) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9372063017957968363734) (lf 7305649325995941199894) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 13221666949) (lf 3162383) (lf 9002902928456405270596) (lf 13221666949)) (node (lf 59926403915789) (lf 878307492130979886) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 8265042159511796252716) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 13959651408) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980775231620) (lf 3211591) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 1008922877850550356) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 9150666034429723279432) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016382146554406048989228) (lf 9002758780282980319240) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10256777044239291965458) (lf 3342711) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564843) (lf 105564793733166) (lf 1564843) (lf 1564843)) (node (lf 12618104419557713788998) (lf 1130517865209397262) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905641320661) (lf 134149814779916) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10773348927599370608674) (lf 16643981379) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115943860034904130) (lf 16107044942) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1663131) (lf 11141341222) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466033208) (lf 1044917584170647574) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 134153572876356) (lf 11208302727)) (node (lf 131403384971431) (lf 963877534721294388) (lf 131403384971431) (lf 131403384971431)) (node (lf 7181279307) (lf 8264961095818015064110) (lf 7181279307) (lf 7181279307)) (node (lf 7986864231) (lf 1130538761970434152) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745353871) (lf 3342675) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855654) (lf 139654889758846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898653896) (lf 1130493675550572552) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192090799) (lf 8560181037701221892104) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269787) (lf 10940022812) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 116560312827956) (lf 4094009373) (lf 4094009373)) (node (lf 8191327264458147414166) (lf 891797948303196180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298276040563618513076) (lf 101164599672846) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 30239724199943) (lf 878307490923020316) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 136354475212896) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 1130512371275055172) (lf 17114587351) (lf 17114587351)) (node (lf 9187586568371679461560) (lf 828752498637864996) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1138823) (lf 1148555360443678942) (lf 101166210285606) (lf 1138823)) (node (lf 15637733513) (lf 107212987547678) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852103) (lf 9371954881531346681884) (lf 48933703852103) (lf 48933703852103)) (node (lf 827427) (lf 936857584546742342) (lf 827427) (lf 827427))) (node (node (lf 1646729) (lf 3244337) (lf 8781695128555888640080) (lf 1646729)) (node (lf 12148170899) (lf 963877535526600768) (lf 12148170899) (lf 12148170899)) (node (lf 990906280989769924) (lf 1135043457619787828) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 108807751488355205487820872) (lf 6051171642093026263048) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14161191059) (lf 3473761) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 100066161770526) (lf 66524816023605) (lf 66524816023605)) (node (lf 12544308436063486623812) (lf 1130504670935449612) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7584194641) (lf 134149546344456) (lf 7584194641) (lf 7584194641))) (node (node (lf 10671546511) (lf 12885426211) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 12885540928) (lf 8523341855) (lf 8523341855)) (node (lf 136903762043093) (lf 1130537656955863062) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204444672231) (lf 108861583835156) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 8560181064089500958776) (lf 2483134469)) (node (lf 11745452171) (lf 94563235029036) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485877828) (lf 7527082324569524437036) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990891) (lf 1130522267685158992) (lf 1990891) (lf 1990891))) (node (node (lf 10537246859) (lf 3375425) (lf 15570141288) (lf 10537246859)) (node (lf 101716973740197) (lf 954875284275494988) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920481182758551566) (lf 1135024766727143488) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16712081641) (lf 675614718144200712) (lf 16712081641) (lf 16712081641))) (node (node (lf 117110136283269) (lf 3244397) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 109962706092076) (lf 516157) (lf 516157)) (node (lf 9003002018649834406036) (lf 10403020812) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 107761535320076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 303139) (lf 14362632278) (lf 303139) (lf 303139)) (node (lf 565315) (lf 139651399532616) (lf 565315) (lf 565315)) (node (lf 1810643) (lf 1130512369261789222) (lf 1810643) (lf 1810643)) (node (lf 9372063017957162926262) (lf 7305658333195195957270) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1006706695) (lf 3277077) (lf 936856481880997956) (lf 1006706695)) (node (lf 95119165653132) (lf 1008901984982138926) (lf 95119165653132) (lf 95119165653132)) (node (lf 128106595131529) (lf 963864884029276204) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 1130534362850115672) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750407) (lf 3408201) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002839869819446395028) (lf 1117010363385823299) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716473473078771784) (lf 1080980466318344270) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826572574823) (lf 7305739390291907379208) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 118208171532435) (lf 3187075) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 116559910174766) (lf 1466523) (lf 1466523)) (node (lf 119311441748167) (lf 85221681496078) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706483601589) (lf 6125057700878335901710) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12148121765) (lf 2064451) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 117661971955796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980386013) (lf 1130512370469748792) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554777) (lf 130851950936086) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 936857581392625734) (lf 13355835527)) (node (lf 1071952929991475342) (lf 878307492667850806) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679437) (lf 9371810776238875213870) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 138004682096748) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722761) (lf 3359063) (lf 9597722761) (lf 9597722761)) (node (lf 101717107859607) (lf 98966515908636) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704933395) (lf 1130512367248523272) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485231) (lf 7969930263337716285448) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302683) (lf 10603749406) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 136351522422836) (lf 12685058221) (lf 12685058221)) (node (lf 9076798001593970114710) (lf 85222084149268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040562678857908) (lf 114358739402766) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10847144912192639614982) (lf 954870333855924252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768226848834) (lf 16913399920) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1843297) (lf 972885282054144068) (lf 1843297) (lf 1843297)) (node (lf 1007723) (lf 107763145932836) (lf 1007723) (lf 1007723)))))) (node (node (node (node (node (lf 90119) (lf 139105000128732) (lf 9076689887159191650340) (lf 90119)) (node (lf 12282290311) (lf 1144021518205829148) (lf 12282290311) (lf 12282290311)) (node (lf 118210990497927) (lf 8264852999531353325596) (lf 118210990497927) (lf 118210990497927)) (node (lf 193520556769360) (lf 138001863508036) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 1122313) (lf 3309861) (lf 118760544075846) (lf 1122313)) (node (lf 7583686701) (lf 963877534855512118) (lf 7583686701) (lf 7583686701)) (node (lf 59928820162573) (lf 8855392014166615818286) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 1130537662861443182) (lf 15638257831) (lf 15638257831))) (node (node (lf 1712271) (lf 3277145) (lf 1712271) (lf 1712271)) (node (lf 135801968320663) (lf 10469621788) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309215443) (lf 1071941932593037320) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374702) (lf 114358336749576) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1279055281468424212) (lf 13087637548) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 16980091037) (lf 112162400469046) (lf 16980091037) (lf 16980091037)) (node (lf 53332287348809) (lf 738675561106538518) (lf 53332287348809) (lf 53332287348809)) (node (lf 69827109511223) (lf 135249460641806) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 1335435) (lf 3162371) (lf 936839989206581286) (lf 1335435)) (node (lf 101166211170440) (lf 810742501865848876) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259986953) (lf 7822284265248361283614) (lf 57729259986953) (lf 57729259986953)) (node (lf 942147) (lf 1130531063107223622) (lf 942147) (lf 942147))) (node (node (lf 11476787339) (lf 3359031) (lf 9076870055333542608976) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 1144021520621748288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990906280989720716) (lf 1116992771199713334) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13282196226605860028488) (lf 78074452492296) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 29139004465171) (lf 3195235) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115288719541) (lf 116558836432926) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307530437) (lf 936833944040112140) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175186152) (lf 82472767504396) (lf 16175186152) (lf 16175186152))) (node (node (lf 8191210140077751713934) (lf 13422362691) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 136352327729216) (lf 12819292335) (lf 12819292335)) (node (lf 136904298930389) (lf 882795697320525860) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775308983) (lf 118757188632596) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 118759604551736) (lf 10000343173)) (node (lf 3020251149) (lf 1080958479508570156) (lf 3020251149) (lf 3020251149)) (node (lf 119311039013063) (lf 7379517379178834346028) (lf 119311039013063) (lf 119311039013063)) (node (lf 8929278100447367282850) (lf 138002668814416) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11610988677) (lf 3547567) (lf 11610988677) (lf 11610988677)) (node (lf 103916265447589) (lf 1144026468625399884) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843434573) (lf 954873077803106376) (lf 62127843434573) (lf 62127843434573)) (node (lf 109412288176133265261412394) (lf 8781388844198808289288) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7822230220957683957892) (lf 3195253) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558540946620442) (lf 123156845821996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106587207) (lf 1130494775464869902) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306044981) (lf 114358605185036) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1368227) (lf 15033172035) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 131955086458956) (lf 1630403) (lf 1630403)) (node (lf 1827019) (lf 1130531060959739942) (lf 1827019) (lf 1827019)) (node (lf 66528440295513) (lf 7674728322658879438870) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 8560262135479863541828) (lf 2617368583)) (node (lf 3154468903) (lf 819754099167117364) (lf 3154468903) (lf 3154468903)) (node (lf 7969930299079227113608) (lf 1135024765384966188) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 14496522328) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105863866925062) (lf 3408207) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 65424767508531) (lf 138553499082848) (lf 65424767508531) (lf 65424767508531)) (node (lf 132506252353741) (lf 1135043459901489238) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438324303) (lf 7969876220142187741192) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 118209782145159) (lf 3408255) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 16912859182) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804250415255) (lf 16845488142) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641205941) (lf 8560027918612425900046) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15369281669) (lf 17047249022) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 139652204838996) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353229) (lf 1071957876786708536) (lf 16980353229) (lf 16980353229)) (node (lf 136905641238745) (lf 7969741127546529169444) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 548883) (lf 1139548161054572732) (lf 972867686713983012) (lf 548883)) (node (lf 127005875364007) (lf 878297595452440606) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 783712102304301084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101305049) (lf 1130537660042870852) (lf 15101305049) (lf 15101305049))) (node (node (lf 1188989884648439812) (lf 3227943) (lf 130855172161606) (lf 1188989884648439812)) (node (lf 167133284139054) (lf 1144021519950659638) (lf 167133284139054) (lf 167133284139054)) (node (lf 12249124497688531386380) (lf 9150404814656219037748) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577781959) (lf 1130538762775740532) (lf 16577781959) (lf 16577781959))) (node (node (lf 1712265) (lf 3473755) (lf 1712265) (lf 1712265)) (node (lf 9076626847213796245654) (lf 131951865233436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 16845438984) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 1044909887589253128) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121506572181645) (lf 12080930868) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 123157516910646) (lf 4362592287) (lf 4362592287)) (node (lf 66526963769429) (lf 1130511268676403222) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826975162423) (lf 738671709997269012) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 1044926380263669798) (lf 7158066364012550996100)) (node (lf 127555698196616) (lf 864785697394393132) (lf 127555698196616) (lf 127555698196616)) (node (lf 57730333745221) (lf 900806792127774750) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990885) (lf 1130534361642156102) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 3211577) (lf 1044953868054364248) (lf 42333143932939)) (node (lf 64325255864357) (lf 954873085252239432) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523106831) (lf 9150666024534118629430) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638257865) (lf 7674512142180183867400) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182981059645083369476) (lf 3211625) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136902151184567) (lf 136350046027806) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311307415701) (lf 1044920335097200652) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175136976) (lf 8560027917512914272268) (lf 16175136976) (lf 16175136976))) (node (node (lf 1581215) (lf 13691805772) (lf 1581215) (lf 1581215)) (node (lf 17114325167) (lf 13422411848) (lf 17114325167) (lf 17114325167)) (node (lf 1117015867454570708) (lf 90170356236324) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140204310323383) (lf 9932996628) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 135252279214136) (lf 11074117765)) (node (lf 7315234853) (lf 138551552737324) (lf 7315234853) (lf 7315234853)) (node (lf 119310502125705) (lf 7379562415175108132908) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258181) (lf 1130538760359821392) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758734477) (lf 3293509) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025301) (lf 139651063988302) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 9150548940839411433544) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722712109) (lf 7674593206973476683784) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 30238650327047) (lf 3211639) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548443) (lf 139649520484396) (lf 1548443) (lf 1548443)) (node (lf 65426781003847) (lf 891797947900542990) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434528969722038816768052) (lf 127552744914956) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29140078338053) (lf 16107044931) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 14227767374) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 114359276273686) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4765048839) (lf 3490077) (lf 127556503011396) (lf 4765048839)) (node (lf 4228243471) (lf 954862082686738484) (lf 4228243471) (lf 4228243471)) (node (lf 8560262142083443753096) (lf 1135043457082916908) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986815079) (lf 1071984265065775208) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222795) (lf 3211601) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 1144046259834699888) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101206729) (lf 698134917183275016) (lf 15101206729) (lf 15101206729)) (node (lf 69826438291503) (lf 107761266884616) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 963870385950048390) (lf 3539327) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 109963242962996) (lf 4362575901) (lf 4362575901)) (node (lf 135804653068439) (lf 1130504671472320532) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664330421) (lf 9076536752677232869390) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125906229436549) (lf 878297595318222876) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 16913186902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321431) (lf 12349300792) (lf 15101321431) (lf 15101321431)) (node (lf 1121531563521933528) (lf 7305739405685070168100) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1204357) (lf 1720444884832075838) (lf 127554355527716) (lf 1204357)) (node (lf 15637733541) (lf 878307491057238046) (lf 15637733541) (lf 15637733541)) (node (lf 48933166964805) (lf 9371810766343270563868) (lf 48933166964805) (lf 48933166964805)) (node (lf 843877) (lf 13154607172) (lf 843877) (lf 843877))) (node (node (lf 13490004103) (lf 3162411) (lf 972891875969794128) (lf 13490004103)) (node (lf 3691405331) (lf 107215269249088) (lf 3691405331) (lf 3691405331)) (node (lf 121510062301381) (lf 8855337974269622157364) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 6051162634893771505672) (lf 1908841) (lf 1908841))) (node (node (lf 3422740499) (lf 3375457) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558581) (lf 94568603549726) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972254741) (lf 738675560435449868) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211025) (lf 9127690248) (lf 7584211025) (lf 7584211025))) (node (node (lf 1288063580369010710) (lf 12215148598) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8523341879) (lf 139650191573046) (lf 8523341879) (lf 8523341879)) (node (lf 12691900403601495457864) (lf 1130531059885998102) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204444672243) (lf 107762072190996) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 8560172056890246201400) (lf 2483101701)) (node (lf 11745468587) (lf 918828892922937388) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 783720898397323308) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990887) (lf 13288824902) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3506491) (lf 130856380121176) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 138551888470088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028197523471) (lf 9371864829330008408128) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712016101) (lf 6124994647185017716744) (lf 16712016101) (lf 16712016101))) (node (node (lf 99516339626117) (lf 3342697) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622837) (lf 98967589650476) (lf 16711622837) (lf 16711622837)) (node (lf 134704470204565) (lf 1098963530625744908) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 828739304498331660) (lf 16577896691) (lf 16577896691))) (node (node (lf 1843393) (lf 14228414548) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702584) (lf 131954818023496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 680011) (lf 1130504672680280102) (lf 680011) (lf 680011)) (node (lf 9372063017957968363702) (lf 7969732112650693017622) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13221798021) (lf 3211535) (lf 108864805060676) (lf 13221798021)) (node (lf 95119232770189) (lf 900827139535339566) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 8855337969871575646252) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 16846028880) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3227975) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 1080980471888609364) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396644407632502292552) (lf 9372026963314640552008) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1957999) (lf 9076545756577952743432) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044238822162438) (lf 3424633) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564827) (lf 109962840309806) (lf 1564827) (lf 1564827)) (node (lf 12617969311018801217558) (lf 1130522263255973902) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 136905641320629) (lf 6051198666989325418510) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10773348923200854310916) (lf 16644595832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926090784102505085681668) (lf 16643981390) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224371956932425629850) (lf 16845684774) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543862660726840) (lf 127553416003606) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 135253084520516) (lf 13355786375)) (node (lf 131403384938639) (lf 1116991674574110772) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 8855256906177794457646) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 15570526312) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 3391829) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 86871887822876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 747672313188892680) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 891787500258377736) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 237595) (lf 10469531676) (lf 237595) (lf 237595)) (node (lf 12953559221) (lf 117659824472116) (lf 12953559221) (lf 12953559221)) (node (lf 9076798002144061571222) (lf 1130512368053829652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298276040563618382004) (lf 107761669537806) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10846928735012479320070) (lf 900827138327379996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 16913268832) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 936856485035114564) (lf 14967038111) (lf 14967038111)) (node (lf 1121531562716496056) (lf 101166076067876) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1204359) (lf 1148555360443678910) (lf 7674728331454972461094) (lf 1204359)) (node (lf 12416491657) (lf 138551552622622) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874311) (lf 7895981169550786134046) (lf 57729796874311) (lf 57729796874311)) (node (lf 876647) (lf 936857582399258694) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3309873) (lf 127557308317776) (lf 1138699)) (node (lf 16308936883) (lf 1080969474624847936) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 1144052855897833524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282196226605860044900) (lf 6124958618387998687240) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 12013723795) (lf 3490145) (lf 12013723795) (lf 12013723795)) (node (lf 11511308769138242404404) (lf 105563719991326) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 12544182333624451366932) (lf 882790748511567884) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7584161873) (lf 135249057988616) (lf 7584161873) (lf 7584161873))) (node (node (lf 14966579351) (lf 12886237248) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 116561118134336) (lf 12953575607) (lf 12953575607)) (node (lf 123709622509769) (lf 1130538756467507222) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204444672215) (lf 7969930269934786052116) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 8781541992974418231352) (lf 4630618117)) (node (lf 15772016811) (lf 107213927071788) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 7896017206044386557996) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 1044949473161969744) (lf 1925315) (lf 1925315))) (node (node (lf 11610988683) (lf 3408193) (lf 130857453863016) (lf 11610988683)) (node (lf 134702591025331) (lf 1008918479804039244) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322920480632667160590) (lf 9150666030031676768320) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175145161) (lf 82472499068936) (lf 16175145161) (lf 16175145161))) (node (node (lf 810733704834072708) (lf 3309933) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1007677) (lf 112161729380396) (lf 1007677) (lf 1007677)) (node (lf 9002984002601856041108) (lf 16845471756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 891789699281633292) (lf 2007157) (lf 2007157))) (node (node (lf 319523) (lf 14362001475) (lf 319523) (lf 319523)) (node (lf 581699) (lf 13690847308) (lf 581699) (lf 581699)) (node (lf 1810635) (lf 936839992360697894) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 7674593214670058078230) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1543577607) (lf 3162391) (lf 8781587035567761784900) (lf 1543577607)) (node (lf 103365704237196) (lf 1080959579020197934) (lf 103365704237196) (lf 103365704237196)) (node (lf 128107668971721) (lf 1080958476085739564) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443580645) (lf 1130537661385048152) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789794823) (lf 3375437) (lf 43432789794823) (lf 43432789794823)) (node (lf 9002857884217955877012) (lf 1117010368419266646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716473473078755400) (lf 138552827101262) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856897103) (lf 8560117987306438590472) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 117659421818926) (lf 2056371) (lf 2056371)) (node (lf 135804250415315) (lf 1071941932995690510) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028069) (lf 6789140487533087719438) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11611185285) (lf 2064579) (lf 11611185285) (lf 11611185285)) (node (lf 117111747322053) (lf 123159530176596) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304989) (lf 1130517868027969592) (lf 15101304989) (lf 15101304989)) (node (lf 136905775554745) (lf 134150485868566) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 8781587036667273412678) (lf 11208417415)) (node (lf 1071961176664260750) (lf 900819991971561526) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551710789) (lf 8265042160611307880494) (lf 59928551710789) (lf 59928551710789)) (node (lf 6912794663) (lf 134150821412972) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171597) (lf 3408215) (lf 1171597) (lf 1171597)) (node (lf 135802102669479) (lf 100066027552796) (lf 135802102669479) (lf 135802102669479)) (node (lf 102158438002440724053245970) (lf 936833943771676680) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203773452463) (lf 8560226073697495678984) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269907) (lf 13087522846) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 16912908340) (lf 12685058205) (lf 12685058205)) (node (lf 1777753) (lf 1130534358286712852) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 972855592086077454) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120685952352403462) (lf 963877533110681628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 139654083887216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 193520556769360) (lf 1130522266879852612) (lf 193520556769360) (lf 193520556769360)) (node (lf 2072827) (lf 7969885242734605287460) (lf 2072827) (lf 2072827)))))))
set_option maxRecDepth 524288 in
private def p36625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a42eb4533878e1a0c22685328f2f1e5c323525580c648e24aac8bb12a9249e4af89270c5125364ae894ca393000c0ab4093837e0184048c67d2391000604880010125494e22186c2a4a30ef401c83daa49f1514171816ea4830f14920524d905221d2925c23f06cd492618d8b90a36f46dc46552478072488a922c1bf0cfa0bc40fe524180aa4902921c1bf0cfe07f2920c45907e148fe13581faa47b099407d523b831a01348c75239877e19ec2a48400926f24dc44a523785d21f3c1589191241948d600980230cca14b41f85233922a224a918c5c7093948be32586a2a45b1a243df922b8c7a1c2a914c6a3244f4674496522584da07ea911c3bd0cb214541ed51a38f6e1bf4323457b878e11148d145798af217142bd4873810621ca910c5010aed487e28b83daa43b199429691a4a1c30f14870521b85e2483249bc8bb126e1a7a90cc54b1765485e33d8553080148568f48063242724d4908c08f241f245442543118d1e01dc207430f861e0d4c188520d837e4802905c1bf04d607ec0729209911e21664a88858a40f15942075205802e004c0b45203802605aa900c67300d607f28ffc7370fbe1eea204c3c7081147f60df811505d207f48fdc15723f322448fbc94110c547d603e840ca3e71e7c3d0816c85c3078c09e82dd85c20d2c16e51f18ac610228f7c36b06da310a0b8c5c10b760eac410416d82e2007c0b651ed8f4245a23bec119027d1dde3be862f0eed47ae1a88349104547a633886a2a3cf19a40f8452b8a56175a8f2c7370ee9478e39b91e18cca1dd28efc3a70611477608c816aa3b722ec49b51d98ce219cc81141d7837a00f412a81d6a3af04640a247bd8e6e1de23dcc7b90c6e1ef28eac1c704231a4410851d3874244ea45cc96f068e231c45c48ab92b222aa8e8c78b0f0a2e5a8e7c7b70f6a0c1c2ba45038a061cf28e6c92f128f257c4a351cb839208e401751c985d607f28e3c0210c8d471633f83ff877e0ffa8e1c3bf00de10028e0c06100de3be28dfc885129325044a451bd838e1a3432351bb8e12210a8dcc08d110322048dbc95f108946d6498889d92a222728d9c6a103f646c6384892c91e7245447951af92ba22628d6d19d11d946ae04691a991a6469e4ae884291f3256447c51a5878a116c8d1c04b07e1468632388030e72175a8cfc4590d85076e0de911903b5255e1b783b6907320e44ab43d9877a0f628cec95d11a5466e0de81d6a3331a043615197877a193c21583d8a32b214444151938c9e10bc35151918642222c4ae88ac90171dbc405518f823205028c6c4730919462e2fc83b1104546262f083df093d461e40085f50f6220828c2c1790732038c0cc51838ed61d6432351818ff61e14409517f923e2484461517d8ffe178c3b0880ea2f720041d28822a2f31564406c90110ed05262f3880c8287050c00b8148905b01541f6482b802220b44154411810210428bbc8010f2e20842e2873ca2eb181440b917392c6245a208c3c70ae21a3c2085171875e20928b7c66107d545b638a866d0d4945ae32881d6a2930f1c8a451698756207a299c563081d14a629485330bad459e2f084a2a2cb1da43fa516385360c2a8b0c0550289457e8a788aea2bb2574496515b823205ba412c801104922c64a088b088170f1c2055159878a071402b802ea2af14042eb51558886452a42dc95f10b5357e6b08d5f0bad454e8a7892ea2a319a402b83ee919f2454467514f92be2202205c565088e102a8a6c44922971a148a051498aca111c207411b82360d9a444c05305aa051241bc837111102a60c080a8920f25044835147878e102a8a0c3c7081921ce1e39140827304e443951458dae09fa25dc4bb21bf20ec43c4841908221ca475d0df11d5450e40082110d1a1a4441251418d26103289fc1c7042144f608c816891cb239409cc965122d04ce09c8133005d44ee11b827ea273178429d51378d1e44d61e38410a2670f1c3498410a263071c3498210a25f176c270849ea25b14042a0512b919a21464a88850a2532594472485d9282217249ec9511279449e2ee91258702448e3ff880ca243257c465400b8016000432a86d507b224f44a888cca23f245c47ec96511f944764148918907720ec47548419082245c30249039242240a480c8391201446e1bd83b8a233233c48a8886a22f179c252511586f243e2889c8a512b221aa888c23721e5207e400881ea21f232c4af892ea21b1a24380510b846e09ea884c6830d85441e31587b6a20b18dc31e8700a20718ac3168700a20302ac87c50ff8d121eda4a1c83b128543f6189835b050543ee0e481cb06cd43e611b825ea1ef222c4ae88c8a1eb11e42eb50e38ffe0e1440748978716438a434c8bf1053258443442359052225c11a50f383ba0df412c48a392c2228a878c3c90796175a877c58509f21482876c4f90ab143ae14d90e9846e0df41b3418782ee061a873c4f70bad43963c590e385260bda870c66507e1231643f870992ba222a383c7070c6a1c2241fc83f1189249641489250c51437e4a2896aa1bb140429e50d78ff6435a86dc8bd21b3259443950d782f21b841ce8817033243564b6887b924221ea4b1c96512c5434e1be825aa1a3258c4b288bc907b20f443750cf899a1812866c17706de061a865c179071e065a864c4770939431e36683610bad) (ReplayFast.packedGroup 6 0x40328e6c247055620c280acf631e5602847f2826b00ce485c073811910b205bc44782e303ed3e2e03991471f1640245d78ffb895e3dc27c6c485232d3e2e0399147062a08a47fd8f8d099613247c5841f095e3d9a7c5cfff062a40047c5842b1ff2487416e90050f9e0ac480a830702da06c45bc5015a002401432690070fe219bc39991cd0b613fee7ff91dd127206c42d685b30a621fc27c6c31500e6451c7ff9281083e10547c68ffb243a0b749379014a50301cc8a38fff062a40047c5842b1ff2487416e900524df0ac45b951cd8d3e143c8e6526ba55a3d947f391cf8cfe09ac7b4d1cf23893c8633886a5125a24c48ce88f107fe13640348f21090e3da292dc64d0f9e1a9a90fc6b70fc21f9c39e8646a42f3d8c7f28f8b1e5606fc135806700760284073885710b2223c0fb81fb05c6188c0b78113105547368e6874ea42b08a48c68ffe817b02f4017520ba56619fc13591cea33f44143da5199a2064662806c0e7241207ea7ffd19f1ffe107c80651cf91b622540fd51b38e3e40028d1c19305c605b28cfc435083a40028c6c693081d45ae342840ea2871a248d150c78d22473a4b2c06724152586213921492bf19cc8d9495d8c964a2a4acc6732545254e030928092a3071c8a14945900a431a4a0c3c5254124e603f921e9257108c94b492985d649aa490c71124b5247e030923e8c3b01ac30e4915877e485a489c06f24dd24460de916a90171ffc405490f898a4632463c661233d06660bc819883ab06f40ea41d3837a074a0ecc1bd03b106260bb8188831705dc0c5418582ee06121eac3bd07a90f5e1de83d687bb0ef41ee4897862e225a0cdc1790335065e0bc8196832b05e40ca41ff837e07fa0fbc1bf03ed10061df840083f706fc0fd41f9837e07e240cc7fb103120563fd881490271fec4094403877e100a40bc7fb102d21f6463887c90e3231c43848b5924222d245dc921123d20d645d8834909b22ec4264833922a20ca46cc91511b1214e48a885291c7251447148a592b22292363c9610d8d22864b088a09063258441848e192c2238245bc965116d229e4b288a6921b25044a948f192a223c214cc95f0531213e4af884e904f257441346c792721b1a314c92b0c51242e49486288b73244c2dc48f5921e16e245bc90b0b7122d648885b8914324342dc44ff91ea13fa1a3c8b7068d20c645a83468533228414c401190620042417c82f0021209e4138010906720cc0084835906a0042959c67f00de12bc1ff52b18d161022939c06924e5490e037924286230f1c1885255884a49528fac3c723e9479e0e291e68a07200c28141d78cae075a8e2c06f238947ae2f891ea82931ffc0a4482d878a20b2205c081081545be1e2916ea29302048a4412382fe048a39ec8030e7909060e48240903b200440e482190022082411c801104511ee1e4847a832305ec0c841f1838a07c21f6c3c507d90fce1e283f28d9b201436648098ffe2022403c7ff100d103e1e3840e854f072c153450d879614320d3c17d034d203e3ff880e87df0f141f743eb878a0faa943c68f250d461e1d59186a31720048c55131810644c28a8c3c522a14abe2f390e2a55b01a40378f5ca54312641f7522986b60d5418543fd8ce20efc91483fca4031c34380495581ca49fc4644263885e25520fec673037e4a840fe425d84ba0d3413151f980d606fc92c91f924014aae3479140a55301dc8a052a780ee493e3459140a2bb113c1e385630621222e338888b22ba47a2875c3a721d521be4378347124222da90fc119243d234e1548144912b22ec44a488b837e0efc44588d303fa493c200521f860e05ba432c7330aa60bc443251b3837e09b438a91b292ab010c8c9910f243d21960ab879512aa2192952c3f716e54a8e3e48091254346c4351529fa44e1a8294ec46f228147c634791f0a537147448c88f792c223da90fc3bd0c9e487a949c039011d14d61df92928a5714d429543db877a0f6a93cc7eb24f14a660df81fca4c306fc3399260842301fc0e3830704214a5e32687cd23d14a5601a808ea527152c2005225837e4892948c07d22694a3e327866d0e2a1a828d3c07902dd21568d38854a267020c89951db909a476c350528da3b62132945c71b0d414a268dd8088a4af15b492b484b8112094c425828d122a227a903c081240d4a1e1e380810ae2103a8fec06b23f94a162f0853ca4d7018433e87c524d54a0e2c68be29277257c49d528185d64644048527f92ba215292dc2530caa122492d51fb80c604548fd527da35e0a3293dc02501f547ee178855323f6490a147c1bf051d49e629685b091671984459494b912a1d3c45d894aa4ef06740b5524184a6122405d48b38a5e4902431c96511660d1a424c86312822122929c68524a548fe0df923ea4eb1cdc3da52738cee12dc1ff52718c7a1c12937c2e9248510361e3868508a21032936d20901cd49ae04887330a871e544aa88948a7f14fc2de8542a4bb01bc92e43f1878a0fc2934c0e710b2235a933c62d0e0949962e685c70ae5498e2448253167d0a3e0fd828f235f46bc445485f92ba217a30ec61d0c2e498617481fca4bf159c180816ca4bb48e49198091837e024292dc6c50da9496608a8156a40f1a141e3844d240d48ce91988d89197232c4af8845011d126e24d84950bad494e3309252a4af)) (q (ReplayFast.packedGroup 6 0x482a0a3c04d028e05ec0c785d6a60704648ac53018cfe07ea97fd1b9254549ee96b86a4a39f01ec8e7417385c609940ce807924f605ca93bc07924ed047608e813ea5fb1c7c35052fb876217e441052f98be2208297bc07d249d4bd60ce81729e43146c79052f38cd2114c4a052718c6e49c228bc0350862145a96dc66925b54bc62b29134a5df196c15992ee91a7197446952ef83b24b3e9678886a5db2f542628bf2a5d701441f6482f888220ba974c65125454b9e334805707e54b9644e828ca5c719c421380370ca24b52970c63d0c5a1de2936c6510cda1c5493692a2a5bf00cc02e808ca5bb1594220918ca5b7015c1f8520da41a076296cc43f12814b5e49a920f00014b5690986a0a53f19b438984ad253d4b4e3308455128143f602a90fc928301444a052b78cc24ada912c67924494b464218088a2ab020c8aa52c9855e4b22967d20f01114b36040914aa59719741ec44498d0a1122964c65b03b14afe23b86cca5770a6c186515fa2be0c82906d20d025d4ae604691bb03f5112622491f4a56f110c1f752b58e3e107c35052ad8a8a184c2d9529fa53e0ffa952c47d09e94a8e01e824d23350c964588324a54301ac1749298a52f159480a5153808a10640ec915323d14a0614d83a7061946d614691b50d4949e62dd8576a4eb18ac8a0526f819e1282936d14f125e1a82935c4af254549a6037867f2449145e28b83daa4c3019c1358673051d497e32e919b22320f6a206c0770819485603b914aa41b2174442520b8a6205128eec0250289234e02283db03b2143c46944a780c24a52250c4a10b7e129a7b4c67f00de09b42568f68a39f09dc346913ea33f142c39d81228a6b01b429a512b922e180a800c39f0771136601f848509b13f8e2a788ef8c06228448c44d989b223bc4769121233a3f8a128c09d04a13ffe034927304e249a27fcc29b05ad3fbe11f864681d7443c35240e981d6001c0744feb8f0a2f427f4cbfb0b122faa7f3c689233d3f963b485389f731954050803f04a602ec89583d89f6b064c7d9c5fd03713e3629c81449edf0eac1b34f6da20a1efa7b5c5dd100d3d9e41490cc9ecb01cc8ee4f63a1a2205a7b0c68b22693d7e03592609ebb019c9054f5985da15345c649658bb61272188c64f0fa207f2128cf710622094403a918d201625948044f57826a048a797c64d0f9e1a8a796c03f1f1909467b88311201625941284f218cb20f6a128c251200e4022128c2511ee120be29783f084a340541888251201620bc2578ff8905f20bc032822902123cb45d980650aa6152c9358f211fd23fac33887e50e3e0ffc2d988d70bfa4afa790d29702a63c82796d0011fca3cac33980a11ec920be7da84af1f650c46805882f06223d7403a918d043a4ae2188c251105e3d648058f2d0622401c7b088b31eae48747b68f630cfe08947af82dd05624a948fe4311a5723d9c95a807706224aec339921d1ede3dac7b682f10f861c4c3268937241920be797821d1e5e01d48c6900b2012107c80b40e7905e039a7dbc04b0cc20fba797cfed1e5e08947fb900b202a402425782511f7601941749009021249ba797d01520163edc7f3900b04a23ee403281091e5e02847b284af20113f9e339867f20013ede7f2841f1fd13cbe797841f1e553d96135900c9e5b402c7db8f2d25023d94803841d1ec53ede03a918d043a3ffa796d00b1e5a40541128ffe9e5b402c12891cf1f6e3fbc03281091e5a0284804841d095e3f9c135926d1225473e03b916b24293ece7d98067239e3ed290bc6830fb649d2417c859105d46ce29d91a38b9a127a353c8f111991a9635386170d491a76496869ca1fb14dc870501580ee451a803c07722d53cb6795841d1e593fc62fc81a69fdf3fbc20e8ff09f6f3edc20e8fb4a00711e40544dab9b5236ac2eb4fb99f72107c7da4ffb874e43f27f9c83311253f8e1ec861707fd3e2e12990029ec33d8c20a8f609e4301a495988d710b209ac075425180e6402c7c5914704a208741128fe31ebe3fbc33f806704d612bc80a425180e6451c7c5900b1fe6042412882191ebe3fbc4b2c4af175d09460a58f211ff640047b18fe523663cac339806704d64b0c050828f111e25941c7889d032e0a3486c8251117a0eda7fcd0011ec63f948d9867325861c2449686a10c96400a7f9c073228e3e2c8058fff25723fcc10c8109242e132c25790011fca3cac21592c30ce602847fc870912ca49e44968193200a497c32692b7200d40560fd888f10b2039c05081091e513c8680a92a11e42468c2fe87c10b6649aa8d1d2a1258e3c868d18f670e3e3c828d1d2ad2346473c7908fe8a58f16245d95217a572405420f92ad1fd2485c79752a1a58e3d9c7b18f5d0e3e4a848e252c7a34613744768709233a4b1c80091c51fd14b1e9618fe5255a4b1633883fea587019c13592c18ce607ea8d1d1b30e3e3fa433f920923464a5a95fc8f109b94af632786a0a5771a2c2074ff39fe6107c7f752b99ece107c7b152b78f861a7a95acf6708563d82951c6710e3e0ffc950d1ad09b94a067b284351ecd4826033826b03f648240754f8ba0164a047c55297a38a4a2e9199242a50301cc8a390091ff601cc8a3821d20124ab47b88109043a4a02937c26b24de490a940cfed0cfe09ac0fd926f911e216407380a11e65485e13580a10cfe) (q (ReplayFast.packedGroup 6 0x357a51bc18102fa03ea22acd191a22345c135824f279505d60ba834f06c2097c9ea85d502fe170c0c08455049e094c68b81c522b200bc2528d1f078e348c51b86d11a4e1c7420a8ac1155228ee04e86bf08d128de12983c71a4606040bf824f1a2e456468f8d19146e01bc33f810519de00e420d8456946f34641b0834f06ae170c13c8d1104d6448c5314457830205f407d8265257111561a7836104be4f540ba84550b861754252845713d628ce08386d094130e3c1db49eb82fe060451b8a39005d1b4636884870906347a368cd27091237da22bc36102fe0d5c0c0817d04f24f2c240802f1476282422b8a36890305f451f8a391416115e0718d4b0912344222ac175069e0d8412f93d50baa05fc2e18181078a4564017863b1476115c22a84a3146e35f404e841302f627ac320863b0c8a05fc0c093c1148e1b442638d2719fe402c70e80b327a5115e1a7836104be06040bf83c5005e18cc9ea85d50b860fbc251818102fe0f14017817d141228ec8ac835708ae08ac08293b72796038c6b244578c8218ec1b083570e461c14083827882eb0d3c1b0825f27aa17540bf85cb06ae170c0c08d311b9205d401781c50c6618ec3208daf049a33b47028d7d1c5228ec22b83ef1466128c1fb8481148622348a792e91cd61c8c36187010f3e208222bc1c5069e0d8412f85d50b8639fc51b84a308ab115422b822a9cff190431d8645038a05fc0c0809d04564f0422a8a47098e39126bed141088a110c1154ced869e0d8412f8dc9038a36bc698824d0c7617542e183cd200e129443f8a370e12121472284811c5245048a6809d045512060c0817d0cfe01bc2404175869e0d8412f93d51b9234c436b818102fa0f141e38e051c5200fc33f806f02ea36bc126865d233633b443f41759b920f1c714806f0cfe0f14702803f0c6206040be81f102ea39ac1118d03083602344218ced8e12120691f81fb247a35720bacdc9078e38a4037867f078a381401f8ced06c205d40bd83570832193c6be8e7f119e23641ed83d91e5a0ffc200848109f2228447384bd01ae09ac13c89ef016e289273fc67f112624d496192b51aba04147224d7d878a38141e38e2908321a5c6e4806f007e340c11682cb059a02346be8e7f108a448479053d582fe06040e3802f27aa3a0a9edc3c51c0a197401f83c71c520874681841b27a54f661e38e29078a381420c8911146a221c04e920f1a064f5e031808ca7ab170c2ea83c5094a4f442e185d5078a12941278a391a7a0f142448e16a7a7018c97f53d1878e0f149e88253147212242438df71b4e37cc10a821719f23804213871b146a13c452453d19a3e348c68b8655042a085c6778d2f007210cc031871b279f19c496a53cd9a6634c4325834f06c2097c0bf83570302346413d826d2796093c68b81c522b200bc68f83c71a4601bc20c895ea79705fc0c08a25144600ba9e4c24f1a2d48460c0817f22b2347c33681c7278e00bc1e38d23083208543508cef126a00e40319210a78f06040bf91591a3e01246778433278b4b5c350480b8bc60e0440553c3816e06229e0c6bf0456071401781e70c8d4efe26280b703124c2c9b142f387160bcc1db93bd915623029ddc80527731b242eb53b78392071c13c53b589c60f8c23753b382ba058c01753b189c6179c280859b07be101429c90c923054ebe3fd817711414eb6280859b0a754eae11e827ea7530f141e4849ca74f1d6c3b68646a74b4c3c9d1d1730c054e8631b862b0ef14e7e23784670d0a44d29ced11d0c054e6e88e8604880b1aa42028464a73306649cbc1390c054e5682d8eff083641ea9c9c20104f94e461c3880ea6d317ac9b45339869a0d241019338a71f199c0f8538d875e4e2e3cf82818bea208213ec28106aa09f29c4c201061d4e1e37d937ea70b08049c1d22904f54cae33181f0a62b205498a831d26554e062f8937f875e208a9bec50902454dee05b8f52a6f30dec8915377873a205a9bac5f522f522e63fd8787052622e440a4245848a0ad29b9c0d722894dc63d08820a6df1b8c40c536d85260c6415b536b8b1e17fa9b4c38722454d9e37d91eca6cb1af4117536388e6123a9b0c763101d4d7e10691dea6bb20cc485535b87224cd29acc3911029256e2ff88bb12b54d5e1c29122a6ab0e1499f534d818e4d329a9c237075e09fa9a8c39d266d4d3e3718816a69b02fc017534b83ba089a9a4c5c709454d1e2e684a2a68b11cc245534383e60bd29a0c8ab10ed4cfe2ee9122a67b1bec1d7827b00f609fa99dc963102d4ce6079827891f721c447d53378dc2205a99ac78510294cce108822ca663077416c532f8a0215d2996c58f26571d243ea532988e612f2993c07b005d4c96067825ea647437c25e4f6d8d123db2611c39b073a308a990c39d102a4c7e86a8198a63b1a3c20448eb91d612e298dc6f1102d4c6640b88eb09794c5e1ad825aa62b20e44b45313916a25b2988c79110294c3e1cb87871029062e1b880b7025a062a986c0f504fd4c2e471886c9207240c4b653098d1e4aa2983c47b0bad4c1629887769f7b052c3bf830c9d9b080413c4eb98102451a75bcfbd1d7201bc0368eb69d733ef4766806b1d713ef602f806100c63ef28d4c061084a19fc04791a90801401e32e92a288a31144803515fa5920abc8af520b80ba02220c7c119009a) (ReplayFast.packedGroup 6 0x1b4471f80570e36402c9748883110e2274907828d04ca28dc9058d52890312042ea85c30946001c043800b02ea00c41a7836104be06040be81110cda38fc70e92f7082603ec13b8dbf00c219cc22b466d84a6212a240c5d50b86128c003825302ea0d3c1b0825f090219b4425c71d0e5e3162336c06307ea021c0bf81811c7e1c6c97184272016314c8ac84688903018c24386d11c7e015c38d92e32015001e00581750062120432b92a3110e483c42588470cae4a8c443920f110621441298031113e104c044800700ba02ec243866c913f195c9518887241e220c428825325fe4b7c00380bb090e1b446a98e1d08864bda425c48102ea453432b92a3110e483c0188e37108f018c04447318176001c044466d9aa64bdc70e448180161a04129817500620d3c1b0825f0baa05fc2e185d1030212046d9915900a6198c0f18221094a19b459f84890da237646dc872300c2022442187090122384439b87db0ef21b0c22f853a8cdb170c2ea84a5069e203c62d84891bb238346b882b11885145e46583d88903085c6d9445589123ee2005c45504ca05d4005803109021c4428b8cef0096012468f8a431a2e1954146919b229e226a28bc71104a60a3444d893b229e24840eb851700ae012c679451799f201246d344818132341a005c36106ae115413d827f04ca05d4018800b1486120432b919b1106227414687111d15002e1b0835708aa09ec13f8175069e097c2ea817f0b8606048ac84a500a606040bf915904ca00c400585170e2219b44258d1f0836227a336c711030205fc8ac808d108e227414682531a3e195490882171a5d145e1328d331c12094c24481e30402084c10b8c3d1892379c73783190e3610cc8da400b830205fc8ac80070cda000442288472242213c44e800b1a664904704400b80be018c388800b051a094c68f8d131a46195428b869307b234ac8a486d080171c443628d151b1a094c244800a8cdb018c209889f0e6219b4716489f882619b469147318e22094c146889b127624846f9866d8d2647d2240c0310baa172c2e185d1148636c43888a29051a227c90780010112104c0318a6088ab05d41a7836104be1204521893f0e2228fc3988cf308aa28cc6d24455890228fc398845519e60d3c1b0825f02ea24fc3888a43006206040be8a29227e19b46048847113a27ac4a24c09948600c42ea85cb0b86174490580891a86018c6d584490946402c2438b3e8cdb00c43888cf3145208bc6d682fd1b0e017c044866d0c961c442ea85cb0b861744423920f113a24d44f586a11a86104c2138a61a3ea36aa514c66b0d261a1c6d48dad00c6192c21392d4928b03ec6a1473188aa0d3c1b0825f02ea120449f8a430e22075c441889d13d606040be80fb1ac9115651f834f06c2097c0ba8481127e290c2e185cb0baa17444a280311a2e33bc32b919b10fe1c2422a8d190ddf018491244558d8a1c4468b86570062466c441893d0daa453c4978887241e21fc42f81bd0032006c1a7835d14c234bc343821b227e346c3778d1f0da20ef422a89250e62191c32f86b51a6e0b641578c4088ab19dc691844908a91bbe68d8d17037a006400d834f06ba01543308d1305ae191c1568731145230cc49286750dde34e43d58c4494c319b435084130866109c21d8d1f1a4634ac02a92dd231a44c46898d150a8a0b8c52cc05f24b128fe04c817493d709c4146493f948636c4699803103ae221c907893f0096341c2ea85cb0b8617440c0817d241603ec6af493f9a6617542e184a51c12122459f4481869e0d8412f85d502fe170c0c09159094a120470492631a6512062e185d5030205fc8ac84a502ea0d3c1b0825f0e22014c024818102fe456401881e30902094c49f8cf913d636e4519c26d0cf2018414691af03f527ae0c0817f22b2084c10b8e010cda27ac4f7d2d712b927ae1ab835d0826109c21c843b1be637dc6fe9131231a1a4c8a48563061924fe129817b091219544908c35181230f449f826d119e0f641ee812d1ad633c410b84331af512063888049030205fc8ac80311a3e33bc32a84811a32085c697866d278d12060c0817d04da19e403081fb1126483c07d8455a41634420bac34f06c2097c2ea817f06ae170c0c0817508aa07140e69159005e12941e3848113d6094c9e88d331a3e348c68c93cd04f61c441368d2f14c2088c35f8cef0836295a4f5c3c70b861754252836102f60d5c6988e7b1c0a38a44f5827b1b9209b452c80b713dd27ae33b803f042a085c6818e6b0836018c0468715251a4af2240c34f06c2097c22a818102fe170c2ea9159094a05d41ab89eb090234c473d8e05090a391451993cb020e09fa519c271020e3572240c34f06c2097c2e185d5030205fc22a9159094a071401781cd02ea0d5c9e8827b090111560ba834f06c2097c0bf83570302115452189eb19da09fc13d81c7005e0f145198a4302f627b46988daf016628fa676ca4302fe06049e58ced090239ec6d7826d007a37240e3802f147f4f649ed8e6a89034f2c0c0817d01f605fc0c08a3f038e00bc1e2848099db4f2c0c0817d1a6609c407d8d109487290c9e48d3088ab05d41a7836104be17540bf83570b86060425283c5005e071c13d8a37147e4f2c52184551a61290e12682531b5d28fe51f827104d6373251fc5d50b96170c2e88d4504da)))) (q (q (ReplayFast.packedGroup 6 0x4fe698d8bd2a7bf0a6c9ef90eb10064fe26e2c37d1b894b8e2fc83b125c54ff63d88824a7f71d8c7f84c0b86de0db4605536f8f0e4dba9fcc29b21d60e9c40287a4a7ef1a243df53f583ba09729f9c6ff22e14f0637f86fd27814fc63b381e505b936b68c586f31b594f4634d87d8a5c74f4497192caa4fb49f44b753ef9cd64fb686a81969f7b39ac7de8196a7d716f42e684a4a7d31af439353e783964f1a9b9d37726e606629f2c5bb26914f8e1a982d6a7c3201411d8366a7bf0df40f5876705b14efe714927c81a7034c9df53dd82fe0a748744137a0523f3c1749044826304c409b802ea7b70eac14d86bb279247b43d093c3230e1bcc37b92fb06160c346a191bd005a05aa9eccbf506362e3a9ebc3df09414f5686d8198a7a713e46f353d18422254403d8daaa4cf18ac93352e3a39e254403f81a687c30f8497153cf86b60d341b08feea79b0d6c1a682d8a7970a7c39e53c9853e1d5c8bb53c7853a00ba9e1c7670fe14f061be90e921f60a7c32353bf8bd2064294fc7af253d4ede10180f904f94e4623b847904813fbe87d8fef06cd4d3e0ee822aa6631aec3965327853e0d9a0cdc15303354c5e317862b0f754c461b390fb0476191a968c37d25a14c060f5825ca5df00940b752e58e72191a971c46f08ca01dc89a52df87be1272053c0a704814b7697d8d2f23154b560f4825ca5a3096c15ec2bd06cd4b2e2fc83b110494b1e09d8190a5830df42f480d303220b2c12e52b58dfe191a94fc7ab0c8d48fe2d4923ea4fb20fc1db526b871e0662931c38301a6097a92fc6fd257d49661d483669b9307746e482d6a48f054c0cb524186fa07746e482dea47f0f7c29f47a58c8e1e94107830aa47b0b0413047a58f361e94323521986fa07ac90ac23704b5484637a86f90c8d483602092ee89b3105426c51758ff645d26d2c0411b4935ee33f8d7a9ab3107c6ac4d1580ce345268fc0611a3d341e3398d06a3e30dd49df51e7884a4f5a8a9c65d22a5477e33892b4862310bc1884a438ed2290a8edc39b269d38962f28e249ad719346b54d5d8cb6357268dc0631a35471e2629362890300d424051b986fa4cc2253c43b094d46d6022925ea35f164c96347fd80ce48fa27fc3c309fd1b1e3fe86c68533070c14c4235838208d28d4c375278546361cb93109b9b0e046e65179808a4b2a876c06f2601403621892469e43010c790482f80aa20ba7ffc3c723e1245603689149fe317ac9c84fb788ba3eda7dcc08323193b3602b91e69d174d448b990ce9cff134c3024e7b876e21a49e14a43853604ec5214e6f84e24dda735c39d1029391610091de9c7f17c41d588209c5b176c27386149c5343644b1819705da2052712c13b0ed214f270ed397219538461be817b019643ac2e081909c1b1bec8c54e09a2f2065a702c7fb0c0a45d448b86d721b2474c06b81989c03180c6fed173102937de2c090ec9be70e9c7664de788e616e26ecd17f0c0937363b188089b930d6c1a58dc583ba096a6dfc27b04fe028c9934db986fa4c5c9984db186aa0d2412f4daf875e1bec40f454f8a9e22823cbc79d0f2d36b61d885f92316208437b87969b570ec47f84da7806e19444b04da58a320acc0974d8d80c24b02469d121229e234a6c3c45d242935f6039915a9af714d491992a09ae31a2c3804d6b8cde1f0c3514d5d856607626acc06f253d354e00991409a9f48d48a04d4b8e021e7c98e4d378cba011469b4d45808a19748cd4d438046471a69cc20304f134de1ec9119233534ce32783d89a6319fc48f4d278142349a697c6890e0934ae32d82b32419349e1358d1325a1348e2ba92189a3f09ac174920b237607da519c66514652316462919a9a37106c1ff4d198cba011468bd1b923353456139867909624032689c1bf24fe1c240fd81f701ca188c0a688269a231a9c1ec4d078c961a82681c07b01f50d5e1ab882299ff436c1db4cf9883e49aa679c033109533c6136927d244933be38a8ab298b3011432e8c59200d33b62bb901498b712dc52d4c59a2320f62624d2e925ca220a622c24d2015310e0bf8181078a012c0174c418066022a61ed1b707ad30d63a9873c9867018494492249467114c5194c09a2fe433a530d1950175290e19582da947f28d4548828b156528de4228088946714b41f54a2980c64b8a4f5c06f12bd251625b8ffe927f018c20049218cde1f1c351489fa3562452368c1e904b119b61758a668bab15248d44007800e3a0a2e8c447249d120602f808882eb028405d4007869e0d8412f8175000e342c69e85d50b86012c252810f0096094c3688b3e88af2344005c84d0001001e69e800b02ea00c41a7836104be001c24085d100c619b44258d59146e099413b8dc50cfe07ec22b888d0836453c70081d700ae36b2425c0630e36192c21393ce8cdb018c018866d1096380402b8dad259e075a425c41b08a919b638d864b084e19c48ed92de8ba300c433682531c4a1c6c2e8884511360a341328a372416353a2e8c64b0baa05fc2e585c30ba20604890914f03ae36ac8ac8df3091210cc1ec466d8baa170c3459141082610fc22384a50cda041c1298d4b1ab2122438d84f118b119b602e84551c0219b413592c123764b7a336c05d1c0236e46fe871b0c964b7c97f920f1b4e24d410986a50fa23762240c00704a605d40188481090e) (q (ReplayFast.packedGroup 6 0x140a988c37d262155060e38226aa7f20a48d4553da0f242542138efca9c30eac3d594e098a712246294c0d86de0db460641398272065aa9dd397032d54e6174915ea7ab0e3c9ea55378b1e2c22163d5370b12163c5ee42bd858e0af27b7c80105363dbaa9bcbed0b022f8a03dc07900f650429e3d0fb278e0d9aa9ac8bb0c0954ce31b862b0ee554c6597858f164d54be1c7952d8c0a04e40cc552b87160bd2a94ccff0331549e5cf858f174d54965a585891689548e1c79398a35f46bc5f6858717714bbe00e92eeaa43190c31c87baa6e7258c86c8237074e4dca3b2d493249a491a3aac7550ec9547e32186310ef152d62f194b4848b05dc096824529250c160be8305034d547603f8574aa37178c8c1880ea2271d248895519852653e2a8bc6670ee954561968333054d48a61988201245237ca182c30506cd4fc619b93f0aa270ec49ff938b02dd5436180833a860b0c14a8655118bea208a972d0f125ca175a3afc75f1011543e2fa937eaa1b047c39d82a6aa170a4c17bc39505ed301e0bb8179180d54262f1853881a70e0c06948ab86e622aaa83c37929a1518e1cb9462aa0b17dc9105503874e5262a80c37b29a153fe1499112a9fb0dec8be48a5914a2de215cc36b057153ee15094f6856b228c15a51a18d1e4682656c395073a32b2a7cc23306e220c2915c637245553de1988e44a3bb00548ee54d1873e5342a7ac21d0fed22e606b88b8a7df0e9c100839d1c8a4fbc18554f3870a0522a78c293071652449de82f4a1b7436ca4854ef870a0d9aa76c331061553ae09085d6a9d319943bc511386e6444ca4954e78bc2175c24a8540a9cb0e94a5f54e38696097a15ac12505695386151830aa80308041d39400a9bf08041d3910aa4fb0e4493e450b8a161cf2179c29305e553761d6863b0c821c04a3442f3862e0bcaa6dd0d912c64dca0acc36b299105560ac800902a953661e78524a9af1d8495754d59052524aa69c1c5038e08a2a68c32f0771533e39f8808a22704b488954cd83be034412e54cb8ce64a623c7c39b0f1d53261c894c7863a0edaa62c8bd12c64cd2455c787115552c61df94b0a953179ca5e534389c64c8635f872e92d308a4a54822c914b22945d148b982961dfc36b8ffa91570e5c18c829302f239ac99088b912d2035c11888ab268609e2a61c23103e609e2a60c3a1297f0ce41dc54bd8ebe201a9fec3ab27f952ee1cf832d077118a63a187470c5152e63428646a92f1cfca4b54b786960c32a5ac761100d50fe06b83a9875250faa59c2011ff552c60378ff321d952be360822ca7070e9c100832d295e21ec4b68e6b26ee1dfc36b9382a95f0cb41ce9479032e52b606b814b295737cc1ad8e44914b0c745fa424590ce21ac43188a5048952a6024938ea94f1dfc9a154a58b521fe2a51c127025620d2a50c20d04f10c0e1818278a93f0a841b3549d8546526e3aa8502a93343644b18fbd06b64dcaa4bc1cd056d5256331825ca7af138c9eb5189a8d617348c4549386e604b40c3549187160eda9b9c39d26e5491e1ca9246a91f0e5c99b534190d6229415a42f782a60bdc9a08196a897197c3ba5113a2260ae23b2c7650c8d013e027804d05ad1d46a2588bc8e9b1d4430c874ca91b0e4499b52b58dfa4ad2a45c1611b55522632881d8a90f004c0a054858702203aa41c2db00a60b62a40c047044d51fe3dc904e9c530e5c7148866a8fb0e740cb547b873a38a2a3cc39d033151de1f4813d227151d62f084a50b9a15028bcc41322f151ce9ec8ba2a28b08c48a240c3847a030c80154718dae035c13e546f8c7a18d43dd546d8b361404a35c3df22714d7e0b0935e83df07bc16e527da4fa205aa34c1c9038e09ea98fd377073a4c7aa33c20504f9519636b8812a8c71e4440c524b900a492aa21c3a128855186280859b28b717841ef8538a837258ca0d87fb072a05e486c89630332516c06b8863046209faa2fc16102b600baa2ec5e121b9516e1cb8e6b05de065a993c803264d5166026804f05b9515e1c09360a2af17848ab51078e6e441c3b9490392061552a2ac5090bad249614d83a91249514e0e281cb05b104ee3b485e502754e469c884a29f7b0e7486c89631f794dc61d59370a4b30a6c92c413b82764372a28c96d1031513e114822f00ea44faa26c5e7101d512e4b18e6aa1bb167486e54498bee069aa23c3772845511614d8924a8870ddc1dc54418bc21272a1fc5f702ca069aa1ec68f0f6d50ee41e896ca8731af439754378dee207aa1ac6f3257d50ce2fc90f0a81f1a04a07543190d20edaa17c78b1c1313e4704542d8d521ca2a15c35b0586096aa14c7ff06fa4b4412d85c3059a203a9b7c39326dd0fce1f992e700a20962a13c3a10771509631c863f0e01508e1d283b8a843006c0168140a83f0df4a0ec76d10114fbe3bf814b27dd506e36b9376a8331e1c82754178a0e1e643ab93caa7db0e749f69376a82b10647785401873a5002a09c3330771504614d8308a81f1a0c412540d8d061edaa05c39d231a054c9f6540987364cd2160c2c106cd501e14d87a106155016039816ea80308dc13c910b01ae1b5ca008198a80707ac6dc51d5845e08a403a91d4a80343549bb53c1875e4f029ffc7a125f54fe628a9038a58f0eb4874492582ca0c323c7c96327f11e362f292c68d3b1e343c789250d39) (ReplayFast.packedGroup 6 0x5654108805507e20fbc287847d046a00dc9648883110e21449078847006e3d041268730846b0abc32d8e9b1e2e075c126803d110622148af893d10a2252417181750e9e3a9c31291cf0daa1c4478d42119f6208d414b8eb51d3600ec6ae915f110a08441924297806e56a496442359e1a421c7d38063241908461c588851292217443f865b03e61dfcad48d091a1a3ad474d83b50a323694126874f001a045414b86251d7e0be410888a904ca08d441855a9910e483c442885d23ce3e746d280092419565685c8f1d084a4242619d0251866423a96cd2d92b2a421c2109098ab2b109421b9082a5b33c34783841d1df54ade7659011084a402248fc91f2106415c21490869f630ab41578fb0a36b10c401c902d1a3e3f4a826d0570862421a7c9cf8108623dda7aecf5d1dde3c342148f069ebb3d7421b843120c93d76835842d213137be275872a9a4f349c786841b20d5349e20b84251ddd247e48f906b082a426248fc3f5083a56ca484d5952021225606684a0909b11dc251419d84aa088c808417382e621343f187e1208e1adc209819d1dc210dc212904520824b64224928722aa3ce47ba8fc5203a00cc02e8d26833b361c111821d20823fdc80e841d0cfe411496990491e72075c43f87090ffa04147ba4173909a1f8c3ed904d0fc21adc0b98ee100963edc22e8d8707e241040ce8fc500e6088c10e8ff7203a196c44a811912123ce4951887f0e12467492191c305c61514a0249099b0e410496980fd208a3d747ba48958bc241347c9928521ba3574282816f10fe0b8c3849242833b1f8c42681731dc2361c82087e1208e1f6c826854b044608747fb901d0cb619fc8e188d511b6453c44a92a30ffa3ce407e8f748017002c46d41738fc621343f0904702e63f1448f90410fb6413435b87c10d8206748da800b1211247e3f1884d0fb605cc7e28443123e4adc23e805f0d6e37bc82292d908923ce48248f75006602840458845109e4ace12980ba9bdf1a0c3ed87e30d6e2134221891f256e130495983f11bde37c4ad484952b6a14aaad4c84d0d6e110c3ed87e3123e0fc495b85e12b5156d62b68408ab531adc34184a3263a452c23b87991a854ace48f83f10bc2315e86e8408923f413402a805705ba3e4c7fb82b316dd0676287851907e201547c94173909a1f8c0b9904108864a1a0b9c7e300c606740b9901c833b21343f187db209a1adc36086bd042e3fdc32d803725fe3ce49698051208a0fbc824871d049e033c62b4173909a1f8c0ce88430e1246748e185450cfe1f8c3fe924321da05cc7ba419d80c6067446d92b3208a4b4c48f52b380c64acc7ba80ff123f310479c419d8cfe22540ce891f1ee9067603c8895033a018c94a92431f260b8c89e51b58a96165a426c7e320721f8482387db209a46d4770900d11a2213401c95a90116018c02f90411f8a1b0494353f980c202328dad5a90fc61f6c82690390cb21f8482393f9236a41140848f39090a0f5446888372b69470e33f91c2ab6b088c9518ff6a36b56a43ed87e30fc2411c9fc903904463fdc8da824d02163ce2ad4c7e320721f848238683082656a2ad9d065082e420aad8d03920ea3ff47e4902105d20abc19055af8e9e188495055ad849e35128dfd1bf03b1453603b914cab57160430153f9a7f24132a9ad53526b156a620b84311dc24aa482055a78dc22f62ad2c5cd0b7e14e2accd5992185568e5e38b49016e2c3aad0c5e10a71076e0ed83dcab3f402c85582af2089521e00f9486ab3b033c12e559b8366050288cd11907b9566685a851520e1565e88e8600ab2b402420b8ffcab270dec404559186f60522ac7c3af103d56363428408ab170e7499a54c786d6531aac4c0e32645561e2c48602ab0b0dcc0c3558387363802a03c32b280d4f6e19593da99f301a467c51e7806e479a3afc3850ebd066e1ca819aa4bf08fc92f531b87364c6a521c37f148535760208d5c8a170a94285436186c20d3c12f5469806e402a445c06f111538161ce8e049b7f51a46df4d1380ca344a90fc6ad243d21960378864a62b0e4498a5581973216345cf543186de50c2a01c65f280555fe1cd8a0ea6774cec30155798aca55e2abecee708563c22941c59325052b4e1ba818895632b4c5588581155d2b4e2c3858d15a550c6a188188aadb1984ab64957871e255aabdc9190c0955e6040840e827304e430255678d26191a81ec05107dd3b76601859317793b6e76d84191db940de81b841b20795596ab28ee72ace3c22aa7d54f0a8155de2e685bf0a7955d61ba8186aa6b54d44b64dfd9bfa181299dd33b122d55ce1a9834905b155a60e29568aae316a42365543872245d23c6c37f0f193d5e2828f56853f0a7caa1556f8866416292cc17d24b139ee1ba8e7aaabb09b4aae556d80a20fc2ab5c36f03115596ab2906708364212ab4c1c904b5559e20c8ef2aacb109c2199052aac74b6c250556180a2128a696c24f049a3d12680ce231a5a340472d8cf31cb1557e32f866305b1557633c828eaab719841f85559973e16045d0555797ca16045f7542b86fa50aaaaac381274e203aaa9c5e7093955462f4849caa830714aa0554fa2a20b72420c841032955361f780190c8d552e02780d499cf33442c98ce6aa9303240174f57853a3d5a9cbd3970329551e02583eeaa8b1dc416c55438eba))) (q (ReplayFast.packedGroup 6 0x4a1c48f8efb2122088c32c85151212011415792c910fe221438489490e9e18843fe81051ef106963e087e10fb605cc35e800d0fc6015c0ce84170862104c10886590a2a06941118f5d1d7e3bec22482e900d63a9c13581f7111a224489091f7120e4c742a281570b2a000c2fe92a507b908463e087e10fb605cc00687e300ae067420b8431212242ac8a68f1c834b1f043f087db02e600343f18057033a105c28a81a512123f2c15783b4834b1f043f087db02e600343f18057033a145432c8431034a011415792c9076a21fc4428fcf0e122524224874f1eb618843fe41a588261a0c9548eca833b07cc209906b217242640ce8d271e1a421c9438449236a3e4a0cec22320220114964887f0e12067494390870cfe1ff40828f80833b54e47e94057882613047ae891f0446087422892870a8a015c0ce906b217240447e9804505d201ac964887f0e1248940fb90b704d64bdc7c0419d885241d47fe95b11f9222b4174806b10be47248af4057a04210a4816400d8fc2003402b81a5033a40b20d2c1a5083a084496c821d204908466c3843722aa3b620d2d029033b08748aa92d880af015c00683c50d7a104c0b986b70fc61f6c34187e10f82084496c804b04463edc1f8850f0bc208d40ce90ab2016567c841865b034a0ed47e782970f321e7c2b7852b092a11dc852825d0c8e1c041278a470e2242a214bcd7d05c6490c446914f25460a0e0848f46834b42ac28787c10a7a437428283b5052e125c7e7419d8fc20034108823525b23edc35b841300960fc42f0822300ae05cc3ed81a52172421c80882af0cb60a0c43f87092486244c1718fd3033a14f486e8505280906760ce8d7c8507075412790b4833b1f843ed90b90446404432d8173055e143c35e86b70d061f043cc819d0ade17dc2f78fd312260ba4191888d063e453c1d992a3037206347a5419d9f6e0f14295849508ee42d47a5825d0c8e1c740ce8a46834b1f84006821125b23edc35b841300960fc42f0850f0446015c35e81730fb61f0420e909120120abc32d832510fe221438489490e9e18849508fcb034a15bc14190dc834b1074209900921220abc32d832510fe1c2496c804b07e2143c44289490e9e18849508fcb116217840d2853d0a0a0c8424bc2e3280906962099009055e196c19292d900960fc428781a505050c960ea824f2119069643f88850e1225243a7862125421ff47e58f79034a3d92141c41325b2012c1f89009046a17842958615092a423412e871d049e317c2648c68846b394c71b841d1cc9084600687db0fc20c9410882351ca639946d984370446342a11ac7e10fb6003402b83250422104c943828302e61adc34187c1092e40440e292db22a2143c1da82b1046a3e9a24bc7e10fb6003402b83250422104c943828302e61adc34187c1092e10dc80581c525b6454428783b505623e8c11ac409078a08d224bc0571b0e1f843ed800d064a0844209928705060f140b986b70d061f0476581c525b6454428783b505623ad420482358f3215b411a8646876b0ba419088ad06461c2430e4325a17242ac21b8d871e3908460b987e1001a104c943828305d21adc3e082af0cb608441f8850f06420c8e45788ad128e1c24ad742839f9e3f4c21b8d871d7d08d623b852a842300c48af4057801a0f1420981730d6e1f8c3ed86830fc20d4440188051cd23a4472b8647086e10740e281c728a6343c71d8db51bae114494382af0f4e368c1748a66801b0f1435e84130d6e1a0c969800d0892015c108835906a2200c1b188051ace352c3238e8d038a071c1308db51bae0a0c742825504e6288a108c057001a1124209928725a605cc1088da11aca45546ea82351a1601dc00342358066347a108c413001a084400684130d06354a02bc00d25a6015c8aa8f3480af4b4c0b98413001a4a1c7938d3d0fb63d5469f87c105d20844018805722be3cca108c1550d6e1f6c34183f107de125c248852b18ad05562b6931c817700f412681750646214c30b88872545003608787c10fc21f6c35b817304224b4c0aa832500c20ed4019928902aa1f8496983b50f821f6c35b81730d7a084419280610176003417187a124864a640fb867904ca1c1c84740bb80660c94030959508264b6c95b92cf259100360aa87e125a60ed401987c10fb61adc0b986bd04220c9411a849108fa0184aca86830a1e0fa40068089108a213c8a7894725924adc3a682a903e2090c1b081750176027c28c842521da244c7348fd31f0209942958079034a03ea28cc0611c7630cc295881b220a1efc383856f04ca3f2c17481f6801b143c3f087db2b2a05cc28c803300c21894212800d2119189601990b5001b0224158800d108914667d384251f390ed67a584251e8108d6aca841307de454401892b72592221c9078234864b40b42129024846b00c4030808882ab1f843ed95950f821adc0b9821125a61f8c77d8ed90cfe3a6c78684c108261f0411392db22a23c5c287847d092e124412981551d7e08d475a928521ba00ec1588505052e0b8c19191a71d4d0c8e3fe817505f32144447400d8076094c427885b025e003405d4297a322490a11acd0b1a1e08d4295415580de152c48982e9111a224442791f71162241c0aa81570646165400181752a5d08d6306856f033e47cc2fd4211a5a6104c10e8217256e) (q (ReplayFast.packedGroup 6 0x1c2410f8215100a0d64400835f092e24bc890809f061201b433992c3081e07d440185c91002173c6c58d411b2a01c42cb8d9f07aa36442ba806f0f7e48943448d9a87ab20142e983650b9217040e283c70d1e468432986671b1e36646ce83d51b26112c8fa45979b2a17242e7877f05d649742bb81f91b2209b47b08d9a881f4b0c339840f1b1635042cb8d9f05d6490c0fc8d9104da113c97b8d9a8b2f20048ae8d9100de43b48e1922504ca15149168d9a881f19cc402880103eb01ac950921b03f648946f48ded04ca206a036c21506be0d6410f809f0612211c8ce8803100236240fa87e31b7a01b448a840107fe374c2a287bf0d1218746e78d47095a04146e041f5813e08546c4821f1b6e0d7c1ac8309108e125c4998907129a0d8c2e485cf03ea1a3c3458dd304f6373c176840f1b8615dc7ac440f889e31c413888ae83eb165c03b83c7100a200c0e286530c8e36ec3338dd10f9e07d46e982ed0e661e542a2854d081e113c6e141f5900620043df915d0a8a07d22cbc3c7100a200c40081c50cd619bc32986471ba636ec33387bf0f6e45746e885450f8207d66e185150b2d027e10a821f092e24bc890809f0cd619cc48487e2813f211c3848803100207d404f92c325320b8c2bd874f0d1e15c62b887be8e9f4674384922525320b8c96185d3100617242e088010b9e1d3c3df86890206357a3a7c5450802040c6a8457b843e15ec0818d488af7211c38480910206358a04fc1f5042a087c423919d06b20d7c04f8dbd080215143a78853061615ea429c80506c60d64400868910a61c2a3a7c61d115d15ee10a8d7d1ada36f410f8db7108e125c4978947224246746e992391b8605b404e857b1b76193c02183db0a1e06c42d6457b8f924b6c90e850f1ba2193439982b10e9d027e10a821f1b6e07d442384971266241c497912124fe01241ac835f038a22b41858dd30f922424315809f1ada21746dd84450af6143c75c85450aca165c6e1485d84c621746e1409f8d16373c1e380731afa44f49d98193013e03b46a3827101c924261af8359042a087c456830b078e012440288030b82173c0e286530c8e36ec33381e51ba23c846b68d7d023215947c648ad878e20142e983650b9217040e2868f22ba4a1c8d086531b86112c3338dbb1b82372c1ea8dd083eb07d4456809d250d22b642387091212040c4564909842a36f403488af8206351a0fac215108e1c240fa8103115a36f40348d46915b4b0c0378d50911f37740378db683eb040c0fa485f813a4bda0fac85f042a0d8c1ac827903ea02745ab41f583ea20144008d4704e2373c442c68b0e1522063e487c71bc1217e04e8215043e0d7c1ac830b0ffe329242ec44f252d214e0818278908f088c10a821f125a125c73c481b8d121c2a329c805100607141e286690c8d0f56329851509060f523a6c2650e1519566e382eb06c60d64345827b1ce209b45a94625878e371c6f1880506c6174c40183650b920d642e0835f038a19a422291a10c8e39d4185868b05d609ec738826d18e1125e40285d310060d942e485c1038a125c1e386250cd24684323866b0d1619544ae8f2f0e621f443e48e61243a3a3a398d16d1cf919566f686551ad6378490e8dea8c4b201440086251b6e376c339928f257a37a43868d708c4b0f1c40285d310060d942e485c1038a18948d086470cd61a2c3988e0b1c261f248b647318c9e4a3c35187c91d111c0e73e928f1c0d189633386210ce6372c6e8871b24b518864ae8f2f1d01125e02488051002188431287e30e0609946f884971b761cc495e86892401125e71d90ed112623648e185451c3601bc400864f257a125c4ac870d0f823f9c74a47038fc620043818ddb0e9a4af23f1c6710ce636f2381c80510021f8c34487030e1a4af470d47e39d2a20043e486a50e9b1c3438347319b7a36ec6e987c9092d18964028803038a0f1433486470cd61a24312895d1b951896312865512ba431492e8e2a8cab37b4490864b1bc918963128de11bda48746b58dea8c4b25747978e5b243a3a02310c36306b209ec3108ddd1b7a38bc33c916d251e3cbc3e88df51c66487471146219d1a19c48b68715251e1a84324864b0c9a386c3e087150c4201bc7b4826d244a224c46c91c30a8a37943e88e5b08b648741f78c811c96139c2d946219b6e37443e8921d1b8518768ce87092586373c9398dbc8b2b193c3268e0e8adf120c32a8d1109bd15b61bd880e8a57093c8cd4519866a509a24bc64f083247a224ac5150cb21d3a1dac6730d450c962f091a30a810c8e1cd91850de221eca28430386b60c0a18fc60322fe524214bc58f0c0508d63719174842320049e041db870217749b0419d863652420b9c65d03b5015e1278d16801b0df487493e10e09000e0b987e30fb61f843e0800d00ae000c0ce821d021e40a20cec7e1001a06740d2cd27209a3bea0cec7db02e6104c00680030fc2349c7ae819d089206944398ed8834b00e42188f93217240b49058217108a40448a792c8833b41d48108eef20ae085c2248ffd1eee00dc90588812591000e3e087e10fb61f8c0b9800d033a015c8328413034a3ddc033826b021e349c7779057250e3f241748d1f03ee000c44891f702ae151498e41a58892415c0878d26833b1f043f087db02e600343f18057033a104c2188417034a) (ReplayFast.packedGroup 6 0x355a494d1c30a8a19cc29a84a724aa367c6c189291ac52a1e6b081011a69299e03092250ca624dc2bd82211502299c3448e7c94cf2a0403092250ca639f43458a6695031c6c6834a678ca6363413288010d2a1c1c3868d071d0925661658ecc929b20141b1835910021a2c97b82790e152526979825e926f15ec1108e7892671c44678457b80da15ec116492980f2046497a4597900620043da87b70a8a0b8c499457b921237c4036835106b20d7c49b86ad0d061abc340830b0af60ee42cb489d8f0a3a522cbcbb9170a0c6c5cc457b86be0d6418581c50cc6232c2e485cf0af64b6c4a48dbd1c6a165c2a28573125222724a4c42508420d8c1a8835f1cd2395c459852d25a60b6c12f8ecc926f071433188cb121237c440288030ca6191c71d835906be386c20d893706163a544a486c115020bac6eb494986be0d6418588011292375a4a5cab50f0e2a024a4c2eb151e2a2c3c28932926f386c20d85c10b9e24dc3ed87e10d8214e45578e690a2a3a4249bce1b0836200c40087b50f6e15141718dd712674a2c8e1490980da343a483c5670f69232e4028803078e52e2457c8cb24a122b63e887cf1cbd22762968e32911f02042b28441228d22063ff87c10f8622046f5852d2a6522160308865926a483c32a47e3900a20046b8474f9c4637fc72e868b0ca5195621992928c4b158c3df461d8c961c3c34f459786c60d6413d88011b7a38bc175826d18f231cc3c28c7a8af738ec10fce1b0836343a0faca8f150e1e14545406d842a087c036841303ea165c31293090af60d7c1ac8309082601241b188030b9220042e787e30aea18743dc87bf0cd20fbc3e0868904f619543a78dbd1b2238bc71182e90e2a09b421a8c7718e63884273858718e91d3e2118dc31cba396c44e87150c9624da32acde1084637722bdc41300920d441af915d10ca19a432992db243a14bc16d81f10af637746de88851b2115ee8ae88650a5e48743f1835f06b20c24209836306a2200420f84970caa1f043dc85450e9e15ec6ef474f8f9e37446c091fd1b391956344874f0fc6223c384892d0ca9223e1a8835f05b6223c44e8d6d1ba20ac45be474f86be1a243f1835906121e8c3a7892d0e1222b4447cdb71bd2223c91248ad9bae22760378913244a366a432ce3b0832386a42fc5310ee51d3e40188010f721efc3e086890cab0f5434f46258b2e07d40368413043e085411185c90b9e217c3f1857d0c4a1d3c32a88651c76104c20c8d8f1b76376c7af82e90aa61f24309889123fa16b44868d730f2a14c43998e0e90cb38d420c8e128e9f17242e7857d25b64874287852f0e9e37b46e98d9f1b0648dc747474f86a20d7c16d87e306b20c243a78db71b1637746b78deb022a1f0c432474f8e9e36246de8d6d1ba20bb42a982b119191d3e3e482eb0e9e36746b48d910c9a0ac4399894b24851d3e3a78553110b38cc91b8d768e9f0bac3ff8caa8c4b17242e7857d0fc60d7c1ac8309082618743128e2325b637746de8d911c6a1d3c174854d23fa32a46bb85370fe9217e2cb806d082617242e78ced0b2e07d4036821f042a043c03b83c7009220141b185d306b220041af85cf038a04240818279015200bc089812310be22b4442889c915b0ef42158d931b82377c6948d5500d63d7c0df803f01423fca44ecdbb1a4237ec6a68e0b0142345242fc669105d21766f886798f923a522cbc06d0826165c33c88478aca3ae233cc06d0826165c943807303ea087c10a867910be2274386885d1b86378473086730f92493c423489d882622b4217924f113922b61af83590616104c6e18de11cc20bac3e48caf0e2a4a9c72e485f8cf201b42098597250e0f1c0fa821f042a088c4028803038a1f043fa86670c8e19ac345885f113a10bc72e8715108d22761b1835904f60d7c1858e131b76376c70582eb0e2a09b463b485f8f821c34423885d885e10d40878dfa908f370c6f08e611cba37fc175826d0c9e24dc0fc467986be0d6410a821f00da104c2cb9287061607d411183630ca61a2c13d86791b8637847308e5d05d61f2413687f718f119e610a85970ca61a2c0368413043e4a1c0fa8223086a043c33c474d87aa1d323a7c7c70fa237b23a6cc6d19120a1465f467986c60d6413d835f0616393c6e08ddf1c920bac38a826d0e5231da2cbc1f50b2e01b232ac655083e10ac6fa46559c4210646fd46258846370c6f08e611cb601bc3e480910c961c6c49b461d8c3a10642118dfe8c3b388c2178df48b2f38ec20f85708af7250412f4571821e395a24bc64b08971934740440f851a226444e8709126243b434f864d1ba10f5638a8e8c83eb088c73c409f900a2004442406d843e0854111835906be211c384806d1bc6371c04f8d9707aa389c0fa915d089e39d418586552af10f560368223108e1c2410a8dc7233a2004037867f21da490c8e192250ffa0994171857b0a8a48b473841f580da088c4238709043e378c10a8dc7013e365c401880103ea356c13580670ffa07dc048866b05c615c473a41f58446085410f806d0c4a0f1c42387091bc6371c40283630ba60d942e483590b82071442f827b1ce2043c33c826d03f207d417591a11ce907d67388e031cb217042e786671cda39cc29c85150e221ca4643409f900a200403592a105d2489433581f70e9a39c2036c847233a))))) (q (q (q (ReplayFast.packedGroup 6 0x17c28b462181061a4c97884c10d26020c94e46178b82173c08c92f11f1916561ea89090016028c10982171bba16547134497892e0f5448480a3042637942cad2d70c4115ee4028803078e559a1eac9090146084c10b866b0ca60f5473680a3042e084c484866b0ca60f542bd8de508ea3a022bdc71f092f028c10b8e6c87ab1c741ea8ddb1c06383c23ac7cf24f50f5630b80390906115c1ec400b80da002c68742cd8146084c1a8835f08a64b6c296852f05b61b1a005c00b0146085c73c400b814620144018671084e002c1e286690ca646f434882cd07aa19e4917873087ab109c96b42cd8146002c3298691100a200c33483c5237a109c3388063042637a46f6871511021a94496919d07fe49542568de11bbe4bcc68e8cf31bc9063e01c921280170f540058e910c9e00e403188030ffe199c32a8961108a1f0489087730a1e10fa005c4270ce2002c49f854507aa383c05184270ce2018c1668d8f0896384c92a8dff08ea348424b8935241e023c01a8d7305aa063a24bc95d1c0d11d6019884b1c0d112e40188010d220c1c3df42cd8a8a200c400854b122a37fc70987dd05990f5621386710146084c1ea8ddb25ae3cba1eac0a30426109c03188650ce23cbc6f842cd8d221ed2051c0a31bad099e40188010fca099a165c803100250f2051c06d0146343a133c68f0ac61ed2051c9370af6028c446912104ce11d449b80a30e1224b4165842704ce2a042ca82cd1ad63a02166c93701461c2449682cb084e19cc350870d23d21f04030826712be2a0416690c50d121c0a166c80510021c042cb8e8884cf15ec49b80a31126483c384892d0596109c13388d92386151454082cd12563a02166c937059a112c1ea8e5a88971f0449b857b10020ca453387b90f8643121eac6c71c8e112c8ef42cd926e15ec8f486a50c9a1c7c72f8a670d8e392a133c66910061ffc166877b04ce14dc3a68e688597028c384892d1126483c4469121126e19cc2bd88030ffe0f541658741079a19a424b82cd0ef6545c29b87c10e9a38f43a7843922d91d362538d84892f194c33483c5038a125c3f142cb85961d0623a859500c21d0432a8e0f0f9a37fa3a0c673076a1a7c21d84330e2a1d3a23ac8030ffe0b34333877b0a1e386c21fc64f08664942165c8030ffe10fc3258497059a545c3e082cb0d4a10ec72d443f8ce6200c3ff843f059a545c3e082cb0d3d10fe23a8413087e1d0223ac66906c60d442e085cf25b6250429e825f12b10f560518709125a24dc339857b044207141338475078a19a432984970fc61b1c22983d5066e0ccc442871b0d3e1d344a686891c661f0c71a474d8e360d8c1ac87ff04f61c9c3a6826d1915221640283630ba60d942e483590b823a04715894d234209ec73e8727218a1c5413687c319111f8e3f1843925f91f8e40285d306ca17242e08e211c9646843458e4f1c921f0c38a869e88eb15ec13380a30e1224b4449920f126e165423a87e3087210cc6fd47e38ce61a843f1871f1bf51f8e030929288eb15ec13380a30e1224b44469121126e19cc23a8413088e1d065408e2a88eb165470d843324a21a8c28787c10203184c2da40a380c224dc2bd82210146104c21c843b0866109c08082670fc6079419b81dd066611d46fa92250e8111d603088852586489423a4885a2a20f140308d8d04ca20040e292250e9a13ac383474d900a174c1b285c90b823a1c717872723421d343e18e888fc74b0c91284750d8e37d43a0c94d1c151b1e1ea8ecc88eb392471092f71aa90f561b1835112910b2e38683d50fc638ea133c8030ffe0b343f59516820348943a740a3926e15ec05182671c3600e408042678af624dc0518267110a018449b80a3126a483c496919d244a4b0c339929905c636341328e0b1a9a0b2c90d8d8f00f2027c6fa91c30a8a456c04680351ae50b2e70588051002206c70942678b2a0184912867325320b8c6c6826515021a84351870d0f8211d46b586c700720ef46c6828904ce01849128673253206fc9fc8845241e448469982cb24a11b1e40188011c2643fc705447590021c1c74342cb8ffe20043a48741121611d4363896726de33041998c9e8203193c40187ff059a199c3bd95170a1e1f041ed910f0769028e03089370ce615ec1109225020224a4724871f01460b341658e871afe193401a86958d424a349fc40a380c2489433483c50ce64a6417188050ba60d942e485c1100207140518e89234238bc0008843241e467449a91c30d4a15143e087b88147018491292c31ac2194c40187ff0efe486c34a8d9b00fa028c69a8c41241e24d46b586a51d0e1f04a8b40a380c2028c73e91591a0e046449a8d7f241e4a52533c2cd1d0124a649b857b0ce6018494c81010ca61a244948d8d04ca000433988030ffe2004421920f233a24d48e187070e1a1a9435087c10f1619345338e8e9253194c344868b2586200c3ff8d511c6a388490d871f1b2224a490789351ad61a9471987c114cf0b34a8b492980f20184620808d1a4a00d405193031aed04060309225126e4b0c3298a67126a483c6208a870d1624a46a881011a4924a632989370ce64b0c030922514ce24b449a920f18822a1c344868b233a4a64171857b044201b41b183511002470c4948a8b08a64bcc69d825f0f161e44766833719b12a2e9618d010202) (ReplayFast.packedGroup 6 0x179c4d783c50e82419428d89ba832b035c0ca489d87364cea375c41b082a3ad40878fa283ff07fc878834f101e277a17ec6c50b4a2ada0ffc95f078a386c00083510ffe20041af8639005a006c32181ff0a1e146c6c28141028a0b6417e83370f6a16bc74a86eb15ea1e1457146eb9002190c31c87b51d2a0f1c71d802d00462b7c2a98da3035a05aa17ec1ff0a1e00b400d83c51c36146c6c2814514c207fc4af87ff18822bc42cf835100020d7c287802d00360f1470d851b1b0a051416c857f0ffe200431c864315ce2bd417e877f0f6e0c9c55183bb8722380217ec7ff10022bd41a8800106be0b6474a878706522a320ffc95f078a386c32c81ff147e30cc1e28e1b000236d402283ba83ff29c41e28e1b000236d4022865906a20d7c0ff82a905b20bf420983bb87b6234441b81d885fb1ffc55b83c71c760f1470d8419043e089473c41ff83fe0bf42cd8c3314d50bf64008a7b14f218e432187b5113a29d20ffc0011b6a06f41e28e1b0cb20f1c71d88010c7e18e41dd802d0046190c1578df11882104c2cd83db0f6a23244678e950e12467433d8733122a242c6d1816f05fa0b8c6eb806f03fe471413286eb0e163a32538ca710b5231064d48c33878e38ec1e28e1b082a15c410f4a6180020d441af8a6094e300041a8835f147e29c4530c33705b128fe0008db5005a006c15482b3028a36124afc3c51c360f2c29c895f1cd127fe0a5877f0af127ce4f98a07231a27fa3e4c7c90c0525861d594068c2345cc2ff45138a26245a223ca670c221afc223461192b2008c1e483c5079628fc3ff85dd14c230cc4b081db0b961b1c2eb85ef0c2206d44d4939f021244bc4f389b512fe27043fd89791376264c27c8179292621c46f389ae8c23008c51f85dd0c22172e2e58a810c2930ce22386390c620f1c1e286c309de2a1a530c5dd0ffe0f241e58a608c231ffc3084acb901604fa564c5dd156b17c430a4a8f82f6177c3634a8b9d0643c251fc959156e256451f83c7078a2a1e04e8466947f008c51f8a810c2128fe000836306a206dc277825b147d111e1e283c714ce111c2324a81821a001a533c959135129860be8a6092b32564533452b8cae14aa533c3c5078e247a530c5f30bad256608789589477043487949ef8bea175a4b0c76112c105ce0228172915f18c400d88af29ca0ddc0f84961878a0f2ca84495f8a2a26ea4acc3c5078e06924a6c2d504b918461e483cb0c2104e61ca81388d8b1b141e383c907962534442860b0c1e105471b8e3b0bad253636283c712b2253473284171c6d256636283c71cd2105c71d494d878e0f241e283cb123e1846308860d0bad1b161e383c50d8a130448f8949878a182c3078e1b1c2e43c249bca61254524a67bc80bb1e8124262199414915f0de4a7248ad9232181a44fc3770a31144e28988b6910b184c305860f1ca6395c878488187920f142f084e5093d21961e383c514751fb62c789ba8d8b1fb430886c48fdb0f1483247e387220eda3e8c5db27511f364e889af098e26d23e4c9c10b0226ea3bdc9d70b1227023a7c9bb0b1e275a3a6c9af0e8313144da47318e622aec2698ac88e6313142668ac08e072b0c2628aca8dab183c363c8010be243c2362c3c51c2e386c30690f08d4b1fa43ba46958a360f7202bc65700ad19e60878109188a3d0a30fc7fd0c3e1b5232dc2eb04da07e224ac65b008a46fc24a465580be1952334c6510d41195601b808e8ca7017c44f4625849a00f424381d7232a05d2190c7cb064118862428c588c2f134c2668cc28ba31f3c8af4595a2464da42ee81b887b701141ed45179be21f4473c4445888a405226cc6730e3e1a5204fc265013d12ce03092b8892f21cc4a6447580d212bc26c446b80d212bc9624457807222ba223c10f08d50f5625988b6859b200c400869105fe1eda109ce790f863a420f3c1e70dca1bc466b41e7999a1b8c664418f8fda16d2051c1bf296101b6362870f0da9002e40188010d1e1892000c0a30002104c43980010016028c10b806d19fa389c21c843b0866388471182cd1be9000600580011c7503ae02f865480030714051857b03ca079c33380830d26165424b83d51212084c10b8805100203ac22b818f0c4200020c7c0a3042e084c48483d5038a15ec33384970b2a1a4c04181e703ca03ac22b80390ffe39cc6cb805f011a2114890900d1cb2111c5dd4001810600046f58d8b00be063c352928f0f9a37a42e88de0800311d4000920f126a1a9494787d11d0e174472f44579c86377c72585171c8d03ae0758e431bbe392c72386170f9e1c6c6bc86a5221e3c82075c8051002452422b80eb0c431c3438d87150e0239f222bc0391ce6396422b922281d700e43108deb1bc21f3407592228c4300049078935115a1a922cac4971212002c0518213042e07146fa8ddb1c0615ec3338e071c1e145e38d8474892f242400580a30426085c4028803038a0f143348653237a15ec3488e2f1bba389c71a87150f9249ea1eac1c501460f54333857b001638ac0518217001607141ea86670af6389c38f84c100da20142e988030b82125c24e84691bea120c5548cc5237a1ca224bc9090146002c0e283d50cce15ec10b8e270ca619ac4f743d59212028c10b806d038a0f5424b85950d2615ec32986490c42145c38c93c48a2f380c6cb80390906)) (q (ReplayFast.packedGroup 6 0x50941d78a7113922a1c4e0880108aa15fc01686430c02248c41f8a05070a0d9c153951522350a9ea128a71150e18fc31c8705075e27244e084550afe1804491883f140a0a9c06b8c78854f5094400863f0c721c141d78385046e0d9c11b802d0c8637cc51d82a6940b08dc50f8af119da2a8c502952f06de035c0ce827904022a32676c23706f2043412f4cd98156445a0ffc1ff215531062ee86c695cb4b441dc4acb8222085412c4a8780462a02538c88508a922b62f888010046001c45649fd83ea1e1c3c58ae4915b183c8784511915a281223fc80b13e1115622a8a8712b211fc28884e513ed144623f8a8712b214442728ab68a23111c4e48c41284911fe31f86390e0211fc22a802d0036277c28889fd159629c2288c9df088e31044e4447f88aa111c4e48a87098218c432183c50a1e50944e08cd90bda1dcc57887030b1e287c302817912322b14acc8e6720d642e423f851111413366a12844713921154620897888ab18fc31c84550e0115d6000836306a2096a22ac4471392270454383c70796041c08681a908aa1dec2fa85750ae511564ac83c51f0241ac7a5845521692a1e1e383c5150e299a66bc6d323e1331622389c912b22ae45598a1915520e74269917498db00b400d83c5079650847f2813e8aeb111c4e489c1078e00b401183cb0ef615d43d88168988331044d183a506f631b4302891910524de42f189bb2926504c4c94c6d88ca31b2620ccc512fe27044eb846513a231041b786052a5e248c144828b01ae20fc4c68987033a08dc6f9899a998b27044eb846513a2200431f863902fa1c0c2f385e3135e26ec269870526d606bc48c8923134620a441f836f292606740c48a3f132643ac4cd49c19382119431f8639198a1c148c54cc5938200b401180f52a2636aa4e0c023005a33144e04ccda1b6491a662c4650c7e18e4016802307561e849c5881f02d61c141989388938305a44e083c7079617d43cf857c938311944e04c79934654bc4bf49c1938231b64e88c41899a26d24e0c605122e43644bf89c1248e266a558d597292529ae1ca890982a63822457c383190d144e1e383c50a264e5420c84271dc9144e1e383c520a2242483d44658a260f1c1e28c7518da2ac4457895918f223ec2328a6b13ed22be558851318da17f41e3802d00460f142d686bb09e211a445785f90762544c08181a6915f17f44578c75076606e2558c513115e31d41d985fd155e31e455887dd188131e61e383c512b2119455b4ab198ea144c5578acd0b522adc4bc857f115e0f141e584c90c02246441490cd024a24542a04aaf805a006c1e283cb0bc61d8463c4a6b95622ab45578aa9098a180448c8829292637345354cbf90d2277a640c3f70971119635d84f108c9144e2898c75a6d2277a622c41318e929b61d78c4493f345fc1db47edaa7e24623a0c4c50c091c0e0be8c808a27277c45783b30bfa06e40be8c810bc6508447d8a6d09e20f1438189fb140627e44fe84730fda13143018fa31caa394428990648e07178c3a0882912321c0c3f686028e071c0c3024741915e0dbc0c489af01560f143a08a41214929b64d485fd12b224542da48af900217f401188af09e229b465f8a81135225642da85b30bc617d48784cbf915e29b427885fd197e17d42d98a66997f33140c988af09d632fc4d14cc59346330e0d7897e94db268c53688ae995713c44d44c8b87624e2a536c10f195522be4d183a514da4e2c0168023035e05ac65288ae94db268c536942306f6277a536c9a313be56440d7897f065a32bc36b86fb191528ae1bb8335284522be31c86bd115e0ce439686fb289d27c65368a2b235227c265fd17b270e1b5c65f4cc186ee0ccca114cbf9916287a657c3a522f6207c2fa952099570ce435e88af045d32961d5832f0f4252dca684c9f836625e2646c327288d322e4d7898d136a461423980e3098a4c8a644d3e30771321e06590f899032004a194c7b8e9243ba63cc80b027e150263bc6970fb123ee27585e727511486a4988fb0a4131d62da895898db4e2c1d88c6c957b2af481b8ede98db0f1c01680230796461c2fa879f02d215f2634c4c726c5317e066878c98b34934a494c578bc64de2622c6fb04fd310697d81b88bd317a4066819094f30e4453c4c33870e0642573c5eb021a0642571c32720012b562f39456957f1d8c1c082da957b3b6c2138433206929ee1e283cb0ede178c2a0486589e2219253cc36b298a532217bc29306321e2c17b4a7587920f14067911694e30f141e58a618bc614ea434c7ff02f617ac878445f90d2061a0ffc1ff122a117a520d06509123d1a48ac5e313bd22b6562801b078a00a406a8a4f016e46a479e8f531052120c45646eb8d761cba22fc57f03fe277c22f86eb12be179c2ee801b078a00a406a89150a363cf44bc8a3f935e02dc4c3491593fa2b545578abd1482133cacb91a88dd707fc2f3802d003605041e383c500523e747cb895f01aa3c9437589f7155202dc51a445f83fe277c2f385dd005a006c0a0857f12f2245422f895f1f460f147cb801b005203547928485157e28e41ba8461a73a061a22fc3c5005a006c0a089df12f224547cb83c71f3a117c2308fab1d6a00e44258fae922b07fc2f385dd0afe26bc4e489150982181c48c88292352261c4afc385101124560ff85dd1392) (q (ReplayFast.packedGroup 6 0x26a44ef89bb188a179ca2b8992929715fc5334513835e06dc4e481e70982144c9cd81b7139206cc0f384c113d22594302891712c627f44dd89f11b9a277a289c1b7139206cc0f384c10c0a245c48c90d912c620a44f4894b0a2625941ce8e6b032e1dfc0a589f513e226ec4feca0126a227ea4fac327257526eea4989ba8a27144c4f68397073a284a4f6d3371369252e0db89c903ce13041c483a1073e45d42a7851292930ce49b248ad8d761fda434c37b297d21960ff8cae8dab0e9440f451395de2bac9878a888967279c4da931b1319079e0f389df0bce4ea40f3428f83fe1caa0f3c1b713921b5454583c503ce41741e3907d051e1b540ff86390c8612cc1128339065a3c0465787b708362ae44a590c489670f140f3905d0966402c022865d078e41f41478513043a3c0420d806325fe25247a2451383ce0f1482e84b3201619740ff90a1078e41f4813806f0a2609b4912888d229e4a8c7a280fd1ef609f462d4513844e12ce0ff81e721420f1c83e8677078a417414782170446409c780826d083600e4259428f83ce1b540ff83c7078a41f4850905d213610644568cee83cf079c434871b03ce1b540ff89f50e4a27b42898869076618c41e3801b078a2b04432900b03e2085440591d915ae0f3c82f9051203e01bc136828e93eb079c4568a3a83cf07fc39586d5036e272431c863114761b0c1bd89c1298252fcac983a30fce33144ac81e714ad21a636a88ad03fe42741e2886920b527b651a8aa90da62aca434ca3b0c62006c3888ac1156629241e7824f15ae402c40581f08dab0f1c1e286d5013a11a2432c24f0e36292236ac9df10d221941e283c708ce088c805801b078a00a49b490a501aa290436a8f4690cb118c4ef802300520decac993790bc627b443283b9035e0e8407d49e9940e2b1c8d48a5092cb286c4f491a91415252607f8865803600a44328110915b07fc3964869836e1d344e4486583660352381c24f1d091b5612a8a388a9f1b8c3708a5a83eb27f40fa8af30f222b7a0ffc9df0a9e27240ff84470c1621a20ffc1ff0e061b542a78a808dab1b542a789c903fe219437d8a55152e06c450b918510ea20a44a448658daa219450b8aa70a9e27244fa817715262594456894994064d5455148ad873a1fec2a789c9088e1b5c433887121b2258c0cb8819152e130c2398a910b72167c2a88a9c8dab153c4e484470daa2212432c54f0362272236ac6d50a9e27240d881ff088e1b5c362894910ca2ae455489f7143212141b793772876062236ac8ad0a9e27249aa8965158a28b422384831d061b52516c447078a385c36a48ad8a9e272400d802901aa22b422349658a9e272444284468a9f2a1c53886d712ca550c2a74965950e29c436b8a2c8a9f25945438a710dae45d4302839d0736292c2a78a1714aa2ab607a83a8951b4ddcabf881695172a2c55d84cf15592a2e26284c915512a1e4b2874c94fb17ac3b081450321217e42f82d694e307fc23289e694970e441cb8a7c8a9f1fec36b89171232258c894881710260d0c1c88a93153a2a5c239854f097128c61bb8ae2945b45d41ce8cc2944b0e5c8ba49ed86720ccca8f496583fe1c0e47d89de8a233bbc2888efa88ab093c69b41ff87920f140ff84c108aa554c38189c903fe1f4657684cd15991f361e483c52aa11c0e0ff84c10fa211563e681fe854f47fc41041ff854e509422a801b07920f1401481ff151e127454680d509d2259224ec5dd18820d3c89141ff8e0607fc153942508aa15fc4e489c10c0e245c49190d9107e31d424e8a49146227b45258a0b06de06748658a092a5e0a24516814b062a035ca558a24893b181c48c8a7110520f241e28a8b150e179c252810d09392a2e1e483c513ea280c1ba8cd9031129c65518aed0516293a381c1ff054e509422a857f036227240d4870314e2179c4ef4a718c0e24644148a0314e22a2a55bd1a9135d2a2e4f6836f147e0622543c607123220a4538ca7123520a2c5604a7185162802501c9f5146246a4549451188323c420ffc1ff0a2206cc0db89c9284a27041538455139215fc5388a870b6907fea1281b71392270428881b3054e200422a86310c8616ec2da8a0315161dcc27281fe940750940db89c91382115415381b3074a16ec410877f0afe179cac9873f2236180418a8919123620a441c87d51496280c8d48ac2951b20042f8860f07920f1487884a514763a0a545c5ed151628ee5768a4f0da62b12288cc57054e06cc22a857f147617642f08511139128ee51d8a81836e272251dc2a71476509440090f1036611542bf802307920f14540944114e128eea1285f1139216ec0d982a708aa15fc51d8a70950f0f241e284e5093929c69bc8510947750942f889c9138211542fa85b307920f1427294408c7f179487885f50b650a9e15383830c7e18e46438704940b032c0c842a7a84a115431f863914e227244e08a0514e206e451d8379046e50941d782a714e20f1c1e28a87151a11a455b80ff04f2085c90a4ab786f2097a546c10306f208dc5464a8786f208dc1d789c9138218e431886c3150e144c0818a8d82122b2c13c4a87900200b43218ab72236394ca8a8366947718fc31c8704854f509453889c91382115431f8639054e28161d88705046e03d46d5827925f6159c1839520854f18fc31c8705046e) (ReplayFast.packedGroup 6 0x348c6d141f98036071c40288030846105c73c8e1b0d0e1984323409f9cd237c404f8da303f238ec4898d7b111a453c24341f98036368c6f882e906b20d7c0f98309100a200c0fc82cb0d1e127400186b714fe191a24ec1f308ff000411441f983e600042e485cf0aee45ac114409f83e639a40008df1013e2234448914f121a07e49438e950f9619f41758229000236d48b585450f2a18649518321821234fa0fccdf11cd2027c44988d9112222c4446914f1c760c8423f8e8d090e49cc0fc4487800236d420e8423082e395c73c8e1b25a634fc0eb8e8489070004401880118e24754001940c864307cc7348df1000236d42e4835906be173c74a830b0ae60bac6be8d85055a0c8223fc1f310a511963448803100243fc3df85450802108c0018e78813f027c71d867f0ffa07e60818d66813f4a1c74a867d05d6196c0fc809f1d1901ee70d8e85000236d41b185d306a2170469f8261094a0954629404f80360e9c11b829b21d64f740c08361009e00bc03d94a0888f0d6c1a682d687ab093462440c580360304aa440bd8036031405e43cbaab22e8a1e4c039187a02321e3c01724050f1623e84cf098a185c664434386860f147a184831e750f16243848920b10d0e84b8f49090a41a219ccb772b562de217ec12521990a3e98d90d5230907fe41f81f586de06720d1c785262906863fd84f90bfe245c4b188fd102a204c2aa834307a900b6301917f0fa1008e7b389188037008c14782fd0352006c0168aaf154500b617e81b1139206a4147801b0c6206842bf85a90b3a00b407a81a30c06246441483c9078a0f2c86681250a821d844ef41a383fe27ec4fb84c90c0e245c4b1939313e500b60d0857f05fa06c44e493a30059068600d83c905fa06a414783c5079631b429d402d85fa06a4147801b0c622abc4d7401b87920bf40d889c90c6205f44ef87ff21e217dc3bd8603122e0ce40ff82fd079205f44ef87ff21e2068c0d0913b051e06c431886390c8617dc3da81a9078e00b400d83c5079624644918829107e202c09f854f0a7616cc223888109ca09f40848469043608040fa904e888f008c50189e908fe0e441b583b687932454147435781ea0eb489d42fd86ae2004147802303fe0bf40bd8a8f0bca43c44e485f508ca27043bd83c910ca1cc4303891721b2268c4bf89b513a20e3c8c2828b033226344c380d726a50f261e489a885fb0d5c14780230372111c24e82fc87930d5c400828f0046256436289c9037227040bd863e86af0a3c01181ff06ae0f242bf859d0b3616644e481b913ce17ec303891721b2258c259897f13ae51e498780d72726266a2fdc4c10f9a2a2a1e4c9e712fe008c22381b9139225641ab83c7134626a41e4891710ca1d321e4d0d912c6432c4ff935886af0f2414783571392169436289a886af008c2fe83568793008c2238357837217ec65f428f86ae0a3c27889a913be0a3c1ab84f10792311444289c90982252c30086c70e9e25e2442c9df051e00b400d838727f6051457347c986563ef23a7c36f06ae23ec1e489c908ca245c48c8963105226ec0c48993096602ac51f838121f11b1e01189a28c1f12c499d428f851e0d5a1e4c35703fe111c309872a86af07fc1e4874f088e183c30583570d8d1d3e4e483c913821d3c01181ff134627443e4897f2a46035c4da80e3131a0a2c9a989868f9318c41e4c3c90362279c22381ff078e27444bf89b50dc2221486b84af211d0f2601183c913451b561d6930c8793277c01187c9037217ac4e486d50c0618142bf894b09820f223e4c9d1139205f44ef87ff13ce0e444fa85e721e217dc3e4891712c627b2503c83f074e282418a94989403548c138933a93fb17c440e43c9878a0f1c23383c90c0a1cc4084849e93eb1cc430286d5922e258c36a49af959a27f457a474d8e9a1812432c4e50f991f461b787e28dab008c4d189d113ce52344da463183fe462a2a7c0231346275c18e899280530eac4114023804606dc4e481af0c62181448b8963135e00a42a78af5143e476c7028a628a9f008c0db89c9035e18c430289172252258c4d7802903fe29d42a78a211436476c50791d301ae27d450e454f804606dc4e481af0c62181448b896321b226bc36a854f23b6461456746d5804606dc4e48631005238144f3454f92c629942a78a8c8c63008c0db89c90c0a245c86c83a5138200a41bc81ff0daa21941dc82ff198618c44c691851369008e0118029036e27243988a750fa127f698d8a6293eb1b8499449f1873e27d24d7c02313a108d61cd823492cb0e9488d46318742442a289c0cb04b10ce64b184b283cf13c49984023804618e4014837903ce5344289913f03fe0ce435e872d021e08b2289c02906f253020f8c611261d079e4ef81b703fe4de439585e3188a32aa014cc9f036e27240f3802909d613040f88601123220a455b898683e3079c01484f1129500a64c38c9f0052079c4ef8513123220a431883c700360f141ba8ad3030e049453d81f1156e13944d4810f049a3b2c804841b1ff9144e0f384c1036e18144e44029836625e42898029036e27244e08c45135100a60f3851303fe13940148a4f06f6448c2dd917a805327440d9801b005203540db89c912ca2aec369937a92cb335c4d7451383ce144c27281b7139206cc0f384c11296180448c882912f2)))) (q (q (ReplayFast.packedGroup 6 0x36d474a8e790ca22484497914f006e07641548935241e24b4384866f0afe000c03084a72532361417190fd00aa1df489e87ef03560cea03bc003000236d410c8dd725864ba46b380fd1a7d019e02b8e9500ea39e43e3866f000610ec6878077249e47d47468e851ace187410c892d1bae1c24139806703f501d640288030cc2350c8a0405780ae01c63ff8bba80af000c02b8e7904ce39a434792ab100a200c03b8d431a1e19842188e1a80af1a3c02b92a91a1d015e9438da30006099c73480011b6a00dc02f843b011e210c38480570f820b341658dd705c6532a02bc00304ce39a49438da3000236d401b843b00be023c90789350ca20ed44398dd6801743f46c24003800601c4000822e8007002c02b8df1000236d40388d0f06a20d7c03a8e6900063a540418e9105b21fcc1578733193229dc4a98495084a375c70d8e3b0cc215ea041c01b00063a540388d0f00ea39a40008db5006e2014401865f0106191c46586871c7617546eb408380063a540388d0f1be201d4734800b00ae00046da81c71bae0bac4a98a7f055a10c46c290fd1c35000e00d800b1be200046da880510060d441af8683093a1adc3ed80030c8e3a4416c82af14d101d600580751d2a1f8424e4075803637c40008db500e2343c01b880506be173c03a87e71d224b2443f87090126375c0e3921e80eb006c6f884b30016015c0388001100a200c1a8835f0a620b6464c8c8f14ee0bac1768dd71b461a1cabc86471c76198410f40579be21f0402b849d1d2a1f143e58e910a6239a202bc7c11be2000440183510ffe20041af8e790a2e1f3c42e8e691d221edc883862b090d002e03a80831c763ee40058e7900ae145c42e85631cd1015e0388d0f001639e403a81c7010638ec2bd80011b6a37c401b82e30ba23a443328e1b08663a14349809f1b46017c02b409fa50e55e43fb8bb8801701d40e380831c7615ec349800b1be200046da80711a1e00dc1ac835f0cbe19847488e1b2592221c467900d1cd214ccabc830c8107006c03a81c700e237c40008db5100a0d8c401835106be020c73c86870c8e197c330955f1d22087c742825b055e093c61d408387ea01d46f880011b6a01c46878037100617241ac880106be173c21386510106368c18686551b4e21143e0914f218e11fc0ec4083800236d40388d0f00ea0c1c42e8da680eb0b8c6f880011b6a01c4687803706b220041af8dd706160c249438e3b24862234449914f241e4b248f38e911cd211fc2b381d9242e194473c400b9be200046da80711a1e00dc1ac880106be002c17180750106375c1848167010238ec921888d1126453c90792c923ce3a44734921708fe522473c4083840e002a03ac35906be0c2c03f830c801737c40388d0f100a200c2e485cf0016020c03f8e3b1b4601d474a857d05da154c651820b043e109c6a186611cf101d60418e3b1a1e00046da8805100620043488d430f6e1adc3e08da71cf1002e00d805b004237c440285d306ca17242e08dd700ea3a5404f8e3b0102002c16591a11b4639a435b87f90cca0ba473c83111c35027e03a8e951bae37c440288010cfe027c44990ed254209946d180791ace09cc40d8e8c813f375c33f80751d2a37c40008db500e2343c01b88031002483c46791e71cd2027c74892c910fe1c2487692a11b4601e42b38d670f7e09cc3448e8c813f1ffc40087dd220e48d424e850f1c3610fc73c40759be200046da80711a1e00dc6eb805b25120242038cdf106c617241ac835f0b9e027c038807500ee01cc6b382791bae38ec6d1830904d60ba42418e950afa154c639409f9be20d641af809f03f212cc1dc854f0fc20874185454f9be2027c0fc84b307720874401835910020d7c18583090d06241a298c00110060d443ff835f0a6112ce0008db510061ffc15482af1d221f9ca2543b983f2027c000835110061ffc1af83b9096614c632f885f289512ce24e8e951be200041a8835f1d220b6410e8dd7094b1f141758c8e893b200c400940c877307e404f80011be20d441af87e705b2006c3f08e95100a0d7c2e7821d243e19b46eb41f99be2027c0fc847f0771121e8f2853105ad11fe0008db50ffe0aa415782ad1d2236143ee9304877339e404f81f922ba38ec33880011b6a194423f83b9243a386c022841903b2453c497895d1d090ee673c809f03f2457471d86711be200041a8835f1d220b643e783b91932107c72b447f9cf2027c0fc915d1c7619c4000835106be1f043ee83b905b2395c38f841f0e5e325a0fcce79013e00046da8df106b20d7c74a885d03f21fc490e8e1b08fe121c186849d22a638ec3499578893b00046da82a9055a3614023853123ad121e90e8e1b000236d41b18351093a36140238531090e0aa40a281191d0a096c6d1824f05da2ce2243c001090e36d224ec0011b6a0ab4243d15310e638ea0fcc001045239e474a866f10ba21cc71d81f9077300046da86510772453c497869f08971c6c74243b9800236d4974810b1a7d07e672b871f083e1cbc66a409f813e375c439801b038e39a40008db51be20d441ac83b9100a0d8c40185c91002173c71d81f9090e112c2b98691218e0c1c323821d0f821fe43328e791d0a096c70d824f22a6311c18b8c4e889739a471d81f9090e37c42258e950f961524a7a8cce890f38ec73485c90b9e) (q (ReplayFast.packedGroup 6 0x102e263932887fb1bec41243db8402458a1eac5fd07aa4bb45e343d5899a134c5df43b98f4e48a21dac585285d0d9667f819686bf08fc95f43598a1205742bb43518f5a1ea403c4321815643ca188c36f08be1f42180c5f510390bfeac4918485d704b429042e9806e01844629298831f18d4195829b0c6e18ac0c742e58f4238fa166c07d228d0a6602e80330111045e08b82e5053221840ab42cb8f763dbc3da401b8036553213dc01b2621099e00d955484c7006c9f3421f80364f1a10cc01b2a3504c600d81308427006c3aa42118036517a105c01b256907f600d821083f7006c7f741f980364f3a0ebc01b1b59075600d93de83a7006c94f41bd803636fa0d5c01b0f2d063e00d87a482eb006c908413380364eca085c01b276103f600d93a681d7006c099409f80364d32049c01b2285023e00d91ca8107006c8de407b8036460a03cc01b0c8d00be00d802e80ef0ddc6444075a28218d423d40738072106c32940718bea1e7c40e406d8a5e4582033c83f00af0c5ca48400b800233d41278d04800701c402b8e79001638ec001806d00ce39a2036c003001638ec02b8e790436375c33f800b1c7601bc03880571cf2000c0008db510020894687821f006e108433088b31cae25046c28d3f049a01b443f870903f648941328e8d0e461c1a036c0011b6a200c3ff8d5d03a63a4415486a480cf10941128d0e80af002c71d83bf000600046da81bd0b9220042e7865100ae39a421180671d1a01b474a85730a921f1c6698ccf07fa0cc437086e70d3a328a036c0671d1a002c71d80571cd2000c03682cd1bae002c71d80671d1a015c7348423000236d432889ea80db108c33880011b6a19443e087df0d463a44497892d229e46746ae853524e636146d18d6702320c0403c888b02de375c2a28219127e343a033c00b1c76015c73484230ce2000c40185c91002173c0338dd70d1a01b486382ff04321f7c3df8d0f1d22151449f9227125501b60058e3b00ae39a421185c90ffe173c74a85730a923342033c423000236d4328806f00ce3a5449092272471019e03780011b6a108c33886510d12165c3e083b503fa24b4171919d08c9015e0058e3b0ce200046da86510d2e000c1b1880306a21ffc40080570fca0b346eb80671a1e01b420c8e1b243a3a44742825b0e36093c03990ff05c6490c4468709229e24b403a81d50d3e36143a4852f18c501ce0008db51d0a093c1b1835104b6375c1ac8e8d04f61c9c1368c3880db000c02b87e5059a375c0008db50ca2002c71d85970d1227ac74640678006015c3f282cd1bae002c71d8671000236d432884270b2e1a247468d591cae019c956893e80cf00046da88d9126a19a43878e8480af015c687800b1c76109c33880011b6a019c225866880cf109c0008db500c600dc90940579d2a000c02b8219001638ec6eb800300ce01b470d80831cae042c03d406d80e600046da86510d2e487474882131ad6222c4978119229e01d46c240679bae002c71d86710d2e00046da8419083e386c72b921d0216084c7428d3f020a095438d8d6704d6103a02bce95001638ec0008db506c60d442e4835906be173c6d1857d0aa6015c6eb831305e2096c742824f1895015e10c80028017006c02b8e9500062014401835906be002c734806700da39e434292070cc2368c10d86471bae0c4c178899680db019c0058e6900ae3a5400180011b6a1a5c328866f00e201dc6c28075229e24bc0368e570872343c90e82130e3e1a7a036c003001639a403380011b6a194403b8d8500ea453c4978883127a015c74a84971d1a023c24c806d1a7d023e33786971466084c30e8e8480db00046da865108fa3a1412a806c80ef00046da8067001639a4417852f0c5620b4742847d00ee34fc01e825503ae47d44418d6710a205d203bc067001639a4297882d00e2126472b84390212343a03ac0011b6a010440187ff03b235741548e910fd64782033c00b1cd2015c74a8e1b00ea019c6878077011e39e4049840b1b45024e075866f000236d432e80450ffe21149079121229e24d41ed81d91ad61a8c28782a91d221f043bb408f8002023c6da407780ce343c03a80011b6a386c0058e6900ee39e4047d2071b46017c3818d1880ef019c6878e5700ea00046da8e1b0cba01140058e6900ae3a5433784d90e3e4af46eb89351f72483c2b2808d00be368a033c0751c36019c73c80771cae020e0008db50c420c8203bc0011b6a4a9c0858e8d24da34fa03ace1b000236d403a8e79086610ac6878e57254e3a340858d3f25521a4c6eb871504da0f5203ac0011b6a386c32e8045001639a400180671a1e10b472b8e852b5a221c4678613031e143c1ee8489021a34fa033c2250005002e02b8e950b920d641af85cf0afe002c70d80671b4615dc2a68fb91bae0c4c1788ca3085e10c473c84511a1d019e00580571d2a019c9668e7880cf00046da8e1b0cde1f1c217826323263614497811911a6013403d400b80ce1a1473c800b087610d42b88d0e8017015c03386930d0a002c04080011b6a39e43288dd71d2a2484041892f125a343c8a7870900ed002e74a8e790f8e375c2bf85c906b20d7c2e78da30aee0c4c2a682f1195247e400587ee80cf015c74a80751cf200046da865100ce24844968709125e453c03b8d0f006e1c0c48840838002) (ReplayFast.packedGroup 6 0x4852010c5ef004103de07c80f7005e0844a7d46398d7a012611680490451039e03280a101cd0a86150937c8c67045469546318f360a8c18646258cbe201a24bc5a5092d188600b801302dd18760bf809f06c1186611b8df28c2f1cfca3a460d89a6550a300c3a7046e09e410687ff070a17ec04f817f293d17ee1c290f88bab0ebc41045d3863a11922e8c4eb1129165e1b58596804f178401343b5872a0ed22e5c12d18f516fe0be92c686a7010c34a430386a60c0a29ac5d90a69121e2f1848686b317dc1ac43fd875e0ff2235c41f08d507e61aa81f8848b0dd41224597862e53c2179c36b05e5075619581d4857b000415e41f986c607e22bdc5f522e20d7c1a845138bea144a291c2a30e79144e1a8882089070e949c5447f846e498a232c9f90c0511461c2932487b71ffca7743a38a46276a184c3af06cd0aee1c18512857339bca3c4295807a24da125c0ab2861074639f840e839f0e1490a41cb825a0c7418841c98b0254ea0e3c5870c05071619483da837705dc45e88bf10c620a41258ad281b317642cc85f1004313cc30a40198b1254ea003c1c7038a00842418019000e0cdc3f4822b0212276c1c3857a800f00640da81a90906008400386330c8a07243ba833b08ca0eac1d381cb0b9600640d4897b13a6001c00c81a90392120c31986450eea00841c3833b08ca0e241d583a70396114418a83b7117a4364865819900ca230c45d88bf1146258c39f81bb061226ac2f48125131e260c4b889e313120ae415d9359102e1e043c180d9052a07440e786e926b90c2630284c513610726003899f13b600842418329003206d40d483150ede07241b689828393165c1db88c31176274c4e28297136d006600c89d3000e120c39f8021066e0cc44ed8761133e263c4cb8975081e26da00cc9db061200842df83290032072400381b9130626f44c78a7913c617c41d5882307461bec23f45bf80320c240e484830042001c2cb85bf0ede25ec4cb89bd136e0ed60a983b48b7f1f0419d42c986de16fa00cc1c90f82120c01080070372006416485948a2f51e4a3893768057219c8d440198c66006401586450ef204fc28b41c9800e07244cf45cb948a0a1452e44838612120c0e4c1c908fe260a2e4c5e7100d16fe1db9431117a230c05590d91176066430280d7098204422cbc38f07162842241c30900420c54241898312f60e3c00381b912ea39ec4d585db100e276a1d1c3a3139914d62f785990c29145e2cc85168393071c0e483ad0a69120e7f889da88a30dac1b68a268613001c4cf41cb942a2a94529828f152905ae1c88f63299100860109541013a26920b4c5eb18650086aa084130396001c4cf89d3130605ac01089c52a82040c0b4859306da265c0ce88c31176114430341698392165a010d5410042040c31d94d30c661b0c0e4802b036a06c44ba897b0612165c0b4430993a6072418484830636265c2cbcdf308fd120e3bf84830f62278c3a887d0890718ec32287b708be11fe14289888613071c187899706360a144c4827d0df650644f1416b93a6008431d802b0c8a26f423f81b102d625ec18489970f760c6c3c581531f8511fe4e989bd0b16104c0e285b3138a19e4228c4c913610e8e4cf828b1305072ea6986bd2a82001c0e381c9038a042408781030746072c13c8df32ae6120c82290491fee3dd43128f388747040c00381c703921f6c1d184510b2e11fa228c00708a206e497d94dd0395120e24189968747040c0848007038e07241d18597869209e40e543a38746276c2bdc019005629f21d1c0070ec62934550828b1399072e0e58a2314a60a2c52f41cb839628bc1448a4683970a141438a9e800f0e8c19989db07460714003834903960b5c16c801900561dbcacd457192c6218c13488168747001c1d1897b0ae2001c1d289e28ae3001c2cb8007073e15ec4cb8389131e1fec0bc85708af7071c0038967071221d40cc80d7071215ec40b4597874226222bdc27104da3dca2b8c29329f2260a0c5c86f0315153e36b872a804f138c96f4007800e1ffc4ed40078032072401081cb004e276c1bd846506ce001c0a480d48a93094c1278f308a6b03d413c45339fea093479b45319f223eb41578f8e8a470e14ab4452182a60d9228bc5d90c8218ec31986450bde140430a853b09d213bc00d44b38bb2169c30a445193b6071c010802b03961774259857f0b42145c4c789bd09f206d40d8897502d625ec17587650e7e265c407833108a1145e25985a7136d12ce0da898f003200ac09f84b3296a25d44db85170bba00842e5812d0c7606dca49899f10ce21ac1c790d912c623e42908615159217bc4f18197033226f489a89b10a9615347cc84b1103114862ee87ff0c82009c3068f6b09d213bc39f847b135626942eb83cf09ee148a28bc12d0bba18ec01081b72926267c433886b071e436447c85170c2a3e7c2f78199136244d42578f9a8a2f3dac27484ef0e7e26aca6c89a4896706c44bd449d89c2185224bc4ed0c2912562ee8e2d09ce4d22243c76121b9120e4c78317133d11fe00c802b0396071416c82d70ed20502232c17b0ffe0e1c87d43098c76071c32281cb06120c3c1d587b488bf17c49c3445186920c22225c44b104616ec2e39123069a1b32225c34906aa448c2df86cc887f074c8b443018f5a0c02207c31729fd))) (q (ReplayFast.packedGroup 6 0x273a43bc37b043121be359872e90cb178c03d88068b731a8c0bb83c307821fec2dc4411a26a104403e8daa8a471fc4358852300f11e8e10987f10d62527403c42a38f424dc42e282a302e247b437b86f3297a01e2151c2a31869147e5688a730d46524c096886b11f2147a3ccc7a30f3201e242fc23d04212176193944290a7178c403452186de14823d5c3ab0f562092416c0b7071e50c2283c5072795206e411834922452036149831922251fae379844a8f6f4b2c28085f91b561edc2bb43fd8f620ff23f4c38314091f9686f84be8fc317dc09981a68d471a8c4bb47cd8f9a26e23efc3df09ca569424f47a592fa2054987877f13321e94a8247dd8b1226fa3edc9b90b1e27523e7c9e51372120c3e6c581137d101e20380ea8f971f2c56e858f15a11f2e2c4858115b114f62f285010a79147e1de83c30a3d0c0637b83008f8b0e1c0a447bd8bea14041d881332596069ca8287b78afa166c97b453d8b3614f23dac3b10f6251123d2c16512f91e5e86f81988eef006c4e3475587860f040bc88ee8e7b1bdc038470f9c72158c73340ed81e203b401746a3a6d227722c8c3bd07860f0470c8e1511dd14a6957853724dd139e1e183bf0aaa12ee88f8602803706dc00d4495a6ee10f625894788037006c4d042e988ee01e206cc1f51331013ea0786c2803712544d381b112fa26cc387873d009e03644e784e70036162c2c882e881b3013c2bf873d097627942748ac913b9013e39e801b009e13a406c89cf02f21f0434d84cb087a14a435188dc887b0ef41df869b099610f206cc4e90eaa279422f8777137e03644dc477787860efc1e0898b230a038c43c88771076240425f85550dae1dfc4fe4755871e006c3aa82e88c7f17bc31f42e9937e14d44dc404f8e7a006c1b7838f13ba0ba43ff8875117e4614027898b139e117c0a489e5070205644c8404f833a0a2c1db8315063a0a244ee8999130a26444c58385009d006e4ea801b135a176c27487970afe2ad43bb89e48f2f006c4d684e90bb60f0c1df81b112fa1ddc4f282e5156a26642d08715137d155e40685568eef26cc0d8897d0eee273c00d89ad09d20a3c4c589dd29523dac3c1c72b0ea605d23bbc495134e26cc25dc4cb09751d3e94089908e9b0144870454d8a9a39aa39ec01b135912ee1df83c10e9d00ae20491470c56004c1f7401b8036273c0d8802b0be24e1c3a6873d12fa26cc4c584c309751d562c5877687db0fb41f5801324e900ae4f2870f02ee1fec01589dc8e9b0e341c78a0c803712544d384d100351cf624a89a680371e0c23e801b0afe05e424a83bd07860efc1e0873d114223d446e88e711c6122c3aa871b097210f4555473d8c263952336c7fb07860f0439e44bb81c612ea00dc9ad0cda277400d87968a530ef41df8e1f1bf2494c720401b871e006c294880b076652d419d45299592041c08787a5092a0ef400283bf0a52386482b90391dde3ddc439874d1a3e40823d2c34f267d006e24a83bd077e461c99f8e3f069e4c7400d90568cdb1e5c0bc8495077a0f0c1df83c113ba177456484c10cda386445b88a111be239c14587550972448c1c28a3c8f2f1e5c3fd89e48f2f05e41e183c1116a22dc4b688df0eaa4ddc4f24783836225f224ac1b109291df62ee86148ef705943d8950485d71d24175477787860efc3c2890326691dd609286e98156462224ac97d13ba1ba424a84ef159112ee1df83c10976066224ac49513c91dbe8648078892b1ba40db89dd0ede26b4a7987fb02f20f0c1e088b710ce12544e789a10516261224ac149092a0da405581890e1d1dbe4ee87fb02f200ae1e183c10e1e4d5445b802b13091d561de83c10e221c5c245474fa91a1b84475474d82f20f0c1e085b910fa065a24ec5db09391cf698993368e630f0c1df871582a6155c482887d248d1c3e0da89768dd315fc2d5859f0b4a26fc4ea89b9076a26641e183bf0dd2155417488fe8e070e1c99f46e98efe1e1471f89e485d30f0c4ee85dd11ee0ef428e873f0e9252144c842bd85e20ba212bc25705791b36366906f0836422a366c433084e415a010c5a100410ae686c896305711b1e0ba93e88d8b08dc53686a581fe097a351c3c10786228234ec3a727091a5618d831916d91a465be8317174d19e635681dd21a6500c6dc823b0eae01e2294c66d003717742f888012246201c1a491eb0ed61d6429492f90d121b2400d466d8bba19b4a5e83ea8cdb1774891880706920e0433287bd25f119a637891748cb740b41788fd28cab03d413e450396de2c0c0968bb081ef1cf428185bd0b9a128c9734007800e03da300c0070c011876003861c8a27001c289457b800e15ea21fc007087d0d460038350831f001c0c7404f800e013a05ec0070179031600380c48ca7001c4654267800e099a323c00725c9086600382188263001c0984213800e084a108c0070421082e003820a83af001c0eb41d5800e07520e9c00703a506ae00381aa82eb001c0ba4645800e310a099c0070265042e003810a81fb001c07e40eb800e03aa04fc007013d024e003809280f7001c03d4079800e01e2017c007005d01ae03592448c672e0c59c828516a5009e01385cd28d50e8e0208632800f0e8c00346439176433a14ac0a10cae0a52320c0a10529125e2ec84968c7f14042cc85768c770eb41ed40f983c2) (q (ReplayFast.packedGroup 6 0x2d542058bab073619a2375c4f10dd5102e5ce8b0117361d0448c882923522cec1c2893716aa2e743a08919105246a459d8ba50dca245c894840b01ae36ac0ae8163013e4bec8c587ad054124de4a08b6d003624da0c5c37502ee0a4c0c549a78c224c6a4d2c0d7265121e62ff86e510f1268e5c18787174d26865a5930f1671267e3c395349337505c3b38078933304c40b447b782ca1ec43db484181ae052c42049978dc6227215ec67d057915d62ba92d093271bcc4c6471b8e3642924c8c6b500f119fe33f8402931f15d41bc8ae4931b0e94289498b97122f5c9878bda8e0f08ec12d42818e0e34bc1404989a24620242f193a0930f20345f049858dc22d6a4c1c80113dd25fe2808a6092fb16ec918490786b6048c047453b8bea4ff2023c04b008e14ea150c9070e09057e0af82a0924f08b4493822692a317d44a891312a3925ee9668572823705fc08d497996ba16345ab497786e630524aec58d156110be21d842f1dc91f665cb8be7081e2c523e9c4d304690bb63e982ed0fb11d8e3b1895d157d25d62fa938692e30b6c4aed483231d1d3e19b874e92b308eca1a495386fa37224a7c77111c9252e2808573010248824a3c391071a32124a0c5f7076220848c5941f0de60d4249fc5e704cd24f6092946c926f524c5cf492d9bb20562495cb89101a2f3a1fec5f507f903461f480d10941249e33186c28c7708dc31d4921993a30440fa8c90922b05fca2a4309900208dc1844913871e531a488d42b27c1242e33e865d0579241e11d825e920b07f40de49038b1e2d7247fc8ff0d222e0a47fc69111f72e4c18e8b6a91ef12c430248f58722245c9df892291d716f493c453da75a478c29e46bf8d7e4d3a348c6950d21239e1ad923c8d9b0a6c18942cf8fde0b3c3fb42c180020b02288c6cd0a2123961f395a0804b0094284930680af0dac02b48df9806163c5f348dd97ae163c5e748d9984e163c61548d38efe519413e48cb83a636ba462c01f0026051245ad30f171922c61638be8915b05d439548a18c4a1cba233c4e107be1694233488b97da0c745bb48858c3609e2363c95f0ebe1d4c363444b8df6112c9c385bb297a2202441c75f035522060d5958e90f32394205401182ae47dc00847518ea207d2033c92306d6019a41ac37303110f8e1f184a090671f343ed40e78d7a1fc2002c00501cd18a6002862890570014a514011800a0042413c00510691f7600288268fb7001448547cf800a249a3e6c00510651f2e002882a8f4f43648c28bd08f4b1a6c3eb47938bb613842d58ab48ef70cc4a5547778c263c323aac61320d51d3e35e91648e970f7c2d9957685974c9c16547319c0a2d12387c5eb26f11a8e341872c8cdb1af40ed8201066225a47b546658dca038c8c290df0815189e2628473230a038c37893228c4708dca6f8df30dae035c205461b823e16e603f816e8b231a243ff8d2f001a373414d946e8adb535448c455582ea09fa28fc4c50a3b1bc4aa144e7899a1b84aa1443d87321334208c0e32a590f0e14d832927dd0efe98790d103390ef63f68e7e867b0ccca2140d9873a50c4714956a801f178406283e9236500161df83c30ada0efc2bf800f000a0ef43bd877707860cf435184110c0a248c41f80d9134110463bb89b3099a13141de83bf0eee0f0c2c989cf135a269c08589dc877b1ddc1df83bd0fb50fae347841087870ef44ea43c186a21ef21dfc00f000a1a8c3bb817707860efc1e088ef23164bec71c86890e1e10421dec00f000a322c1f5833d0eee10f428e877f0a3e0ef454c84e71535147e3bb8a8309ce2a121dec6a306de14743bf83eb077a1ddca4883170a3e139c5378dcd15b5139e2c084e68a3f2b846e68a728a3b4bec002443da7fe00121f5d4b513b90ef64ee94b5000a230c45d8c8b0eee1f343014005800a25f219ec005035e25f2002c00513b9006e2fa85010bc61ffc40391230ed60d241a785132772208a002c0050766064c3518183003606e2002c0050bc64de44d0400f867a2792002c0050eee064c19e86a30306006c1df800f0eaa16447338e39088206e42da848313c90cfe1c294f307d61994404400f83261a8c0c1801b03720cf43bb87cf0fb500163bb8005001e1f32002c005001f10f40c989d50d46060c00d94fd0371001635187770eaa0cfc30189191052061c47b891711fa10f419e86270786188c1df851f0e6215543c9894f10b6251c00294931371001631383bd001e00141e1861b025e1d2c28e451f8a3e373456e443d8eee1f0421e87cb0eaa006c2d78e66887b064c35187770306006c2b68755087a06e22b6c7dd0eed10f62f183bd0ada38642968e66867b10f41e183c10eee1a8c9d789670e9e20543bf833d10f21fec0bb88ef0afe16e443889b9292616344c889a7066a22b44e7866d13651d3e19e88790b7221c4351877707860f043fd817711de0e741cd839712fa262c4cc832f087a26e43e6949302ca1e9c3a7443d867a21e4a7e89dc867b1a8c3bb83c307821fec0bb88ef0afe16e443893af12321f6c4ea95870b2626fc4d38501087a0cf40c3812528d626cc3a089ac887b1a8c3bb83c307821fec0bb88ef13aa4ebc48c9587137e1f6c302857f10ea259c40b87a5087a26ca43ec76928c121e64d087770d460f0c1e093af1232181426089670722205c38b86d70e56) (ReplayFast.packedGroup 6 0x6bc0d9872312060e6c99d86d727d11c8ea7e8dcd16ae2d745a8895d15f512de267880884df092c137801b18ae0afa162cb570b262d92137c01b049601dc13784cf098a2d5c5de81af0c06245c15c8c2e84df0b1400d8281049601dc2fe826f18ae16d2137c607122e44a484c8107021a043c7c08f4b1e1a09bc1388033216e4cec3918bdb216a42c4239884b09710b1600d81b300360a04125807716d206bc38683b318ae181c48c8829122e258c2fe85b52132041c086810f1f023d2c05089d71e1a01744888873210e12dc4a282c5067e0692488d55d20591b2e5de858d17cd07b604f825f04ba08ec04781ed00f10f1660991a918990b0e5de83cf17cd0a06125807700360f14365424b8502092c00d81b300360dec4ee801b00ee0a0426084c507aa2f6c16188dd0c06246441482c507361aa62a7933a87132c1c8d48b4085870dec62b937912be23742e1872b0e5e1b5c91586a90d664cec385877907122442140c0770502275437582c2850301dc00d86cb13b60dec0d7828113bb178c89149db803613c40d780770c0e245c4b190d91206153c4ebd33b26ee24961cd8b1892072f6c5b4918516651b2e0d782c2858b303c8d48c3685870b0c1628925122e1d02162c96321b20b0c492918526362cca161cb1916b62d8c7458b68857f4a0c5dc858f176101de03b801b26f217ac2fa83a5104245ec3448c57230e120c15f84cf098a0f146658cc7183232840b2880d19290afe00d9187074a4de42de84830bea315c2fe80770b6a25448bd85fd0b6a006c1d981af0502426481684f50e46041c38690b124c23e0203bc07700350a0646e95310c0a245c86c89d7230a240a03bc2810bea0e9441087a926f2170c8bd8c5709060dec3ff84f100ed0a062fa917b050221bc4c942818bea0e9441087a926f2170c8bd8c5709060dec3ff8077850218b436595930ef20d9c16182c5057e01da4ebcbd7165e46145b2492b92562dca4eac1af0035273634a8b828a430e5429047df8bc21f7a33cc3370cf10b46262932885830b4416048e786fa239a4bbc36b12ed07161d381c4831f0e9c0c743538cb20d4a0ddc37503750d961c78364834316040d04041808234aa26cc43909b1008e5d68bc116e22c142c68603025a008a419c38b1721077e1b6836b06de2d3c5c088331629006e4e68bbf139a077c00d84c9175927360ef84cf003620262628bae8037202400d8bca82cb1fac0b2480983be13145ec801b803626f20b2c38101fa202200dc01b02ca2f2a00dc1650352006c6458b59177e2c145e6931b296a259c5e08dcd1399006e0b2801b177d26de1b784648037077c26681a913aa13045ac8bc9178e2c141c6836f00362f34378933b24fa163c18e89ab9782202c5b8401b8bfa0ec43f5801b0a26163c3158865178105960b281df061b13145ec416582ca077c125c6eb07a905963ff81df098a17dc0be89d507aa2d6c5eb838d03522c1c4d889ab070a2f6c0b288dd0a02178c40585d716e626dc18e824b04bd059601693a5063a2e245b981650619236e41388da93ab274c0ef401b9916461c1d887eb0a2619a447f833b0036411c43785b493a72e6c2628b9c93a3266c19b87f0939f2c548d48b4e939b53545b8494da3523142419c0cb129a3fc21e9c0cb0f190f461e983d1106525364a68168937f057c05e451d851e2efa186c29b1b8a07741948355047636e418687b301f9077e4df8b67137e14740ef952f1393038c5ec49c7822a00124e2c28917a9077e0ef89bf166127061428b16937f077c4dec5fd135126de11c823b08f514765aa81df0a3926a69b481b88a3b2e7458f841187321042205c28904d30a145a441df84d2077c5e542698816077c0d4851d04d226dc5b342698a3a2d9c1c682690a3e301228ec51d126f2d9c490c285169914765ec8c8b16ce30043a08917225224dc491883f071a2504a6393f51241077e0d489a90816077c5ac8bbf0a3a2f320efc9a90816077c4db89bb96b61d0448c882913732cd48d48afa936f26c428f8947850a2d3a0efc9a90816077c4a38b5b04d32c1c5ed817706de1fecaa1860504d2245c48c892310c620a441f90cd2ad60edc05582ab27ea2dca492cbd5046a2f6a0efc3851352102c3a089171232248c414883f03be2bec5b4817706de4334ab587fb072254d41db80ab0efe0c5412f823110c60aac1738b51124a2d4a0efc741123220a41c2851f162a4334ab581250156097412f81df06b60d5411c87e102664df407649b585122ffa4d4c9a9081609844d9cb5b13630a145a049a993520ec4645840b13621fac8c3918b0a264b8c33488ff067641140878723045926c64d88b5883ff07fc49149b185122f1a130d18b0762322c0be8385128226ac9ab88090502178c36592e127c20b0c13049af86da06724d4c40b26d226bc3a08917225224dc9718923107e229c1d88c8b13521fac97d918b0a261dfc36b93290cd2035c47f833b1b5640740a5863304d6225c5a849af8e82245c8948937124620fc9b48c8b081626ac4d4c9a915f62d4c0fa8b64935725041d887eb04ba257c3338512935326ac4d489ad85122fea4d5c289172126a60fa89a585122c3a4a0c3b1018e02fc07f87e083d30df412e825f03d207ac11c823b078124de2fb93fd07521b5c4d246698702507216fc1e505bd102e0d48ba9173a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c5a594c7166d05165fd94c716f5014e47d8605123a250c48c88e1122e2e9c5d28b9d167613dc3698721238e1a5c34d80ab04022e640b4859b013a0514029822a91f71814491883f123220a448b90d90f66077c47d83bd1676432c4ab81f52a5e052c18a8b3901ae52aa47dcaf905162c02434cba910c32ff4124c28b1699091e00d811709fa091c0f5c48300360f541d785f503d6181412489191236461c8bd870f18ae2594414883910421bf40ef83150f661dfc4c686690f020ef4584932d15f91e0657c8b39166e20345a141eb80360d8400d83d5036608dc3c0950f0dfa26340f590d28f03181448c882916262dfc41a80ab222913f600d8975022d0c860ef8b01033a2bfa0efcb4b23522c4208bc4fd022e006c0ef8bab17fe134c73f952f1232248c06b8829107e0a2c6028b4f0c0208dc5cb805717020c8458a80cb21e50c86190956a83bf045c0ef891712c613f400d878110c221a49a888fb12c64d445a048fb85162e72434c91721b251e406b8b49174a0db447a83b9172121863c0811703be245c4b18e6b09fa006c0c889a113460db414588f517211ece5a491a9161d1e0608b81df122e258c9bb86d721b251e406b8923107e13f400d937322760d2464389630f664d445ce8b070f022e223d9cb0f174a2e443c0d47b0fa113f608b84fd17fe39fc48c8829128a006c27e8bff1cfe246441481b3162a301411b8379074243e40558835170250a4a2144fd87aa077c48b801b0742246441484fd10d20e84a6d823712c64364a3c947d036639ac132878123522c443c3938315fd1e06735877f02962d244c089a115f24d444f88b37106a56140958127000913f61d094db046e09260d989e51699077e1ea8604822f13f400d811703be09243028919180a20a43638b4f23524da458a4249898a2f6a0efc9bd061a077a123c8af1f65077e1ce801b0c0a37f448b89230efe20fc0ef824717522d345ca836d11e9091e30288af17522e54589836f11e9077e86c947d02964dcc2e19503175247bc3d94117803613f443081171756276c60181df071e245c49190d9107e432c0cc8a09033a052c06b831529562e5a08bc861003613f408b84c5048e258c0c8898a848f22f448b860317ae274c46e81590237202c5b9411782360e743fd81790a8a18146fe952d122e246449190d912c6238441f947d00ca06444d1836d141223d447d8b9305521e0408b88631316092412391c68237046c48784c51681243e5a58b3b073a17f48ba8dfd2a5a24b436b878701ae2cdc59c827d041e06e208dc11b129a17ec055839d121e13145838b9d01b22e22487c6051bfa24644d188292ad62c443c38afe90c3301400d830d0c0a21840c8891690c30e746fe8c010f0e2e5227ec01b074213f44348c0513c6006a27ec9e70366073c27e89db162a1fb45a744fd839e0e840d9854513d213f4262838910ce20a486c896329b624644c5835b047e180c18988dc89fb0e743fd81cf074206cc0bc860522ea37f4a96891712321b5c33a80d721b2536c41488e104fa51f411f8389235201944ef84730dce036c5888973161222dc3c3878109fa0f440ab890f10c202d43e549e9873a0deca1383a116962be45a084c50e8237f448b89190f0e4364a6d882916720d6c11f832706262cdca498b4293cf30144f1c9e303660c344f2c605123254fc58949e3969a0e8411b94db10ef245c185c74117b10c0e37c9466832b08049c4830b0296065418147b3862a1f8a189c3a110ee277c37c87b3062609f40a5819493bf081443b42bb846e0aea16fc13101fa0b7a4eec33104020274a57420f82f60e1c1d3829b249617ac1078266937f384416082ba929b032c2fd419192c64364100851681d70e9c2f290d912c6536c28b834d047a083407589bf0321241606b86008b870cac9404361875e17d49bf86fd0a2603e61c280f8837b0e141d7823727ba24142e18361018e434c40781bd03d61d6c1054905875e08dc88890d3018e07ac48247239cfe2cb2168c91722520b44592415f929a305a08dc7ff074e08dc1c285fb0c02031c05f80f3005e046c0af41cf86f6509c0e785fb04421c8a4edc74117b5275e30080ff0bf527565c9829316f925e62c985fe8c23184440949518bea0e949bc85bd22f6461c62b84831326564c333865f0e5e13c4087822b0b6a25424a2cb4f235206cc58a407787361feca8c401b80ee2d644a28077003625e44bdc1af164525e61cc83d512f1251603b8b59003606bc00d8077128a2efc5e685f522f6264c591897b0982132439786b3175925ee1cc8979aa5a038c5df4945803606bc03b894492bb1bc42649174928b14745914573898a2d6a03bc077061a15ca488c4c517ad23ae5a5858f168515e688e87408ae723ac03b884b003513de89490d902f211cc25c83f50ae615e427b814b116e0d140cb48eb80ee23ac5b34903930a2d8a475c07707322724a96484b835e2cc2404c25d0e47043439746a9a1b246145ec451192c6262a267c96326362c92140c22f22a214420f7c771027a07ba137c0990221092e3698b4c80ef0a041378077098250e203bc0770496006c13794fd099e1b2c4bc839b22ea1b5c6fe877f0afe0a049bc87270b7a16ec4bd88ea899f006c140824b00ee1c8c26084cf177a06bc61186a88e4709bc00d8281049601dc303891721b2) (ReplayFast.packedGroup 6 0x49f2291d5a717f909d613a8daa878f1ac419b81e523a9029e97d80a70f7500969b885c50f420cbca8391ed0dee1bcc65285230f460f1c9c78025129202742d643798fd6099c31583788cd31e3407f939287570cb4a1343898cd2074a1bcc6f7087d00363d092cb12c21a3414d817d0756200400642e78fd64d5c4af875f110616ec1c44275820e1cba120d18b0dee1bcc97d895f04ea219439b83790ef1029e8c586f31c1a4bec1d8817d10021cdc39d895f06ce090405382e68c731e848f693db06561bcc37b87a30b5a0092312c7eb0df64e1c46585bb0c4a1c9a30ec37b0c1f4e1c2dd91228b7321ec4b694628b371da4a52453b86525042208c385082113f61d888851b5513de1d8817d100208dc9ee80f521d636ac2dc827888230a6c9f0819087131d4c40e86f700f10de6333865f10110c8607a86188627075c358872f021a4c0217dc6fb06ad0b9e9778daa84eb257c3f592fb23161a2407e424790020ebc9ee823706fa29b499e80ef0c3a027c368821e840f257c9bc87eb01fa16ec37b917a83ff131420841eb86f21b120c8c29b07560ca48dc80fd0f5e08248b140bd81960ca40ee90f3088e08e40988095040e4d2a003c331040218e40038df310be52aa04bc20111a648a2033c0970221009635e87f680471e14ac1401b80ce00945e380bd1736006c0118b05051622bc59f4023804a006c011938d1792019c5e380bd1736461c5df8b8703fe433a033c01b12ea008e0128bcd004600945e380bd05ce2e6a011c06726d200945e68191048e006c0128bcd03d603d40c88067296a0bec5c380bd17362894a9a86d70efe079c36a827d004608fc10286bd13a1064600d8067004a02f45cd8bc90642253459f836d0626009400d81a916462f2403380bd17360e440c88275117a0a5ca6389aa864300945e480bd17362c141b782fb06270efc5c342fb80362ab40f542e789ce2efa16fc9dd175909d648b8a071245059e0b383b683d73ecc05ec02503d6120c05e8bcc83d706cc01280bd160a2f345e48bcb230e315c4b28b87178220341998b70817b06bc05e802516462f1c7458bbe817b00944bd8025017a07ac5e48247977e13243758bac83d700945df8025003625d45e680bd037a163c5e08c57179506f61ce860f273102f60d980bd0036227c0128b0516e2181448c882929262f04a5a8bca817b006c4ba83a1004a06cc0d78bcd16462f24582839d00ce54b48ba8dfd06f6181406b86d70f0e509c48b891904fa09fc5c390d910520bec11f8a3106262dc4a498bc080cf2f2c012c0bd098a1304012801b075a03d4a24816302ba06a40d783a913a612dc5c48b070716019c5a08bd91cf60c6c18b8bd71b9a2dca033c09f00cd02f60f5802500360eb407a944902c605740a581a9035e0ea40de80bd03c21d0448c8923105220fc3d9938d03be091c168836d04e90b4657c81f51671091e5808cd7167507865ce8b4105162f5205ec01b004a0eb407a83a9035e06a4a24814b02ba058c0f581bd191608dc4a083ad01ea0ea487993530dfa06bc47f833b017906f60de81e105a21d0448c88290f66139c58a8cd7169d07ae012801b075a03d4a24816302ba06a40d783a91c1a052c0de81e103d60db412382d10e82279448c8923296a20a441f91a915fe2c54512949100ae1b5c18a8afd04fe0e041ad876285a34e6c1c4424786da091c3a08919124620a441f8275a3520c82123cbdb1712267c5eb41eb95f22ce45a78b4102ee0dbc1c58a250ff654d43a086d71232248c13f883f04621f8c173883083c308dc89d809f04f21b5c87981f32a862e041798b96837b2eac5c18b01173a28943a086d7123244ec41491a91675059e1458832817b144c822949503c2043c11740b583c608ba033c09d0221014e04f85fa804b014c05e8025165a02d458f801b1662019c08bc28b162d019e4008b1f037a461c5928b1b163a019c3a040bd80a625d400d4053804a006c05a8053165a2c7c59984e71649014e0298b3116662c7ca9a86050efe245c48c892312c620a441f80bd165e1b1c58b91a926d22bda05ed30f02b22c740e28b1a816b009400d80bd12ea2cb405a8117162d02d605e801b06c202d205ec025003602f405a8167004a2c5c0128b2d022f0ef408b4167965a134c0d98af702ce53f444f8b27163615b43024167965a2ccc5978723122e258c9878b1d0c02035c16886e11649045e0d98af6817b009400d8053016a073c0d98b170c0a1fb457b40b5804a2cc2029c4c51649009608b84fd03d60f5400d824710d24e3447d8053004a4e3447d85eb016a54bc06b80bd0dfa1bfc133414597f62d244d78b90816b4e3447d8605123a250c48c88e1122e44a42a2899d174e2e945c18b3b072a04e40a7814d0da654b406b80b5017b0e1c1d785f522e209fc13e93ab0f521eb41ad823f04060b7c03c40258bd60e1c0bd83af0bea20043d8853b1ede1bf411e8275004a1b340b380bd1331014e00d83d503d64e343028923107e24744a1891911c2245c45391290bea15140a2899d174e2e945b68b3b0da6014c5c18293139a0e5409c814f029a54b406b84f7016b1b5c3908b9d0d361a6423984b901b6471c20080b511b513de8b894a704f9014e0f583d50c0a248c41f801b10d24e340a288fb0bd605ec2fa88010f6214ec36b86fd004a014a0a2c38f028a)) (q (ReplayFast.packedGroup 6 0x2fd45b08249014601dc5bc880b17be28c45c783b517d225445fc82f58f0e0c8c5e9407796c20e640bc82fd171e0c6417b829317d225445fc878700ee259c43a88a9103251e413982f485fb0deca5d42498146092417e83090d8e2fda1c3d21906fa4c9c0ba8356861309245fb83091b9a2de2184c30917462d1c1c38bf9049210049b48b0c88032e3c14983170ff60e2c12294b517bd0e1e17e82490146112c5fb430985fa092405180070146092417e936717f22caca008bf7168e2cac17e8249178a028c9b38bf926d22c348d4886721b251f4a3c814b01ae1dea17ecb6117ee09245d18bc5014626a417e82a317f237349b494b516f22c345ef81772926219c43891290ff61bac5e98bb508e61bc46f384c309f212f4a1f8be885fb2e3c1428b471b9a4da4a5a895f16f22c340e8c1d117bd09260518bc517ee0bf41248bf5174625342fd8b0d015655ac433882921b222fc1848b2b1c1a03d45fc860128e61f42184c94d161a0dbc184819d171d0c26300862501ae51e45fc42fd97ee2e8c5a382491352383407a8bf907220bf4a398e7b06110bf65fa81a907522c345f491a928764cd2130c975070e2fa2124cbf717462fd41308249168e09045fc81a9161a0dbc5b0836116f22f4c378931b24fa259c18a882905fa254a1b0cba302b21e3c45e430983522c32130c249168e14845fb425b817a06e212bc38d063a29e40ac9431062222f405980af21b2258c06e4249974607f61428b60835b43648c28bd2814709240518bc5035a0dec0fe825729822d8212bc1af17e6100459541fd835a06bc0518249035a2f1459581fd161a2fd41bd8bf317a619942638b61074209845a3823706122fe486b80d723a618048819105171e43e4049878711560434726825b16f2095ca21430986c22fa41848b8f070f0bdc1da8b7910162f7a184c23706f61a9430042618da602dc8d4930b18d107f60d981ad81462e8c5f98249070e0e14130830903522c345e981fd035a2fe20fec38522fa17e49b881fd17be2e3c5bc94cf081d148e44283da861306e42f5935684c30e1c0518ba3178a2fcc29181a9161a0dbc5e98473098e09845fc83910dc20a2498c927d16c2035c30c93d884c3028c5e28bf304920e1c29181a917a6131c586817d17462fd41c292fb23164d5c34485e317be07f45bc8143063a444c0968fa30522043418482a083fb0ec48c592fb02fa507c0fe82610b21148e12483870a430e142ca438781462e8c1b4cbf305162d1a0d6d48d0512259c5b08829220255aa051c1b70145051637189848147092429180a3178e2e945a48145035a0b945c887030f66219c14290d916c606c49c68b2d248e2faa0d6cb4917f606b45e3933f075e0d341c0838725f22dec3d9877f063a219c86c88a70e4e0e3c0cc80d71be609e45c881f3052654aa0a2c0a316922e945e38bff028a06d458787b310ce06b486c83910ff606c4596947d28f2052c06b83690ef62e421b4c1db16f60c5c1498245296a2f820a2c0a3174a2ffc1c88b49178e2fec0a28b0f050a39ec5b1831d06362dec5c881b107862cb20a2c0a3174a2ffc5a48145035b0a145b1414581462e945fd81ad165a051486c896328fa51e49bb8e6b0296035c36b877f0f0e52cc5c8414597f622f40a2828182b20f0c5bd40a381460a045aa82d1850e2cea140c7ed01460a2c59a89b10cca06c458b40a381462e6c59d86d3036a2c048d480b710da238c6348b9c8147028c3f641e1862e2bfa051c1b1036a028c0ed828b15f22c5c59b81e1169e0b949c68b39168a0c5c29041e183b62cdc0d88b1703c21f4402b83151672540c9f788670696524c8be8b42814706d405187ed0362045c1458b4b15f22d3c0f082d102b20f0c59b41e186de22f445f90d912c620a48d490cd031200ec14040a38fda0ebc97c877f27021b5c99f838707020d341b480a30362045a051c1e1098e0a2c59b8af90146210e18e8b4a814711cc1c7826528620edc05980af117a22fc86c91291052066425c818701ae049c6f980a30b2e2ce206ed47d28f239ac08a80dd0f0e0042418cb5510130a3c5ce47518f0e1d4203ac3ef002a004c03a47dda0b642542188efe8f2f0b343cb47a996022e7c0968b6c8f2f1a2c439827c8d332d543d48b648a474d54124c24917ed13be0d98b0c880319945e94249836e0922140c98104ca06c458b947d28f24d444e342498a462ea45fb828117fa09243c68bcb17fa20241c78bd90c32188c06b879685031e345fe8ba904922ff45e58809175206d4589836f172a0e2c4ec8bcb075e08dc5ec8473098e0a04600831b03ea50c42908365117a02ac05980af029a053c86c91290fba1f2c0cc884311aa035c9a982790dae12e4200920b04ba444410a821706763b7a200c6990d361002140c3af03262e542f8938d270220845f7816d0dfa06ac0a985211f9e1adc18a84ef021e2eec98e828090132d9c3328bd88fdb0a2c59f47a9863a2d423afc1b5161d0e0e0bd83830611148e29181b517ed148e602852317fa2ea45fb828b169a1d7c3c6c1b116611d7e144940116cd1cee0d88b1e8e4f06c459645238a4606c45fb45239796148c59846c58d8a3012391cb310da330145f786c5a8162e52291c523172a2ff46028ba91626036414480ab016e2d9c8888b4c8a4730145ca8ba916262dfc291836f062e) (q (ReplayFast.packedGroup 6 0x164676684a08b171fac9b481b925f6074c35a872f04ea043c999457b8b521f7a2a7c09d09ca0442292d59100410da601083692b222e8a290d1050da913ee07a82011be648a432a823f221913be6d580ff020e128a276c58b0f4910fe92f885310ca1dac37f843e898f0e040a444bda4e21eaa24bc4a109460fa423c802e8713179ca42925f127e1db437f857a82531dac4724011825200421bcc3af29520de40a4834b0712082c1af807887131d4c8bb43798c6a1bfc4404301824a0c420b2c30102c905c63f58379071205c2246c7cb146d103e1d793570b764dfc41086fd1105100636f86db0c510bae18e9528838713e42c282ea838307040e1886287a30e7449243cf95ee054c57f43358f222e4a191cb07016e2d0217fc78717190bd67f58bd685a30b441348ba485a30a24168424188e6130c64041ad8fd6090444192fa80ef2e243c88bd0804300840db8076829b2d2c3c28b4481672d943c28b5e814730043c28bee804301dc0518021016605349aa8ba8829b06b40a642d78b72491a0a6c45f26aa06c40da8c05166250046028c0116261d445ca40b380ee0084059814c85871ac4397414da6aa2f2a059c077014602cc0a6425790122eaa124c8311755053639d8b5509e62e7423981db04922e62059c077014600840d680b281bb0a3c58340b3829a4d543c681b526aa2d9c60089d91626095c5bf837d03ba02cc18a831b172a0a6c16b812504e24332059c391286202cc05787d1062222f486c896328120372122c1d31c7d05369aa8c050f1a4d540da8b1316ce05340c985f126aa2d9c2798bd908e6461443a8829048a2eec124c4c30a9e0bfa122d355036a2c4c279809d092e04445f2949316fe43cc35f82391a05053605582492ad5008603b80a3004205320edc4ed264100861228bcb048a2cfc16181b1164617740da8b0500422f0c0ed94b51781076e0ed8b710eca19b45c342c397962e6c22f8bcd17920db40d88b2309e617740da8b0505862f0c29a8bc105ea219c45e9493033a2dc41e18b8685eb258c2a79376858729e48928b70848b091459d8ba908be2eac0d88b1f02f21fec2ee82c3036a2c0401091a9174221c4a5a8b9d27a62e7a161c5dd03622c7c22f8bab09e62e9c0da8b012352219c435896311f244945b682c3174217bc29a8615173e15fc2cf812d0e9253645cc42c3873a1e142a78818848b09141618b4c85df1e5c20442c3848a06d457c85dd0586076c0108b37168a0bbca5a8b4285df117c5a781b1162e05e43fd84f9292621c46f38b408587177422f8b4f09e62d2c1618b450bde14d430a8b430b3e2cf41e782ef20ca130c5a042efa2de1cba161ca79224a2cda122c1b5058609140d88322848b06d40d685dd05860e443fd81b105ea2cbc58881df10ce4364a3e94790296035c8928245062a0bba122c4f30bba44945be81b1165e0cd45c989d502a609145f6853517c50cd66f9834d22450bd62ee912507220db40d884f3066a46a473d8867063a0bd219acafd02b229e418e88c1161649f441c85ef0a6a1b5c30a8b090e5a15fc3a48c7686470e445898b31235202dc73d80d910ce0c54a818b948587117c602845f162a46a443390d903622ccc2ee912517020b0c601802117e2491c3368b96858746a443390d90362117c599838f0bba066406b886b11f213cc1918bf10bde14d430a8be70afe167c096874905861492191c3030b96491c5f38b97272637cc37a834d04310c260ac8b2e85eb0c5447f950316350bbea5588fe857324245a1414d80ee06c403b80a3029a06b62799438829b01dc051814d17362cfc1428b58829b05340a785dd224a06b2133c28515f108ce1428b4f051e26c20a6c14d036a062c15482330d32099c59d8b01175646a4138c2b910cd099e18e8261850a2d2a119c23316aa2cd44168afa846708cc59d8b012352219c86c9185173908ce142894713022d2c12b8af8829b06d40a68233169a2d9c5988b1323520926354886684671fac2ee84f3035a099c37b86a313f906b65b68b37050a2d420a6c14d029f24dc5d4414d836a13cc0a6814f03172c7c58b82851631053e0a7818b174e2d2c1428b64831718cc15482f7101a062c29a878116ba0a145cf418b97422d141428b5e829f2c0457c828515f505363f584f30bba38fc45081d280ef028c1248077029a073c5fb414d97ee2d8412480a300ee06bc595814d16f2081c6e68a3117f22fd417a8b8e829b315c5ef870f161a524c0d6886680ef09245e280a3168e01dc0c58b7917ee227c5fa89c3101606bc0d98a3117be2cac5868c07171e02dc8d4839504c2219c436887117f243644b188e30ff61e1c5e9947d28f220642398de7029a053c06d86e70dda12c427d83d10919062e5fb8249035e01dc12480a306f6509c5a38b2b031653442258b8f17f232b414987fb036653f45ef8315048a2c320c5cb2b00ee09240518b47178a2fd40bc8371074206cc58691a910ce20f486c896305fa2e3c30e8cad05262fe43fd94790f0e0d1c06b9145103101de03b8b2b035e092203bcb4716c208cc1248bc502f20e6403b818b16f20ddc19a81b31462508c5868b8f17f246a41ba87fb10ce43644b1886328fa51e417782711031062e5fb8399046653f417e8bdf171e0c245fc87fb031613ba184d4fd17be120c9b48be90eca2c3203bcb4717ee) (ReplayFast.packedGroup 6 0x6c5ac84c516be054c09c427583ba0ddc0a48b6684b756445b341dd801a096c5aa827500362d7c58c8b6503ba0e3ca9d869902a62da45a9817116cd096e2fe831300362d545af8b1903ba38740a982cb04b62d4a189c6bf06250c9662f8fb286272d54165cb6305430a2c59a41dd8a8a1bb45b240a78e7e0c92006c0a7001a06bc5aa400d835e00340538b6c83af0fdc83c40ed87d63d84965400d8db6029c0d7800d03ba03b41be81d7059503b600d80ed054107760d782d103af0d645d4400d83ae0c4c00641d7835e2cec14381d71749003600681dc87c31acc1f0474b8b9a1d2a3c1c1e52a891d2e2f0874b0a811e062bf945b235d1dee271886e8ed71ecc5e342cb876205f48c592fb1a5e1a2411d82ca8cf316245d341dda5c6077419b867904511a662c486988d4b4c6c35246db814e17f436d876b0ef606bc5d5931b12da22ec56a801b1736202c26283cb0bfd151e23985468ef706bc5d5931b12da22ec40595270c05151e9d7854709711dae0538759835e2ea23a9c4c912f11cee8c68b828db7029c0d78b9c882316045f340a78822029c5a8431b863626da1e0c3e907ce0f02208c0a70822147c1428b37035a2dfa0d5d2fb0bce13ac0d585c906d21cdc45087788a3f0a245bd4411814e10445c08b710a3e2dca208c0a716fe0a14a798b368323033cab1959c814f029c20886db04ea060c0be801b0dda2d7c5ac8603122e24644918963105220fc9ad89b903ea2da41be8b5307620a6c9f0819116cd03c6078948a8ddb16245af4411814e104236dc1a915f510465b2840b9b9a2d9a13ac4c716cd04ce41484c92af5029e0538132829b133443c40a7829a029c376414d814e05341d8817d04ea1b4c36d841108151b9e8d48b448db71b9c36d470f85122faa373c01b0f820a247f446db871a26dc144924884eb029c0a682750543033c1be92fb23161a2415042758816029e0a687c1014e09d40d48b128d5306a458342758f820534053838d06de09d435484650c060c5418d891910524334092892106fa2e540ee8ff88d531f04053858917dd09d60a6801b09d603b40a6870f00360e3413a857f0b1e1b9c1428b4284eb0dbc1d98465063618ca0a6c7c10db60534405827500360b1c4da958305121e145f542758db60534a79840a829b1b6c3e0814d0352202c13a801b058e1cec3548b148e771f04405801b058e06a41c686a9136e0c6c29d8b968d53560c3c286a884eb1afc0a6c27500361f0439d814d128d1cee00d87c1050a549213ac4eb0db6202c2f383810ffe251c3e0873b04ea0b1c0a6c28502991cee1d9873b274a18ca39dc7c10e151b6e36989210dc6006c2c5cc050f822fbc05185892b0505360a69582826704cc36d43c7a19e2f5a099c1331b9a26b41accdcd014d04ce09986d284732c3c0f4c28b15f104ce1e38313180103b61be93250472162c275926f019e4c044ac959d0bf20ec40f483510fc24b6c09980ed08820d621e3c26103af4ffc0eb83c725f51c9e0ad8f568e1f0ca43da470b850a23aa373c5f9100205f48ab847908ee14044a783510f7a252c1ac813d001d0b0e16181d68db71b6c3738dcd1806373435f8bc90a3e2f5a373c6e7128d1bb60d489a48dcf098456a82851682147c59f46db8db63012284c0ed022250140d341338fc204cc2be850901d91b8e1be84eb264a1b7e11d8def0e161a0439746db92421afc5e5851f17b11b4e1448bfc8d7f033c9fa46a980362f0c28f8bd08c6b18d45ff46a5a3b62f52351c285167e2d0428f8b4e8d331e14700466d8bfa202c2d782c7213118d61458b4e8c530db45a6461d8ed2517208fc4eb2871012610083a706621e84a70922927121a74a76820b01de03cc08f86b7009200ba109c7a123da1fc437986f7042517ae37386ed0f9d0ba6250916707ce0ba22e5c5cb085f17ac21787dc8bd710a421a84371dd1108e77f953d08463bc22e5d57d1df916e62f385b92b3a0774275926f070a4c9411c80cf21f24abc29488c521fa03ec2a745b98fd206e21edc17d07b6165c11c81328b2f048c07681a68b17031c96a453b9b8a08ec1aa880b27ea077419480c712a64f348c780fd041214ea09fc013027d0c161c287ff076217e497d888304761a9418245258422069a1dcc3df24dd041601094f3020909d692c83a901fe03d49c84105820a0e0413a40a782e20e048c581650dee029a0d5c5e7100e1d4c0a4834929521fac0d5943700f10da63f5814910ca0d2437b86a3103d07f62f188070e561dac3ac817483a303bc9d541058a4a2d1c5bc8ba313524da4082836900422c345c785e703fa2fd4a5a81d1100d07f65c78293071605dc1b8880d17be0ee45fc87fb02b21e1c0fe88bd0b2e03d41d694c310c50ee63f592fb23161a24432427582920082082c525020908662f384eb29521e0c403410586d209d408282191745041610083310d7a2774a1c822d12d204143fc94b5077216b210cd369181609d410088a5043226a432a83618dae49f210cd36904ea08041b48625193633a460e89a901ea19541818df307521bd41a68ce50386086467142a3818a125a13ac36904ea2294a1c84eb004109d61b4827506621af4a1c84f1021e08bc1168ecd10e62af46598c55050a31fa13ac27516f22d841b08bf484eb0da45fc82a30b161fac9b481b925f654340e986b504e9)))) (q (q (ReplayFast.packedGroup 6 0x16fc97d80ed0c061dfc48b891911fa20a46fb84470ed60b545cf44479f02421c034819304ca11f432d90b521321acc38e8cdc82c308046f981610652056c11e8447005d022e02c8545058e17f42d786211cd20aa400c83ad0dbe16fc977833d0e7a03547a595a301162ea485a828b0edb092c59f408b8bfa16bc163808b1f011cf602c8545058e0aa400c80e50c060b1c2fe85af0db61acc288470ba35e16cc336cfd3210e154c85d466587aa181448c88290ed630145ec84e7175103962fe84e50b661992045c80b058e17f42d7819304ca1b6c1ea90870cda01a4086810f09ea3d2c7868413014200cc045885501c91bde1c0880b12e113f61ad829b09f9111e0f19481088d1bb610286af04591b7e1ad888480b306bc02c43c18a0205f42f0898308ee0f02288c511122d0166154801900b21b7c00d8bc31c1a2e845f886ed098a2f42376cbed072203d46fe95430f0e1b5c9c98b8c8dbf0aa400c805901ea13ac36f8bef0dc713ac1c0944d0eda1d6c0ba835f04fa1ca434380fc8dbf03d42cdc3ad2892058c0ae80c50a76044404c87e080b3166c02c8bee8db703d41d691330caa09e488291030d1607e2151c3df0545199607a819304ca1394177866487c70df406790f8854713944be40598552006407a83ad003651240b1815d018a14ec3f0805904da09bc23e80f50326099408784e5057e3e04786805d0cb5016600d80c50bfa016406283e30b6a17841514059803617f408784e50b6a04f41f481e300b11ace7c09087095e4262332c47d09ca46bc7c0908700d2196e086810f1e963c34050803301ca215c42792b3216918be83283c91e0d166e154801901ea166c2638bc317422fac269828b168a18041ab84f7171a1b5c5128bf081db0204076459b898e006a2cacbff099a2f6a2c5c4b1095e42dc34590868a7708f48014405aa6e2c42136c50128ed02f6317862b0f7d006600681dd017a00645158dcd01b304ec5984019817a28c400c40718c06561c7f48e7f1791006603881dd001a0364136840507322e54a0581530032300a202cb2f163a2ccc1c9869884db15143dc816d0bfa202c2d782c707a63f4c85d95ab0aa6245c8438963226240b432d826d172e46045c943d3840e2c9a06cccc10179032eac38c00817b01c400681dd01b202f406585fd080a202c0dc828507a62d32202cdcd0a8a555c2cd40cb817a00346e68b30817b036403881dd001a101406580bd0a76202c600453b83ba01c406c800d080a032c2a2858b101602f62a282c7071a02f45008c02817b15142c58545058e0e3434c953b02a62e5c1428b4f017a14ea065c00d03ba01c406580d90b2a202c2028c010b12166a2cac4050b2a1514163859b9392548a2cac545058e17f42d78381029205c40b68fd302a62e1c0ff8b88880b2cc41c0859481b307740068b1f019601c42a285fd01b210142c383cb17321aec19b859a81b30e6433c80d88c7337345d3863910162e7a31cc3b50d322e0c0b88baa88170dfc2f443d1963e491c5c143b997c20b561458b4284f72e1ca058bcc840f2e2ca058be681ef0a2c59c407181ee01c413d82d5040e2fba0b2c16517850c9606793d6840f17f44058dcd040e28c45f688b117e24e945c642d583ba003403880f717de56445e18b29168a06cc58591a90f4e219a13dc1dd001a03dc13d8bef16520b545f5866517a10b56a798bc284f700340ee80f7165209ec1438bea84f7319421e8c5c84674e748d440f783ba01c407b8cc1046508ee2c98bae8467006cac8813a81ef01c40068b312b22006a038c0f703ba00340388b2902cb07fc5e8407181ee01c45e140f7803601c6065811f00e209ec06581dd01ee131c0b284eb0732337c07182852732319c1dc8ce682cb059435f863882cb1afc20540f780e2131c65e407187d6032c0b280f7064a09ec0ee8071046504ee5ec828f180903de09d823a80e3505c56a879f0e7a0b5407b80710afe1bcc03c86b127860c541cc952308ca038c1b68c60864b032c0b281dd04f6095c1cc82d50afe03620b2c16504f6032c0ee800d064a0f44371892087a300340ee80cb04f60f440b24639850a318c2c78c6e8817548c14280e318c10f4619283d112410c962fe880b0b721c2ca9180e31361059613d80cb03ba0594205800d0649102e1cc95270c064e6448b80e312c632ec9bb86d71bdd05960658165175110161cc80d887a303dc7d9437786aa0d24992427b83ba00341bb800d03ba032c13d85fd07a204ec0dc43d1819600340ee827b001a0f440ee43eb801a3eca1e8cfb3163e08ec4e042d5a82e1e7c39e80710de6266c03c86b10fdd08ee066837f0bd213ac99293010322097411d92c10b461aec16a87990fe909ee13d837798520a1435f8c1e86b3138ca3083df0eba10143b7427b9f660dfc58f835909d60ddc99286df01ef17d4400837f0bd20334275817b12b24c94ace926f2602239c1a8835505aa03dc13d86f710490dde1428c2086b30d642fe85b913810d664058165185a236444e8165185a1bc4612431385162d02165cc5f0371032e00681dd1f66032c16840d9a732038c5ce40cb81964fd205bc0b701b100461ba8ad3015a061c01d801083bb2d4420581dc84eb139c5ad425ba30e18e20eec00d03ba2d9413a8b6907a21a645af825b003509d600681dd1632323413a8b5b16a6) (q (ReplayFast.packedGroup 6 0x1b7c13c81a70406171c01780c50151039e1d6876901ea04f410f81fb01ce04d416e82db069a09e413f821704dd039e07a80e726720812073c3ad02fa492c16d82d9058208f4017809501cd087e07a829b0e4e4d7c102c3e1005d07ee2ce826d07f504f61f4813d28b251d2073d3b7045e1c02040cbeb174201ce1458b4480030aa400c807300b2383400080810daa1b5c37c821f1b9a0cdc073877f034205060a080b48343006caab86028283245c4b1881317b213145e640b58c0a245c4b18813180902060d4800105520064039808100b20cdc07a8303043e4f340f283ad06b60d34102836302fa07ec16d92e70d7a02d411e801b1c1a17f40ea954b0282521c28591350efe0cd408884c109e206842d682a32ac90cd600d85fd013a043c2d682a306862f2a102d3fb0ec60ee20eac01b17dd01ce15480190002016410283ad02fa08dc1be932701ea0d5c87c81d5003613dc9fb82790d1a0f54899870122061c1c9f083f3042a186c0868f0720ca420c7e7807321590b4e10a8110840b0aa400c80f5075a081413c86d50002006c02c80e9040606bc16981a9003605f42fe85ed0cca20042fc8dab0dfa4bbc0b7847b29d50b4e1d6827902fa1ffc1c083670c360ee2102c2a900320d341ad80f50002006c02c83ad0bfa0cdc102838705b60cd416981a9231e36aa1e4c203295e13d219ac35b28ae3fc42dd86f7034d081619b80f501d21d9c3ab81f9040a1ab419a822f0caa02747b685ad0fed0ee60d385bb28ad0cd63ce92fa85a706bc0d48664852b0eb413c8df31b5608546be82dc84df3db43f8422f840a1ab4116400180b2047c000421f8ece1d5c0fc81750da9078e275872e833f108484241638b7a4d1a04fc5a32769000600082a9003203d46d583ad00b24f248c5820b27fe322c31081a9231e4fc2000c2a900320164000829b013e53da000c059066e06a4000415d8b020ee2000c2a9003201642fe80010d821ab40ae85ad02c61fcc3df819f042e4f34290419fa20a19520b1c5fd00b21b042d686b70d5a0aa400c80f5067a11f41d6875703f20f2436d86d5043a085c36b816321c2069419a9011216a1154835416388fa032413781850982067a0aec0590d6e1ab436082a9003203d456a833d08fa0eb4a0b944902c605741fd81f9018a078c13786d509821b5c0cf8607030a24643f3882905ba04945d49543219a2c520cfd5812a861b2a0c2d0111f0242d47a582530529000615480190bfa0cf407a805915aa0eb40be80b507f6087c3fc87f10afe16b43bf809d0a9e1bb4117822d015603043df8001040600bc39c819f233e049430189191052061460a83bb1629067e272857f02fa052c0cf849b08d20fd416984bb0ab50b4e5d083bb17e1087e05a87670eae115c10281f90f7e01e43fb85ad013a080c402854f045e0304169821e88af08b4114810f02120274ab143fb81ea0eb4a24816302ba1f841f0c0c50a7502d604c80b4879309f413c868103f10e1e1ad834d29050cd61518bb283432ecc5d78bb103422ef2191cb39231a2d3a18dc73b17550a8e2c085871761020e36f915b05b502061d6817d046e0e1a02cc2a9003203d402c80831c1a06a40d7808101d20a8a174c323177d0a8e2a287b902c20ba440582a307ca42ea151c7b90bfa15fc2d9860309e2245c49190ad12c620fc15184c513150ba62fe85af058e42ea0b0d1d1066a300a040c0810552006407a80e98116027e07a81608103020c27582a9003203d470680590a8a064c13285fd0f72020414f831b235e16cc177909921763e0484386b301d2216446b809f08d6042485886ab05d102062a287b90bfa16bc1638f811cc6399c84c90bb0c06245c28886b30b1612ac89a88b7010215447e9431b89c61dec45642d583be2f22151cb0517922e1c0fa8b9a82330d6c3c181f881cb0f840ba409f9f023c3402e90870d664b6433d83fe81070aa400c80f503520aa400c833d00b215141d680831b56069c36d808b0f7203944058f5702320a8c332823706fa43e469c809e823315142fe870a81cb15142fe85af058e19b2045c3292955020e2fe82a900320cf402c85450296058431092ef0116143c40580831002462c97d84f70dfa1bfc3bf87bb0eba03941f280d507aa180c16a8917123216cc47e882911c2104c04e855b0ab21dac2db80ed0496123c24583231e2e430c32c83fb08ad03b63f68b9a81cb15143dd8739262e143c310819f0bfa0eb40be847d0bc203943c086470e9604646be816f0a12016c24d85390b66104c31780ed0e3a2e945878b9117f620cc18d40ed9e2e0f2483840838116202c1548019075a01642a281610dbe4bbc31080ed01060f9473485bf01aa0b521f2c58918010b567a590b52b46094c3b6408380b21514154801902c21ee414f880b075a1b7c19e817d0bfa16cc332823706fa0d5c87493e104f2020c2e785c104061dc41f2915b0a8103b604580590a8a0aa400c85fd067a05843dc829f075a1b7c0cf819302fa0f8c2f080e501da196c73486db05aa11dc92585d7267214140b7465b8a8a19e4223cfe90516549216ac2651f0242ec84386b300d219ec074920910b240b446b820507fe01e41f3891e81db17840b087b9053e16cc04e83df0db611a486486af0d7201e2045c2a900320eb402c85450bfa0cf40b086df029616bc1638e690116) (ReplayFast.packedGroup 6 0x2cc41ce953b1cd6052c3bf85c30da1022e03380010c062464414891712c60aa400c80bf0172502c1ce953b1cd6052c3bf85c315fe03bc8d4832280ff019c00d800101260aa400c82c7014603040748603122e436403f8b3317e20e3ca91953b248e035c0a5808b172d01fe049806705520064000801b058e028c06080e900fe0e4407280fd041e4cec7009399117254ea07ec01b0c06380448b816112c622d45f640e580362cbc34c8b288183019c00d82c70002028c0d9807f80ce006c00080930182180c48c8829017e02e451880e9071e0b5434c89cf1799019e04982a9003205bc07e809300fe019c3b481330afe2b54154801900022cc45f786d10b0e0cac0c780e5177504ce03f8ad500ce317c30e887d024a2f645dd8133026907962088bf081cb1aec27187f50f36039439441d18b020f4a0bacb270b022ca2098c3f102331984397406780fe2b5407e82a90032227c00085fd17ca16340338bba81fb024c154801902de01fc56a82a90032000444f8603122e2cc4602811916622d345d48c05172a0db405ec8f50c0501fe03f880b180201fc40580bd0b122fbc04980bd0b2601fc405857f177614044a785e106b1019e0dc80a90816033409880f300cd01fe04980bd00fe3004061c58f17c901fe15f84e3055200641c0944d00fe1d6c0ba835f285a03f205ec5fd017a000406182ca8393548c06b9392826b2d34aba8b12818733042fe80bd00020b2c06180bd1016072440581351801072619382a90032180c48b9503180904d64058b95274a3012061c0bd101604d205ec0bd180202f406180930552006400080a30c062cc40e28ba92a46035c491883f0df64e4c0c141c580023304051cb31180a0e740518e008187024c154801912ea030a0c1cb950c520672061c545017a000415480191662180c48b90d912c63014a3e94791cd6052c06b877f03922ea40e2840b018604c40c18c01274a2e520e2c603122e4364a3e947900ca0e7448c8829181a119447a83152a0607120e4c1b3055200640498975017a301405e80010552006404989751662180c48c8829122e258c86c83a10a8a51f4a3c8e6b26ee052c032877f13e2144425881c503e2506c58883751695071657f8b8b132a004459c40e980022c7c5d08639073a2eaa05ec0930552006405e80e9081502f6ac880bc830b00040dc4183874e0834366416f8df637ba074c0a90dc603cc0984093812603a44344141899a2f6209ec3d30392020e1ce8082826b00045984119874e0a6c3e440938552006444f809281d3024c9fd80e881df006c13d8bc281d30aa400c800101263ecc1c0851881cf3a2c5ce40bd80023eca049c0bd10d202f4049800103aa01c4598891721b2491c5ca82a910ba0062038c01b00e102f600080bd1379035658f80c7822e2cb2062c38f072a2e0a039c07317d503063018917123243644b18829017202fc0b0827b248e39ac1e240bf80362f0c3738b0a81732c8c57b91a9162d024e00082a9003217f40498c5f067a06e205ac71b213d024e1548019015200042fe809310ba06e41bf80cd0bd204c40798067041a03cc13e81c50652025434489268127024c2fe800102da0aa400c80a9017a06e41bf85e9026203cc066806701e602d2049c2a9003202a42fe8001017a06e41bf85e90262033404983af2a221bf428982a9003203cc23e85fd00ce16d415f81e50309024e1548019015217f400080bd03720dfc2f4813101e603340498067057d024e1548019015217f400080bd03720dfc2f4813101e603340c1847d012a080c2a7827d0b6a441488180931e963e04786902d21760284019867d0ffa0be405c406789ca019a05ec2a9067a0062054c23d01de11e406080a8816b0bbc0424083872a2e5a03fc62b0c5a24fa02cd0c90e01000602c807f0552006400083ad02fa0df411b80f521f2031c05f8575046e0eb413c87692372080c131407f80b20cdc154801901ea000402c80831016039c00d82a9003238343b483ad03aa01fc14d818f0e4e4d7c05e85c30c62069c89a877f0b8e0314017823d03a202a436b8175021a04240a080b50d6255c430184b70b0e2eb2062c1ef070e155205ec07f05360aa400c935f00b2020c0008727031e1da41d680bd005e08f40e882790dea0c1c3d140bd83de0e1c13c827f060e03a203fc0e70106000402c880b0352075400d82a90032227c7068769075a0b8435e807f034e17142dd80c50e9e14e405e83ef09e20274a57913308d903163b4857f0b52180caa78917123204944b1882906364334589407f85520064041830300b21af4000876905c2039c40581a9003638341d692ef0dbe031406a827904fe01fc36b86f502de04d416e93f1042a01e4088949b09821dfc05a40e9853e05d2073c083023e0162042c09504060212062c769069a046416d949b1afa24e4116408380b20cdc00080590ed20b8406281a900360aa400c80f501ce36ac07492ef01aa0eb427e86f70bf217f41ea8605123220a4470876b17b22f2c1259345079a020c29f81351afa14241e4816e810703d40748dab0ed20eb42d484f50222025414a834d0105039e06281af000206a44058664818b016419b82a90032016400081fb01ea1da41d6813d043e03146d584fd23164f24105878327e24ce48ad40c5875a1da407a813d043e07ec073835b053a))) (q (ReplayFast.packedGroup 6 0x24645c0935b06722df4a5a8b74810b00041ab82fb16e61b5c5c084c52a85014e706805301ea06945d4808503e2084c5e541f1980a063c5a641a580a607c407a81a484c32d145a78a79169506960d282d504262f3453c81710606001c5c3421385aa13145ed8a7902e20c0c0038b88834b02143028919105202fca4981a52352063c5e641a5969e2d0c53c94b51695021600d8b0b162a02140b886d727262bfa029c01b06ae0bec36b8053175203e610995431809021658a82c92a85014e1d680f5046e09e4899817d04960b6407c80850aaa0a94029407f80360a8c03f897717de2ea40d28b6704be0bfa109c30d1795069617c807f834a01fc10981f197362cec58081f11739084e0d6836b04ce084c26082d505360b0c1814213871a181448c8923050a20a441f9493298e2d0ca5a8260835b26ec5ac407f835a01fc35189d280ff181448c8829017e1a8c5cd807f16020a7c5ce41ad96aa2bec59a8b690596063a0d2c1a5035a25dc10984c1060e0b2a109c01b12ee18145b382bf1742084c58542bf8c0a25dc5d4825f924620fc109829b00ae2c449ff8afe835b0be40d2c1ad034a130416a943905ea0c0c5e68a791735069600d8385035a00042fe82bf0c0a52d4a1c891926ae1bac0878107021a20a42dd85ad067e097c1aa81a71d72069458185032b090c1e16a82c306060a6c5d4430392222f22109c9191052524c491883f071a015c1db94c7062a2f945ca8c010d7a084a17cc2f905ff0c2c5e542f9922e258c5b38c0526362f6217ac01b05da0afc16484c505aa0dcc5ce829b17ad0afe00d8605124620fc17682bf17422fc40ac8bec857f0afc5d58b1518060dbc14d42ed96be2d545b48a7916c90b065b18bff04b62f1c587829f17a90afe15f82c10b122c420a6cb9d0cf20532175c33b11fe0584a3f42e1936a2eaa16cc2370c02148a16ac01b17a2131413642cb8ae62d62164cb05098a2c1a160c2bf0b122f2414f8bd6857f0e6c00d85ff122e258c4d382f510290a7e37889a7053e4c6a151c019001a2c6a0fdc1fb1972132465a429f92ce25ac41d854684f70aac13d429daa1e1bf4289427f871e09fa14dc38d04190a561b9820c84ff0c7416440db871e0baa002c005096a037c06d88b7104e154439a84fe84f70e6c3fd85708163161c05841a38b0a068a033c58100cd027e35d809e84df006c5d040f38bc2125a007c013001d0216079808484db006c5e141ab898e06aa131c57f085d096e1ea8020840b0e3c102424b82fa18ea00cc2a90031091e1c68a00802f179429e400f802e003a117c93d2b0908b6696900a830b164c26a895b0309087e1b9812d08c108568348fa50a3642ca107d4db225508362c485d2827304e445e420b87221192102c39d073231f2101c867105204e4abd418f82ee181448c8923105220fc866818f2ad501fe03f8cb70af232ea0ebc39b12b904e686c8963092902c626481d680cb180c48c88292aea049c56980ad0162246c41c891d12860e5409c83192a5a019417687d710561f343a387430f1210043ed86cf0e4107ee26a84cd1961054606f8151272d03f648b90d928fa246441483752aea2b4c058811521b205e43fd839d038203f20f8c579235107be43381d1a1b2258c2a6947c83930c5c66641c5815620d20d0d3eb2271063e1b887fb072247343f1416f8f0a05ba0c2c3190f1613b20c1d39b030d05ee127904282eb524c4148919052d05c68c690d100ad05be26686e10c21057e33c8ba0818316240604135873a1a62099c6fb0e5503f6745947d000a51e2060c39502a654ea051c0632356346a03fc15f196d019ead584f92535000603382a9003200042fe807f10ba06e41d3823702f626fa03fc06705520064457807e81272fb417f8bf080ff17f403f81848117054ca05813909a62ffa03fc067055200641be8237113e0e8403f808b264a091c00d81d50f720584749898e8117019c154801900fe00041f1801b07aa181448b90d917de2cc49238b9480ff510c1d082372851019e049806700020aa400c85fd00fe022c40580c10afe028c44f93870b8a38940dc40c180ce024c03f808b10160aa400c80010c0602e448c882910161bec33480c081470f940ea408b80fe202c602806700fe022c40580a314860004598832b05360aa400c83a701d33ef4072c86701832f2c5a691a91625028e03f880b00ce006c00087228117028c04583e500ce022c0ea40a380ce006c00080a30117202c03fc09300ce006c00082a9003217f403f808b0896096caab80b98c06245c86c8b31172a491c0ea408b80ce006c04982a9003201fc37d8001058e022c07280b901ca0304000809300ce01fc15480190116006c1638603124620fc48b90d901d22ea45ca8183248e2fb2074c37f0c1d0396060837f00ce006c04982a9003201fc163860f03890306000809300ce01fc15480190116006c1638603123220a448b90d90df602fc92380b7191a02e60b881c9175102de5c38aff23522ce2045c01b058e17f42d78b2316522c9c59284f908e6398c73388ee80ff01fc0458dcd1809022e03f80670036022c05b93fb2aad02de0008067003601fc04581750552006444f85fd079602dc1d3829b065637347de8917034102de00d817501de07445858b45016e2e32045c2a90032019c00d80010c06245c4b1808b27f6) (q (ReplayFast.packedGroup 6 0x64c00d85fd004a079c05c8587170902de5a68b131802162411940af80fe2f2c04bc07f029a00ea041c08300fe0752045cb13169a0ef45fe408380a606cc029808b00fe00ec6028083012e03941d0819329b607441a694d10171025ea8386c4810730141ce80828117014c0d9807f0076022c602807f1796014c03f803b012e0e7ca8394d1065e0d2c07440978076502c04b408b96ce0e6460280838d32300203fc05300360dec05f81b30002020c8be807f04da2fac5bb8b0b17ba15b473f407f8106014c03f81b3017e0dec01d808b081e534412d80af0c09022e029837b010645f400081b30076059404581c8815f245c48c90d91052491c05b408b815e069c0ee8afb0eca2d4a041c00100a606cc05f801b010609b45f58bed16ee2c2c0ba83bd17ba05145a2408382ca000402981b3017e00ec0388917123243644149247016e2dac57f8b9302ea05145c5407f817e014c01d801b034a099403f94fd2a0206cc077808317e22fac5858e7f09a603f439840838002064c09e820701160f3c2c0821f16d501fe0d280bf0076006c03f826d17e22fac5f6839d1cfe134c48b8dfd21b2258c3c3851704022e3203fc0bf007601fc04180ef0116062203fc053007603b403f8bcd017e2ffc73f8917225206943118bda81db069401d8053017e01c448b937300ff06cc03f40bf80a60dec05f860f00a60dec05f9423036600ec00d816501da000409a82e7296a06b40d381c996e22e1c58287651781069e00081ff015e2dcc5c48765160d04d6000801b026a06b40d381ff170e03045e441a797ae03045c44135874a0dec9bc895f0b76262415340bf80a600ec00d81a50366073c09a8bf1017e080c5e8413586f6064c03f94d129fa03bc09e820702a60f3c2c08233167101fe09a81a718062c445a5807f03bd04d65e681351791069e2c49587122e258cac58b1504662d3a0d2c03b003603b40b280530076064c00d80ef034a53f409e8153012d06960c9816d010605843dc8fe102a606265cb86991725059617e8052812f2e5c5a986271711014e0298b9b0076025c5d28ba9032609bc73f891721b20f440b28b5513ae2cec1de93691601025e0298ba900a605945aa826f012e00ec312844b170603045d3416580a62e6c01d81ff1739014e000805316fe00ec1b5805303aa07245ca805300760dac1c781d5041a30040b28049012d05960298bcb0076014c0a6cb6703fe2f62076c16516bd03861458b36815f2d740ff8bce812f00ec00d8001015e025c5e68bf117562e041c7836b03922e5c0708bff09a60a2ca968c05120a2d3a070c03b00362fc40008b8106d60e3c1068c0301c22d3c602801b179a4da458a8233296a0792070c03b00362fc40008b8106d60e3c1068c030d8e301204bc03b01da025c0738ba4812f03b45d480ed00760e745cd826f0d32502c05780e126d2025a076c0af000200ec00d80ed16e22f0c077836b14f22f240a689170c06161c16f40ed80a600045bf805300362fbc02980af0076502c0768b94829b0744a818315041503b653c836b007603b425b89dd060503e67458b7281db502c1ce87fb02f218146fe891721b20744865820b0aa20c54477950308e62e22070c6c713ae2e4a057c03b01c200ec124803b015e00ec10280ed00a604ec01d40ed8076006c5af87fb02f20b2c5ad86051bfa11cc48b88b721b2154486540e1979a2da40ff8bda815f14745ac4053a6d2014a04bcb01167646a403fc1ef0465014e7da803b807606cc000805316362bdc591803b164a1d0448c882929262c9c62b8b3080a706bc01dc05300764da45984053835200ee2fe81b90002006c0be805300760eb407a807f16da2dec5b884d305162cdc1ab8b7f0dae0b64aa18dab170101fe07a83ad003601fc5cd826f174a2c0473f83bd1752245c59d86010496258c36f8dab063501fe00d807f00e601fc04b80af01da2f1a057c5f9100208e40bb836b01ea05f40578e7f077a245c48c8923169a20a441f81892926015c5a18b390bc64ffc5a594c7068a37cc174823d047e11cc23d90e7116d02be3b58829117e246402b807127fe2e4204bc07f047203d404b87ed178d025e00d80af00e239fc5ff876b02e2219c5c88963012d02be48b891912c620a48d48b4f04c2025c191407f81ea0eb40be801b046e09e40f9807f1b56052c16c82f30c322e5203fc3570dae006c03f8beb04da18345f8407f86ae1b5c07c8357075a03d436b817d0002006c1c2860105b20bac0d3825b0b76550c8be880f0e7e1f6201dc053054600ec03f8b3b16aa0a1c5d2407f810a00ec1688b5916c60ef459a403b80fe06945cd826f174a2c04269817706e6181448c88290312061c01d80af024e00045d28ba9060a2e9c2698605122e229c8948b55133a2e740a686e508e6035c0708241097236ac24687cd1732052c449809d03da0e4c34a90e483db2e741fc8001060a19e41c285f917064a6407884bd02b607b43d782091dae33dc7f141a58036096c302891910520214a4981f1034a084e3878b5e83e31b4c5b341a580020c140d2836b053626b20d2cb5d028b178c9ab4085934a2bea03fc08500fe2e6c5aa87d3174902161708b6880ff006c12d807f05822faa03fc28916d20514aa140538002006c2fe807f00a62db457e8b7116ee021459b91a916fe219c4148e0d12c6) (ReplayFast.packedGroup 6 0xa5c5f2804917520c741b582a9041a11943a98bef0afe2eec2fa85010aee4cbc2038016804701240118ba880ff01fc024806525f61dfc4bb8ba91802023c07a8bef1b560ea40a58b95112e4ef40ce40d9973e1edc5d0407f8092053a032cfb3009303b40128049019e4452024c07f01b202c4076806509062fbc0d78b310c0a245c86c924700922e52032c06501df00045bf406581b20194058c14117f9019606c802501da06bc59881b30c0a2464414891721b202c41d280e9169a2ff44ec8c0117b22c4caba812528da2eec2c9869b00ca2e5419687b1032902c65f780ed035e03bc1a5834d166202c45ca832d1be6210472240ef81da06bc05883ab172903b603f81af01b22ff45b38b31087a2f62074cb13180205d45f240d981b201feac8807e81b3001c06c8bee81cb1a1c18740db905220d206cd3750036264c27580cd8d6a1cba065c10304a103069a09584817f2fec0e18be0817313ac1b4408f835200ec0008afd16fe00ec000808f035e2db2047c03b001a00040128b73000e2dec86784e712462e0441f837916fa07d45b589d701c100ee0d480070076022c0478bfd17b2433c491883f0eb2029e02b8289172a01245b3408f8076022c3ac803b01162c4c6009587124620fc1b9800717fa0a6c02b828b16ce2e541908b4c811717e40be80070a8a00942f3808b06f252d496e918b0c7a11dc9dd850d024213ba045c0252b22001c2a2808b0afe19e42c482c7235e3fa458884e517ae433c48c8829219a1dd441a408b804a564415480070a8a17f40458b01174a2e9c1b9860302ea246448d8b9f1052228c41c88352b0a02ac092808f16aa02e447f8b83030a1e2c5cc87d509ca0f7c05340b981ea36ac05480ca811f02ac0129591174e02e412e92af011e073439f936d170502e600382d0811f03c41d885f9299a1144047835b02b614142cb408b800e009404586031232248c41488a3107e20d4ac2949300ae02ac09280b9018202fa065c0f10422056c1f480f3034213942d940c181ea36ac05483b102fa15142fe828b05b22ce45a182110a9e0fa42d981a0817f0dac012828916ca0c7414a828b06822cd412e9497255d02e6055805706d6001c0128bfb17222f8418e829505360d045b180a901ea275c6d58b49042209341f48617056d022e587828905162bec57c8071819e17ea01dc1a9035e001c01d807117522ff4602808389ce2f62038c2a9004a179c0418bab162a022c2bf8587082201c45de408b804a001c3018919124620a441f949300ae2f9c5cb94d7169e0a1427d8b68810700942f382a90a8a020c2bf85870b02022caac8b9900e31d84038408b82e2001c04580f50172139c5c48601062502e627d8b908117001c012808b051209d2045cbe116c6535c1344083800e020c5d28603132e245c5aa896309f60c6a041c17107220dac3fd8007010603d404581770c0600b499d891911761b5c41486d52b0a08c4155834681172c3c57f828b0c022be2041c3910c064cec48b890312c61a9201dc0070a8a009404194f30076022c5d580b785162ffa045c545000e0094a79803b016e022c33c408381062ea205bc0070a8a0094a79803b01162e945d3816f1739022e0458a79031e2fec2668bd680e31f7c1ef923f0192047429c4067804a56440d589bc800f009400080072b222dfc01284eb00ce04cc03840b1966203046004071800e0094ac88b67023e0094003959117b23004ac3891721b246144254067800e019c1d08025036656442758c05162602c45ec81af16621b14101832f29a2524c41a95852a060d345f280ab024a245c10781c700e102c601280072b22300434c839d1095019e01280072b222d9c0d780d8800f0004003806726d22dfa033c0070002019c5c0802509d604cc1f540678002001c0588b7f004a033400085d11fe205a41e6873f0a6e019c5ba40b18002001c5b68391004a1a645be80b104322dfa058c3eb000f009408f8006815f092458f409788fe1af4100833104523b342e840718afe46245dd4007800e26f45d48007137a0dac6008b310b120c741c7846480470dac6008b311392036a003c0231c1a0094011807104322ea40128219180a00940b88219000e2e52041cc0514f23002038c545004a008c041803b01ea02a41d681a909d617f40388ba716022eac33c8b9d02ea4e945cf8b83012e0bbc2d980b1173101c607a802501520eb427585450bfa022c0578bdb180601c40ba838b17ce2e5c04b82ef0b6602c45de40af8a8a00941c88a7902e2063c5eb8b9309922ee404b82c717c6180c99d84f9123212a49d7409789d64f5c1ef80c912fa1492045cb1514f22c42041c0f5075a13ac11b80cf2b3a0b4c13c4023804a13ac01182c30352009401181ab12ee2d9c5d480250356097c06540238046014e08f8024804706a42a282ed0046014c142803a80472e9c5d586790045014e1c6807114f2014c6004071962a0a546014053804a13ac93783cd0bce438c39f806714f22f5c5f181d7064a2ee201dc2611675009600d807f17de009403f8bca804b00ec03f802500a601c412d8605122e436492381b30116541c5ca407180a606cc01d802500fe30040608b9517fa01c448b9129012e022c3118bd8804b01fc5e5808300a602bc0f581b300fe00ec43b90d9248e02dc04180af0df6014c000807f0076))))) (q (q (q (ReplayFast.packedGroup 6 0x340478af701524e0c58040a98046001c587800d004a01c40f440838036009401180832b222c02053c1af15ed006e00d80a900f6029c006802506e6005c5f88aad1666118430181251246121c41f8c03122602aeac88baa815301ec0538025001a01c41b983a705c6099400b8545000e180c5ff89e1169e023c48b8919166643644148461106a0a2c0958127015a2eaca7e859517b605443e5888d091a07dc1968201032a3f9c13e810702063b3a053c017043e2f9a04fcba9172a0c5c016409b80462c4a04bc023001a2bfc58093a506f65304588408387220dac00683bb04164cec3bf83150dae1a7203dc02300f5019e87b83dc80a72dec2738b7280932c7ca058b828047012401181a916610126011800116fe0094029802300ce020c006800117fa11fc8f78bd90092026c04b8b9481370e4418b88f524fa23dca9440678046019a045c4e70625021600380250afe161c04287df176d0216012857f0b0e1f7c1458b3c80a7005c60281b3002e2eac006802500920864038863480934da40008b7f035230040d9801b00920034029806706d605641df88bd16622fbc0758b9480cf06cc5d4405397520dac1c8831d01861192024cc0114f22ea200dc0171809006604d809e801b00640d7806700a62d7c00d801716d22d6c00c800d16aa02145b1804915f6022c59a818f09922d5c0538b5d02162d9a053c06700a602145b18b5f003613ac0248afb003200340ba943916c9022e0298067010a2d8c5af801b09d600642fb8377299a022c2808b670a520f6c1ad84508117019c0298b5f003602145b184eb26860642042c05316aa2d6c00b84e716d1019e047801880a7014c0d7801880cb2c4ca498be480a7006400680530092019c01280850076022c03286030c0a029c490836b051209a4a5a80a90de20a14421927c815352d45e88bd7021608ea053c4c1014e0c941bb80a917b2075c5dd40a9819e459c2e680d127ca0c94a5a852908a246bc1ad83da814f53cc058408b86d62c4c58394b50de205ac588408580320034029804900ce009404280530032003403286050982180c144808b12ce25bc414883f292605645f1943917c1022e98d86a528722372042c04900a60e6c0428b0709d61bc499d953728722c42033c39b05522e7458086f1263600948ba933b12ce075c260857f10522e64ac28835024a1ba43d4406582ee0dac1cd89171232248c414883f2b0a09ec1db4053802e00946028019035e2eac14294f3169d01260d4801980922c64029804900320194598839b004a019c5948b250de2075c8ba8b21099a042c59640678736001c34c8b2d165e0a24a7e8b1e80cb2cc45938b1b26d22bdca4984cf10cd014e0298049809201940ee80250bfa2d9c9b48afb00ce2d6c745820316c620d4ac885b9296a02ac5aa93d7166a0b140de818e80cf07745ae949304062d6a024c04900cb019c032808b014e001c1478025002e04ec5e89591296a042c12b8bd7175e164c12340a780ce019400c828f179e2dcc13894928117022c053828f003200945e88bd50d4a2dcc11a84d512ce2ebc414822e814f005c09d83990d320a3c00b89c517ae53f412b408b80320a3c3528b73179e50eca4940658116005c6028025002e17f4ac880650b72251a045c01717fe10f45ed40678116019c06e408b80ce01ee00b8b1480cf005c9b4813a80cb005c5d54053802e2cca024cb69002f0004024801716fd01260338001002e03bc00b8b7b009200940298071002e0382024c049002e2db2029c019002e077428f8017009200645b64017802e014c032808b002e00941bc807a80cb0194047808b002e322c109408b8092019400b808f19162e8203dc01717b22ff460480a680cb019400b8025023e01ec045802310c1022e012807b29e62ff414488af16cd01ee01180491751005e03d8017009200945d3808b169602a45f180b905162fea054c07b002e02a4588808b169601245d39493105222fc48c8057050a56ac5c98b6517da0ff41e38bfa811753cc012407f81ae49aa03dc01700fe034c06c8025035206ac04580ed117e230c41488bb0c0615fc03d8beb01e2181203dc5f902fa20042809157025211dc23c835107824b2c93295a50d1601ea078c1a90116009426684d50d522f441178bae81db06a4045831d06d600940d58057298e0e34076828b02ce1edc5f540ed81da1edc59c807116a503b65c68b4513ae2d7a06cc0d3004a01fc00b81a90356178c28785f902fa0aa4024880101162e745808ba517420364266915711fe181423c891912360f0441488392b0a04949d6912d12fe2e6439f857f27a1034e03f80170552012401281ab035203b406980f105162be40ba8b4281e306ac1c280cf255e43e497093a10e0a4b2c39b87790cce0972076cb0f02ea2f82069cb9f02ea2c02054d369002d01fe02489bd002d008e3e28024802f005c0248ba918020dac18e802316ce00940548b3100fe244c1c182bb01a622fc14881cd056902a601280a9075e023c07a8bef299a1f8203fcb13180201245d4831d06d62cc41c7827f08ca164c04e8bba804730040248ba9071a531c45f88c3105222ec0118025011e06a45f78b1301d256140928bd928da1d4c5dd401780fe06a40248ba918020c741b5807f16620e3c48983651186052c45d802500462d9c0548bd91802) (ReplayFast.packedGroup 6 0x2f61268f8a80e311b405e804980e22e640db804880e32eec03880d5050a2d5a06ac0f3009101c607a828b0092035403840f580922eec079d3551679035622f8bb680e32ef401080f301ea1c341d98bbb01aa01c459e40f5851603ce5db8bbb01e6003c5dc80211766131c53c8b6e81e72edc5dd804909e614d40da8b031762003c5dc81cb0042131c5b740f188fa0082077c197295a0662007c05301da03bc2ee86bb018252d430a800f004103be07687e71ed503b6060872e81d73dac00040e9a9e60082063c71f2179030e0d88052818313ac01040bd817a030c06080c71de502b686287110159039e37d8def004103862428f2d0d4e020a06ec6ab1321036e272802081b317bc2d0877c81ab2e645ab8289176d034e5ff8b6317aa0a3c59640d18d92128a063c0c3083e3c22061c0bd018210d420e8ef4818310e421b819e817b108ca9e843b084a41ea016c02d22a102de7ff92b113f902c601080ab8bb602aa056c71d214d02ae27486148153202c5bd40a789420082051c4811092296204fc11f0041014e00080528137117402583f0812f10b404b40018002041204bc0010add023e0008cf8811700045b040858002135a041c00109bd01ee00084dc80e700045d1406580022fe202bc00117e5014e0008bf6809300045da4047800231aa01dc00109b500c60008bd2805b169497340278f5a4fca012c803100a01e2010c0010041008e00087930041006e1d792f8803314cc12782531e51005e01c864f09b1003e2e4897d0e9a4f92006c49925d5001e2e58263000e1f742169066800f10e4ab740058836028a000c001004a001cac8800516fd001e00680ad01ea009400784eb000e00142cd8b76801f003c0d78016801f003c0028b7b1636001407c4017800a005c0298b6c802f005c5c0400f802e2e04002c02d004e006c012803109d6001c1b981770afe00341328017180a2fbc5ec80190a1e008c41a9585024a04ac093946d001e2eec1fd84c91662181400289168047005c602800d1052080c45f8b31155a06bc5ca8057175100660068025000e2fbc5ec8017180a008c0748be500ca16341018bbb166200641fd403197fa005c6028bd91d16139c3ac8b30805b026c013c0252b22006c006802d004e0094038803100760864023804900e601ec243812506220c5c0458b9080f70e441b587fb01162d245c88be10526015c18b812d03760302024c03100760034012821900e2008c11c4047801a009410c8071004616040b88aff17161d84042403b805a00c41b5802711fe1f8c46188bb117a258c93e833b0046003400b85fd037203d47ba86050962262a018c00d004a009c016801b00462c041b98031043200ec02387611742121ca30812503f6060a023c0230f52061c433896317062e94a478b9c8077023c0244031804a179ca93815f0a02143c19d88ff004a11f42bf8023001a09942fe81b9032603d47ba83fb006203241f480471e7240e477080a1086201744aa83d6804f00b400d800d00760dcc012807100f6020c01382190ec202140398aad090e022c5ea8125165a080c0c34085811e031c0e880970109009e041807b007600b4012800d00e2006c01185fd013e001c058857f235e222c1808026813f003404f8073155a022c5fd8b49165a2f540ac8139031d027e2a28446810701ec006802500e2006c01185fd010608640ae80b100e5020e011800d0bfa02c4163407b801a009401d802d003601ec04182190ec200345d2809f17422ab40738b1e813f009400d808f0b0e2c7c5cc81d10af6025e43381c4810719e4012800d174e2e842c98aad17322c7c5ce810b1d162e9203dc023001a17f405883ca807700b400d8023001a009403880a90076086411c8b00807700ec0118b01001a0094038802315f22c2c588859316060a2c0858b0e8077003401280710046101410c8b0f1602008c0f4402d803600340128071007600b403d801717562e5c5f88057117e20a4ac29493024a2f9ca3684871db900ee006802500e200b400b8bab169e2fc45568b330076086405b403b804a005c60188df1dba244c08588c317b6190c5ff402d802e001c31a8baa8037003400d808300761fec04b817706e6180c48b802d013e029c1cb82932676218c36b82310daa2cc2016c0252b2200b2053c1af163900b604b803b0c0624644149585024a524c491883f122e258c00d802d274a463402b8ba7173e121c5d0402d801a00940388b83167200b414588ff04322e4204bc01b0106026c012800d00e2008c57f80a715f22c041b881e1063d020e01d80970106026c04bc179001a09941b9821f08c2180c0958127122e246400280da810700ec00d802315fe025c011800d004a01c457c8371017900ee00d8017180a009400b860312462e5c41f80570155006e00d80830c06030c006826502ee0dcc48b8919105220d4a4995850256049c0028b3100762ab45f740c3801a099400d808302ee0dcc3018917123220a441a94932b0a04ac0938005004a01c406182192a02003406a803b155a0202061c0252b220034132801b010605dc1b98603122e24644148835292656140958127000a248c41f80c300762ab45d0888b0059030e1848b1e800b258c86c87fb073a51e4a3e93771cd6070400240a78046029a041c083013502c655681b8815b008c7d940a98046)) (q (ReplayFast.packedGroup 6 0x1ad435c900b01de0184044852b10fe1c240c486b90d6a198401882250436198c80580d300ce018432f80e301de0224295887f0e12036444388cf025a3e64078835281b33b9480f90510dde43b40c8905e80c3034c03386630062402c10d82250cc2197c35c86b70c92481c030905d1dca407c8308f951f8e093c08a82bd0082418c28785630b61018606983f500ce15fc33180312016197c35c862b00c2428c06c818f1f410186018821b01a6481c0cc80610cc6089433080ef2016066e967852a80c3018402f8fbe8333034c033866300620894805865f1e0a3abc0c78eba81a7089433086b901a506562958515110e233c0c3c0f107b9060e0c190591dca04ec828418383060124096907883073bc40948efc80cf019c0104089830e4172033c1950cc600c4112866101de402c10d86b50d721284033923b0111019e23e86490a1e019c0cc819b111a1bbc0c1926704ca43b483e9051223214aa0cdd121229e0f74295905c80cf192477280670311022610d8195044a3adc0444199a03e04b481141838306417a0c4cee51de23b3c0c48197a1da064613292668113198435c81950cc600c411280ef2016086c35a8649032222540a182a906660764168887f110e1c2490780891de243b47674195a40e198c01882250cc203bc805821b0d721adc315802108fa1284ac691411ffe065432485b50a1e065c12790a4832f466c44388cf07ba3b9480f8fc7057a418a0cac63f02c1064e2b08408831f146c1d1418bab1a15847ff8449043609f42ea9198831306247788ecf24d23c0a0c4c12d03061bbc8114187a0fa04b478040f3a00a04b476440318d6a00c400840df829a3c5a018c0df0d7205440db803081bf1ae40a880310d72054407986630cbe037c7b58cdb2b3a0a2c63040df8cbe3dac5d4401d8c56037c00e9140830b41947838159213d060e096814d20fd05f68548f1b217e04e4ac6908e82ef4c749588eb91ff505c60b8812702723bba0b8cefb029a415a071c0e321023c140969060829346ec14c41179e2e4234096907081f303e4834812520d903e60ac8049215d03be8059469008a3b92071c0e320aa04e477640e3829a05da06fc62d07ce11ea06cd09720fa55e47e640d381a641ac84c814d1e19034e069906502823bba069c08b00923c1a05fd3d512ad02a68328f07025a420a02bc1b700a5009e39b94e88023038c0778b4917fa02fc1718bd5165a02a401388110a8a03e45d289cb00ae008406984e9036a03645878bfb022e22f445f90d912c620a4a3e947926b2052c06f877f0c7e00445f0411781f20a045d240ef81d22ff205fc0a9172202fc5fd8bfd00ae008427480d8817f2cb4054802701f22e9402b87510ebd009e07c8ba500ae0084007807317fa2feca798b49230e2e441428b63004e543c37e83890e0621945bd8987161d02a65968beb01de003c0398bfd17f602fc5c883b505ee02a45f040bf8042015c07c8bfd29e62d245d2870300022c3c5bd8285017e10fc5b140ef97d62cb402b8811022e2fec069940b172206d45fe8b0f1b9a2dec07c8ba5071e0cc4a5a80ef18b22f8208bc811165a03e45d28a7916f6034ca0583c3172103e60db805681c706c402b40c78e3a031a062c2d101f22d52039c00f0186014c032c02100ca1e4c2f884e909660642032c02109d2019400d877f0042117c2f882e50bb601cc55a84b30afe03140db807f80fe2e845c18b1f14d62e7a062cb91165a2fac5358be080ff045c062828b168a0ae459c406580ca01fc17281b701c618ca09fcb4116b60a145ce40e38be2008427484b3036e1e4c039814917422d545ce8b9f01c604fa0a4c0210bb613a455a857f0be212cc3c98073136605245af8b5d01aa05c20a4c0e3050a2d1409f8b4280ff01940db818a80cb17c401084e909661e4c0c8400f801e2ccc0d88064801f00840078b4f29e63012007cc0502fa2eac032802103062da427481b5162a06145ff800f098e05246018b81069a07f45f39493101a219c5cb90d900fe37ca0c2c17d05162eaa0c1c17d050a2eaa0bec1b700c905e608b8b1e812f1c7404b407b8cee12b438b807a82df3bbc0948efa814b02940b741779df2049c7824175848a1bcc014417189f21c520b7c49308f505ae04491bb00d501ee03d815a82d317bc8ab407ba35a01ea0b3d28d02bd059603582f10a8502168d6808482c30634a43415380260fc209fc13f09f2054c06a85570335024e0b08092811b104c046415f88261a82042c4130109020e209808280f7104c03d415d88260f620adc41307fd0126218804882b310cc0244151899601220a7c4c3009105362168048828b10ac0244141886e012209fc583009104f621380488277109402441398842012209ac41f009104ce20e8048825b106c024412b88320122094c4170091049e20a8048824b10ec02441218872012208fc4350091038621580e0812f00e404b411d821e032a04dc6610135009e2fa80268003449c000400580720012085c01f027d01ce0858072811710a40244073a71a022c039809f00ad01ce144848300e5042e01085f50b4202aa082d03b0e2e40fa00cc2430b22006207ec24f0cae09ac146889b113224ec384861e81f30b4415040998132025401740f5a7424502003c00708de0122079c4d1009103561fb8048817b02f4795824f1e7d) (q (ReplayFast.packedGroup 6 0x44cc13e401b80a61c3400d86810dae06dc01180291022030c01084e90bb6016488191050e0207e436484a30192033c07f955b02f237cc1ce881712da21ec018808105ae03dc1e840318a6a014a00dc01b00a6008c0db870d005e00a6029800f00e617c4022401b80a6001401084e9015617bcac690b7215204cc847400580a6008c01084e9003600140db9381001e00bc8548151005100be3708029973a0a2c5a080e917b10016029859f08b211342d285ab08c6006c010802309d211f49c0800f0052085c018800520e6423c80d806322f246dc017402980a60084274802900633c6c38b8f068053014c01084e92702003c01480058e2e1b743709065000a420a014c05304fa03fc06b80572702003c061931f02f22c9c59480e9046e43cc01b401b80a61c3401080c309d21a0401488c70942014c01080cf00461c342748681018600a446380590dfa036400d80530efe167c02b85a50afe01fc35c81d28053014c34080210bb616ac2d3806500b21c04aad86c92ac1008e029870d00461a0402b802109d2176c38286c9018a128a011c05300461c3405788110be201cc018402380a6008427485db036e06c405780230be2041c2bf84630b4a11342cf89fd104600a40b6877f06920d5440d807f019e09648798221042e2e543488eb7026e041403d904a820f014c01080af036e13a45648b6705122ea2080c4ad0cee0212022c3af0089016602985db0d020162057c053036e06c40808289015d040602981b716aa0a2c59a80e916cd03163868021019e0312079c62b07e103be0da805281cb184c02940e388ce014a06cc00b0d8502a61d7829c814b17ac478803a811b0464aa3408b9e2e429409c908c810b02140ad408980c20394361406f828204cc0458ee280c3002c884405d82e202a2027c4e10bb6117423186150212171c8974041919a23c40414009a41a00240204031808a002c1d7910900622072026c77f0ab50116005804e8087094c74b403780ae2ea460081a316fd00c634092670d8500be01b808c8017198c018802f2016002c330865f0d6a1ae43158045044e4aa485290652052420c021824f00de21fc4998709032e42a2022c031005e198435c821d10e602a2021c0451a8a05ec964824f214500be08780530c261ae402688730cc2010c017404d80161ad435c86b70c56249a021c16f0276012482b402f8eee1d54096908680170134017826b001500be017821b2065002e35c865f0cc60894030800b008600bcac692cd01e201742a28649011202948598fd920323ffc862890b049a04347a840a58086192435c865f0cc60894005802f259a03c4ac68545009a18ac8a0805d011200e405283dd1192234438488370ffa19f48628fff201e357480381d91f4a3d24154818d0215029635b86b9044a01840058043005e4b3402e850f014a04047e840a58086146c28786490d72197c3318225001600bc96680f12b1a151435b8061009a18ac8a0805d011200e433080d9014a403c7c79487036a16d206cc50f10fe1c24689806b014243147ff821502c23d22052c50f007218ac8a0801f0a8a18b4324900703b20aa43a2874901a643140aa8fff0ad2396c10a8f49014a051a069c67d02c902267628ebd1e2a3c2c0228fff218a19f4399806b05e222344489121229e24341ee81d90e921e5202ec0491e2d00be0268061044a198c324802f1d9603c4086824f0c823a6a017c089008600e402e800b240e013402180610436198c3098fed1f7609ac017810d11923ccc0508d128113022402182250cc6197c3248ecb1e3a3c3402281948113010c33186b90092404402ec04d00ba011a026c04300c2002c22486b9009a01247c086b70d7201840058089009a086c90384490cc6192430985b31ee23dcc7ad8563049e0af47c3408988923e12026c04300c2002c224821b044a198c32f86b50d721adc31586491d3e3a747518ea5008a56b443f88870e12233c8a080f100b60f74912851501a6062c7504047806e066a021c66120e21984331822500c2002c2248eef1ffa00dc2958887241e482c7bb400b8d72198433180610016010c112811720ae3bbc7fe80370a5621fc08387091a623dda021c21b2041002e026800b00861ae409680610cc6197c35a80eb0c2613d4804959d049e011a026c00b0d7204b484640438d72002c0968049210d002e11286630cbe19240058ec31df23bdc02295ad110e233c0218ef30a2a061a021c2250cc6002c7618ef72b5a221c467804500c2184c017c6b90d6e1924017400b8436089433186b90d6e1924094800b01b23b447608ed3008a56b444388cf011200be2da850f030d002e464887f0086018411286630d721adc316864901e2038c0228d452b5a076495183dd00163c2c1548e990a1e23140a191dd009a02942d885b50bbe00bc304891481c7089476540d980de1c24876922504ca034e11286b524ce3c6a021c21b044a198c32f86b50d72036402180d301e63be476a8f150a56470443f870921da489413292671e3103667568eab1d523ac403780450a5621fc38490ed244a09949338eb281a7034c28d82250cc63b0c77b82b3049e03c40b940d38a36010c10d82250cc61ad432480f107ba23244688709106e3574760806f21da489413292671d8d0226309806080cf01bc33f40618436089401886630cc2) (ReplayFast.packedGroup 6 0x20c479893502bd005e0168fbb14521c647ed4007817e005c0c68697000e3f4c75f8fcf0242008401783df290e050c89b8fdb1ec20b3c7f087190e4a1f1c5fd40179d7e3f3c0908073002e44cc7e040179f9e048422080171f9102fe75f80db024a03947e940b980b24574953881c814f002c060809f07ea0172033d2432466019a04fc09f01be014429680af01d603545f74095813e02544458ba0812b2e8460d80bf0171010e006822d0272093c021401984ee340a005c09f01be014400d80c1012a029c293852d0a5e1914076800b0d563edc1128223004a539c16e959d015e03540668b4501960b7400c82ad055e152429840cd80ae027c0608c93187e222c00c40a78212030405340b9813e033405a80df004202e459840cd813e2cbc007836f0182008459884c716361cac18e836080f3033c03c4037aada058a017c037004600ba03cc023109a01e2013c0eb0002009a064c68501b102be02b80f7001e008407a80f3016a038c3e080af0b62461c07780e312562c1a057c02100b2030c07187c1018200c406680c901f223fc07380cf1b6202bc3bf8b2517a22e24a858b7281f3008435f80e781ce04fa07bc0e3018203dc018805717a22e7453c811b17b103de01080ef160e038c5e78057173a072c5b980f5898e2f62079c0b500a1038e04f8bd681bf16c402840d3a14a42340939070818f424c85681391e3d02ae841908b028a415a046c66f0d3e46c4035407f829a0514788407b9dde048483740759f9e05147eb406f81ca50e4008406d820e3f2a017c09300e600ba032c06d00de019409c8f1080db427c841813d1e0d019609a806e80ab415c09a906e8093008408584a0807b042c046401d82160172006c00d003a022a019c01d001a00cc77b8f01026a3c3a019c033024204e48444033a13604f483e401d81ca003478b908d027642d2006c00d1e2e00cc024801c8067037c852401d81ca42d2006c021001a00f400e907100aa21cc8178e8300a2211c7ff8fd5218a0bc4035888d1122453c8fb80650a8a024c2ae808114b2126c96d8fa91e9a404c41780330c9218ac0ec914105522312032c0511ffe4314439902f108e3f540358893241e038c29784811f5101568388021001a00f4741958d2296004caad80c7092200c201ece6d1c0e1984329401d801a3bac78786610d0a00746a983ee803b008c3308d051d0656348a5809300260fc404080c7092200ba006c00d1dd6014400e808107da007404092db1d8a19442b28ebd0ac643142ae807b012615146828e8309363a64439803d1da601ac446914f03b20aa40158f15246a03d2015c7c301a500767dc8ed301ca038c780807f0a5a3c541668ea3108e3ffc9588ebd218a3c4c17887c304e612c46538177190500360558121024a01b484b800d1f7240ac75c931d00560b347e890c509323dfc03581491e910036092812100da425c72d8e830126003403285010bae124400e8074801b0fb4439902b001a3d2404985451cb63a0c01184910bae495c2b590c51fa20bc40358891112647dc9078a5905323e947bf805501e647d2036c12101ca03dc2a280810ac6159496d90c51f9a402ca34887300be194481382f100d62234448914f23ee076452c815705523e84089806c81ef03947dc902701c601fc29690a3059a211c7ff92b11ef63f3486290a104e60bc43e18b6502ee2e4a071d147081218ac0a940ab82421a5c07c80e520b901f6072809b0e5e0042037d08b02423bea028c0210216014408493e501550146037810b00fa044402880e325b60fc4aad862b021e01c2071c0e3021603dc03892b1022d03de071810b2b1a03dc84c8f0d0272421a08cc17f0a0a126a071c10b006101f608580e300fa452c97b81178e520042071c10b01c603de07b81410276420a07bcefb02663c1a071cf0d01c6004403e92f72296042c39440e3a10e04e4085909881a71ccc069406f80de0042056c65d049a03da037c0e3004201bc04980ac80df042c084806f2b1a045a071c10b01c6008208bc10b000e0424053410f90e64aa4115410d8d020362085c0c10021041e7e481271f9d041648394e3024503de242864081c7008c24f85c7005d01be0c1806f0306038c77381271de5038e0c18139029a414a068cce127da30c2029c023030243d2027c04f00a502ae0558052819305d402940c782d2014a062c49d00a500b60168052816f02dc02940b583b6014a058c9fd00a502be97c8052815b38b402940938bde014a040c59900a501fe2d3805280f7168402940738b3e014a032c5d900a501662f88052808b17cc029403789c2014a017c61500a500a62ef80528047176c0294011802200160298005004213a406380b48037182c029400580a6008427485db0e1a00a4340801b019e00140688700800b014c01080050be202aa00dc0530052006c002802301860084274870d036e12742f8800f02f2016422193e501fe014c340870d004212742f88701047e17bc36b86c11be63f9c04993ed010242ec2a590928053014c00d800500460084274802904fa12749c085ef0d8208043dc8093015900a6029801b004200a408180e301ae06dc00280c30d8200dc02285f1001e00bc98f90b7164e2cbc2c28b28808b014c00280b0806f014c0108005006d00a60298005004600843428029006f17bc0554029a522)))) (q (q (ReplayFast.packedGroup 5 0x19402880070cd61a2c349868f0162005c0ac812120ca42a481490ad000206fc855806b001e193439987c3111a023436c87ce802f1a5c032868f0d261a2c7838f1b1db23c7c0a287131dde000478e864d0f860232000c62b0c6e01bc29693a100021dca001c0031e2201440038021002e3bec0118873229656347ff8ed900b615140188f1f05e201ac44891f702ae128408a81611d69005e0018f1100a201bc0038021002e036478383f5014e05c401880332ab64b6cab6808b004e5334765802f1d35005e78386870d021a143418ed91e363bec06382f1095a154c033400380a2001c00b909f005222cc7d180210046420c00190ad00661a1c8fd90288067008c03788c7014e024c01880370af9000e0018e530042008c841806f00c2029c04980310abe126caad92db214a009c7a394cd201600be12a8b4c80530144003906500ba00e44398fff205242b402f816a802f01440038017005e01bc02e80c90e1a1a140c9814d1c2e00cc0a78873229656347ff91f52042007c2a280310aba41dc7bb82f1096241cc00680a301fa3e5c7fe9487118a2224014850727760372019c05d00de02bc064402f80a2001c09c802311663e7401a811500be022c02384812012211496d822110b6143c2969041025e0ac484840178042053403d806500a201bc00380171f7240c4166931d256202dc7c1800f218205f4258827300ee05dc05940179cee019400180930062158c2ae849b25b643047a7901710e600cc818865704aa0af2003c00702163f3a003c02100823f242608007002e19840178fcb026604e47e98ebf00de22cc8d2821d243a3e240188fc11fbe029c112822300c23f140448fbb05ba3f8415684a4805f005c00380411f921304011d14b2b1a004c018955a802f001c23e80411f9213047eb8121026a047c75f8fcb1fa648748ae806f254e02e47ef8fe11fba19343e186750e661c4c34f872d125e24c457480a519d5001e23e80411f9200bc0228fd7000e3afc2228fcb0ce2005c0818f5a802f01a40394007805e01047e48017018a01147eb85c700461304043807122663f042518673010e01047e480171fa6001c7ed8f890c961c640b384a6808b01047e483df01363afc2218fcb00c6005c062804500b2130423e810127ca3f6c07f871d1eb612bc05780d0808301b40208021009e3afc04b8fda80db01041e684c1029a01b42068ebe8083020c03a804081073f5c0168f2680eb1c7c7eb4073895e0212020c109098201d47eb8ebf004200e423e8041232d00b638f80e0802f116c75f84531f9e11047e584591fae005c23e84411f9611647eb867108a63f3c7ed864b0e32) (q (ReplayFast.packedGroup 4 0x42c0ae88cd10a24acc85240058016023c8378f4f000a11d2005cf831e4600b47bb40078006113c22d84630216420c82b908b005a00aa001c10b00024a5c0178003079a049c05582232012040c0848016800700bc00092970006001c02a400380024a5c00580230005002e0009297005e009c081806f20ae3ddc03484af006200ec4768709233a00a400585450ace100c33d90768053036411280610d0e00a483b8091204100c63868717021a41ca013c47d1f6e009a017c10b005e4194018800708fa3eda017c10b00024a5c01781091e8e0f3424480d28063042c01180070206088c10e8109023a3df481480bb1e8d00be08590830256427c111900b0cba0a0c085824d0c82040c7be402b82123d02014d041024e40e200bc10b20ae420c7bc80ad1e81000600b8001004f042402440178002012c08580170002009c001c003014e0042013c051088a008e085803100f9000e0018006802f00c40988010800f00440f1803c8007042c7db809b043a11f40188103204a088c084892904a1000602880e500a2001c001869700ca00040118f07028a3bbc34b806500de005c2d885450ac63c7c43991411db248d40158f1c8047001c0ac812120ca3ffc85680231a9e42aa011c121002e01bc2d8854510e600ac814401780621022000c0030d2e) (ReplayFast.packedGroup 3 0x149c00d802100a60fa4040809f0a5a143c4598007093604641ae834f1c62026467d80091b52088416d932a800f001c0018011000a015c59d802100a202bc085916708e2020404f81110186035c3958b170dae1f949354007800a01440088081013e02f411180070019003e067903c80173edc111959c800f094c7a0400580221984028806f021616c496d956d013645bcaad959d0222030c0778057002a004c39592f7003203ec11380a9000a2be4000806f240a0ca40078b4b16762d0c0e58b36800b042c02180bc8007000c04e80508007040c003800308b6118c0858109000a427c8328f7d1e8e03c4050803f0c9e))) (q (ReplayFast.packedGroup 2 0x14400286ab004a020404f8527003622cc0058007001235d424d400b80420014008866100a21aac29380ef0a5a22cc1f480570102027c2bf810b01d24904005800f00f204448b380af0186035c2388def012a1b5c25f88e91202003400f81050a16052c026400da4ee0002004c6610022014400286ab004a) (q (ReplayFast.packedGroup 1 0x16002810b030a01fc03d400180a2001c2b28000800f000c00e8005800e0014085800300c9001e028888f0001001602880050102563401086610022) (ReplayFast.packedGroup 0 0x202d4008400180060004002958d000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36625 : (runProg 6 (evenMask 217) (s36625,get4 s36625 0) p36625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h46 h47 h62 h64 h72 h76 h80 h84 h88 h103 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3147 93) 109),Z7533,(R u1 Z3 1)⟩,⟨(R u84 Z967 84),Z4176,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1789,(R (R (R Z5054 u12 12) u62 62) u76 76),Z1789,Z1789⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6546,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩⟩,⟨⟨(R u65 Z129 65),Z3489,Z7773,(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),Z4476,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1931,Z5547,Z1931,Z1931⟩,⟨(R u113 Z2602 113),(R Z6680 u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3719,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1396,(R (R Z4910 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u109 Z2110 109),Z6004,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2834 u103 103),(R Z6858 u118 118),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4061 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2243,Z6224,Z2243,Z2243⟩,⟨Z3000,(R (R Z7157 u64 64) u128 128),Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3260 u128 128),(R (R Z7596 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u84 Z1030 84),Z4252,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1825,(R Z5220 u62 62),Z1825,Z1825⟩,⟨(R u49 Z2496 49),Z6572,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3555,(R Z7808 u118 118),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R Z4546 u62 62),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1973 u118 118),(R Z5664 u103 103),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2651 u20 20),Z6741,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z447 65),Z3763,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z4927 u12 12) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R Z2159 u46 46),Z6064,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2861 u64 64),Z6887,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4079 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1581 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2274,(R (R Z6290 u64 64) u128 128),Z2274,Z2274⟩,⟨Z3032,(R Z7267 u118 118),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3341,(R (R Z7704 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1091,Z4344,Z1091,Z1091⟩,⟨Z1846,Z5439,Z1846,Z1846⟩,⟨(R u113 Z2517 113),Z6607,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3616,(R (R Z7842 u64 64) u128 128),(R u72 Z277 72)⟩,⟨Z1341,Z4608,Z1341,Z1341⟩,⟨Z2030,(R Z5752 u62 62),Z2030,Z2030⟩,⟨(R u84 Z2674 84),Z6793,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z507 u76 76),Z3823,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1473 29),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2187,Z6108,Z2187,Z2187⟩,⟨Z2949,(R (R Z7008 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4100 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5022 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2316 109),Z6420,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,(R (R Z7331 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3424,Z7745,(R u1 Z91 1)⟩,⟨(R Z1146 u118 118),Z4408,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1862,(R (R Z5486 u62 62) u103 103),Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z6648,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z319,Z3672,Z319,Z319⟩,⟨Z1359,(R Z4687 u62 62),Z1359,Z1359⟩,⟨Z2067,(R Z5834 u103 103),Z2067,Z2067⟩,⟨Z2795,(R (R Z6838 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z555,Z3875,Z555,Z555⟩,⟨(R u93 Z1496 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2220,Z6156,Z2220,Z2220⟩,⟨Z2984,Z7085,Z2984,Z2984⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4117 u12 12) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1750,(R (R Z5038 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u109 Z2360 109),Z6508,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3086,(R (R Z7397 u64 64) u128 128),Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3206 u118 118) u128 128),(R (R Z7538 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u84 Z971 84),Z4194,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1812 u103 103),Z5093,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2466,Z6554,Z2466,Z2466⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3496,(R Z7782 u118 118),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1210 24),Z4500,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1943,Z5581,Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z6696,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3732,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1407,(R (R Z4914 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u109 Z2122 109),(R (R Z6025 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2838 u103 103),Z6863,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4066 u12 12) u76 76),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1553,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1553,Z1553⟩,⟨Z2248,Z6244,Z2248,Z2248⟩,⟨Z3008,(R (R Z7187 u64 64) u128 128),Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3318,(R (R Z7611 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4319,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1829,Z5262,Z1829,Z1829⟩,⟨(R u49 Z2505 49),(R Z6582 u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3574,(R (R Z7814 u64 64) u128 128),Z244⟩,⟨Z1307,Z4556,Z1307,Z1307⟩,⟨Z1980,Z5695,Z1980,Z1980⟩,⟨Z2660,Z6750,Z2660,Z2660⟩⟩,⟨⟨Z466,Z3773,Z466,Z466⟩,⟨(R u84 Z1441 84),(R (R Z4931 u12 12) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2170,Z6072,Z2170,Z2170⟩,⟨(R (R Z2889 u88 88) u118 118),Z6948,(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4084 u12 12) u76 76),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z5010 u12 12) u62 62) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2282,Z6366,Z2282,Z2282⟩,⟨Z3037,(R Z7278 u118 118),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,(R (R (R Z7726 u64 64) u118 118) u128 128),(R u65 Z64 65)⟩,⟨(R u24 Z1099 24),Z4356,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1850,Z5445,Z1850,Z1850⟩,⟨Z2522,Z6616,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z286 72),Z3632,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1346,(R Z4636 u103 103),Z1346,Z1346⟩,⟨Z2035,(R Z5764 u103 103),Z2035,Z2035⟩,⟨(R u113 Z2719 113),Z6803,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3847,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2197,Z6128,Z2197,Z2197⟩,⟨Z2962,(R Z7017 u118 118),Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4104 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5026 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2320 109),(R Z6430 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3061,(R (R Z7361 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,(R Z7749 u118 118),(R u1 Z101 1)⟩,⟨(R u24 Z1152 24),Z4430,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1867,Z5499,Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3683,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1368,Z4709,Z1368,Z1368⟩,⟨(R u72 Z2071 72),Z5867,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2802,Z6842,Z2802,Z2802⟩⟩,⟨⟨(R Z559 u76 76),Z3883,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1500,(R (R Z4978 u12 12) u76 76),Z1500,Z1500⟩,⟨Z2229,Z6172,Z2229,Z2229⟩,⟨Z2988,(R Z7090 u118 118),Z2988,Z2988⟩⟩,⟨⟨Z926,Z4124,Z926,Z926⟩,⟨Z1756,(R (R Z5042 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u109 Z2364 109),Z6520,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3093,Z7495,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3211,(R (R Z7551 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z988,Z4206,Z988,Z988⟩,⟨(R Z1817 u103 103),(R Z5125 u62 62),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u80 Z2476 80),Z6562,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3503,(R (R Z7795 u64 64) u128 128),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1254,Z4516,Z1254,Z1254⟩,⟨Z1951,(R Z5596 u62 62),Z1951,Z1951⟩,⟨(R u113 Z2616 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3739,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1411,(R (R Z4918 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2144,Z6030,Z2144,Z2144⟩,⟨(R u24 Z2844 24),(R (R Z6873 u64 64) u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z722,(R (R Z4071 u12 12) u76 76),Z722,Z722⟩,⟨(R u29 Z1557 29),(R (R Z4998 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2256,Z6260,Z2256,Z2256⟩,⟨Z3018,(R Z7243 u118 118),Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z35,Z3323,(R (R Z7622 u64 64) u128 128),Z35⟩,⟨Z1042,Z4328,Z1042,Z1042⟩,⟨Z1833,(R Z5288 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2509 113),Z6590,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z264,Z3585,(R (R Z7822 u64 64) u128 128),Z264⟩,⟨Z1323,Z4568,Z1323,Z1323⟩,⟨Z1987,(R Z5709 u103 103),Z1987,Z1987⟩,⟨Z2665,(R Z6759 u118 118),Z2665,Z2665⟩⟩,⟨⟨Z491,Z3795,Z491,Z491⟩,⟨(R u84 Z1448 84),(R (R (R Z4935 u12 12) u62 62) u76 76),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2178,(R Z6082 u118 118),Z2178,Z2178⟩,⟨Z2893,Z6956,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z4090 u12 12) u76 76) u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1595 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2292 u76 76),Z6386,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3044,(R (R Z7291 u64 64) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,Z7733,(R u65 Z68 65)⟩,⟨(R u24 Z1109 24),Z4368,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1854,Z5463,Z1854,Z1854⟩,⟨(R u49 Z2526 49),(R (R Z6625 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3641,Z292,Z292⟩,⟨Z1350,Z4651,Z1350,Z1350⟩,⟨Z2042,(R Z5777 u62 62),Z2042,Z2042⟩,⟨Z2746,Z6811,Z2746,Z2746⟩⟩,⟨⟨Z530,Z3854,Z530,Z530⟩,⟨(R u93 Z1488 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2205,Z6136,Z2205,Z2205⟩,⟨(R Z2972 u62 62),(R Z7028 u118 118),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z901,(R (R Z4108 u12 12) u76 76),Z901,Z901⟩,⟨Z1729,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1729,Z1729⟩,⟨(R u109 Z2324 109),Z6440,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3072,(R Z7378 u118 118),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,(R (R (R Z7762 u64 64) u118 118) u128 128),(R u65 Z115 65)⟩,⟨(R u24 Z1158 24),Z4444,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1871,Z5522,Z1871,Z1871⟩,⟨(R u49 Z2578 49),Z6660,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3691,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1380,(R Z4724 u62 62),Z1380,Z1380⟩,⟨(R u72 Z2075 72),Z5962,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2807,Z6848,Z2807,Z2807⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z3899 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1505 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2235,Z6194,Z2235,Z2235⟩,⟨Z2992,(R (R Z7094 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z934,Z4140,Z934,Z934⟩,⟨Z1762,(R (R Z5046 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u109 Z2411 109),(R (R Z6532 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3100 u128 128),Z7515,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3237 u47 47),(R Z7558 u118 118),(R u65 Z22 65)⟩,⟨(R u84 Z1023 84),Z4216,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1821,(R Z5149 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2492 49),(R (R Z6567 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3545,(R (R Z7802 u64 64) u128 128),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1278,Z4527,Z1278,Z1278⟩,⟨Z1963,Z5614,Z1963,Z1963⟩,⟨Z2633,(R Z6726 u118 118),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1417,(R (R Z4923 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2152,Z6050,Z2152,Z2152⟩,⟨Z2852,Z6878,Z2852,Z2852⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4075 u12 12) u76 76),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u29 Z1567 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2269,(R Z6276 u118 118),Z2269,Z2269⟩,⟨Z3028,Z7257,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3333,(R (R Z7696 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z4336,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z5427,Z1837,Z1837⟩,⟨(R u113 Z2513 113),(R (R Z6599 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3596,(R (R Z7831 u64 64) u128 128),(R Z269 u8 8)⟩,⟨Z1330,Z4588,Z1330,Z1330⟩,⟨(R Z1998 u47 47),(R Z5728 u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u84 Z2670 84),Z6770,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z503,Z3803,Z503,Z503⟩,⟨(R u84 Z1457 84),(R (R Z4954 u12 12) u76 76),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2183,Z6094,Z2183,Z2183⟩,⟨(R u113 Z2933 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4095 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5018 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z6410,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3048,Z7314,Z3048,Z3048⟩⟩⟩,⟨⟨⟨Z87,Z3385,Z7741,Z87⟩,⟨(R Z1142 u88 88),Z4388,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1858,Z5477,Z1858,Z1858⟩,⟨(R u49 Z2530 49),Z6632,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z314,Z3649,Z314,Z314⟩,⟨Z1355,Z4663,Z1355,Z1355⟩,⟨(R Z2053 u8 8),Z5787,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2789,(R (R Z6817 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R Z537 u12 12),Z3861,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2212 u47 47),Z6146,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2978,Z7054,Z2978,Z2978⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4113 u12 12) u62 62) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1735,(R (R (R (R Z5034 u12 12) u62 62) u76 76) u103 103),Z1735,Z1735⟩,⟨(R u109 Z2356 109),Z6494,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3078 u64 64),(R Z7389 u118 118),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,Z7769,(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),Z4460,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1906 109),Z5529,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z3710,Z343,Z343⟩,⟨Z1386,(R (R Z4906 u12 12) u76 76),Z1386,Z1386⟩,⟨(R u45 Z2084 45),Z5990,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2820,Z6853,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4052 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2239,Z6204,Z2239,Z2239⟩,⟨Z2996,(R (R Z7144 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R Z958 u20 20),Z4156,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1782,(R (R Z5050 u12 12) u76 76),Z1782,Z1782⟩,⟨(R u109 Z2424 109),Z6539,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3104 u128 128),Z7522,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3150 93) 109),(R Z7534 u118 118),(R u1 Z5 1)⟩,⟨(R u84 Z968 84),Z4180,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1791,(R (R Z5055 u12 12) u76 76),Z1791,Z1791⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6548,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z130 65),Z3491,(R (R Z7775 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1200,Z4487,Z1200,Z1200⟩,⟨Z1936,(R Z5563 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2603 113),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3722,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1400,(R (R Z4911 u12 12) u76 76),Z1400,Z1400⟩,⟨(R u109 Z2115 109),(R Z6010 u118 118),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2835,Z6859,Z2835,Z2835⟩⟩,⟨⟨Z671,(R (R Z4062 u12 12) u76 76),Z671,Z671⟩,⟨(R u93 Z1534 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2244,Z6228,Z2244,Z2244⟩,⟨Z3004,(R (R Z7162 u64 64) u128 128),Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3261 u128 128),Z7597,(R u65 Z27 65)⟩,⟨(R u84 Z1031 84),Z4314,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1826,Z5225,Z1826,Z1826⟩,⟨(R u49 Z2497 49),Z6576,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3564,(R Z7809 u118 118),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R Z4548 u62 62),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1974 u118 118),Z5666,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2652 u20 20),(R Z6743 u118 118),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z455,Z3764,Z455,Z455⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z4928 u12 12) u76 76),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2161 u46 46),Z6066,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2872,(R (R Z6900 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4080 u12 12) u76 76),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1582 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2276,(R (R Z6292 u64 64) u128 128),Z2276,Z2276⟩,⟨Z3033,(R (R Z7271 u64 64) u128 128),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R Z7707 u118 118),(R u1 Z44 1)⟩,⟨Z1095,Z4346,Z1095,Z1095⟩,⟨Z1847,(R Z5441 u62 62),Z1847,Z1847⟩,⟨(R u113 Z2518 113),Z6608,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z282,Z3618,(R (R (R Z7847 u64 64) u118 118) u128 128),Z282⟩,⟨Z1342,Z4612,Z1342,Z1342⟩,⟨Z2031,(R Z5753 u103 103),Z2031,Z2031⟩,⟨Z2675,Z6797,Z2675,Z2675⟩⟩,⟨⟨(R Z508 u76 76),Z3829,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2188,Z6114,Z2188,Z2188⟩,⟨Z2950,Z7009,Z2950,Z2950⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4101 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5023 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2317 109),Z6424,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3054,Z7351,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3427,Z7746,(R u1 Z92 1)⟩,⟨(R (R Z1147 u88 88) u118 118),(R Z4416 u62 62),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1864,(R Z5492 u62 62),Z1864,Z1864⟩,⟨(R u113 Z2552 113),(R (R Z6649 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3675,Z320,Z320⟩,⟨Z1360,(R Z4688 u62 62),Z1360,Z1360⟩,⟨Z2068,Z5846,Z2068,Z2068⟩,⟨Z2796,Z6839,Z2796,Z2796⟩⟩,⟨⟨Z556,Z3880,Z556,Z556⟩,⟨(R u93 Z1497 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2223,Z6164,Z2223,Z2223⟩,⟨Z2985,Z7086,Z2985,Z2985⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4118 u12 12) u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1751,(R (R Z5039 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u109 Z2361 109),Z6512,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3087,Z7490,Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3207 u128 128),(R (R Z7545 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u84 Z972 84),Z4196,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1813 u103 103),Z5097,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u80 Z2468 80),Z6556,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3498,(R (R Z7786 u64 64) u128 128),(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 Z1216 24),Z4504,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z1945 u46 46),(R Z5582 u62 62),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2613 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3733,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1408,(R (R Z4915 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u109 Z2128 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2839 u103 103),(R Z6864 u118 118),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4067 u12 12) u76 76),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u29 Z1554 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2250,Z6252,Z2250,Z2250⟩,⟨Z3009,Z7206,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,(R Z7613 u118 118),(R u65 Z31 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4320,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1830,Z5265,Z1830,Z1830⟩,⟨(R u113 Z2506 113),(R Z6584 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3575,(R (R Z7816 u64 64) u128 128),Z247⟩,⟨Z1310,(R Z4559 u103 103),Z1310,Z1310⟩,⟨Z1981,(R Z5696 u62 62),Z1981,Z1981⟩,⟨(R u84 Z2661 84),Z6751,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z476,Z3774,Z476,Z476⟩,⟨Z1443,(R (R Z4932 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2171,Z6074,Z2171,Z2171⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),Z6950,(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4086 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1592 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2285,Z6368,Z2285,Z2285⟩,⟨Z3038,(R (R Z7282 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,(R (R Z7729 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1101,Z4360,Z1101,Z1101⟩,⟨Z1851,Z5448,Z1851,Z1851⟩,⟨(R u49 Z2523 49),Z6620,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3633,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1347,(R Z4640 u103 103),Z1347,Z1347⟩,⟨Z2036,(R Z5765 u103 103),Z2036,Z2036⟩,⟨(R u113 Z2720 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z3849,Z512,Z512⟩,⟨(R u93 Z1485 93),(R (R Z4963 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2198,Z6130,Z2198,Z2198⟩,⟨(R Z2968 u62 62),(R (R Z7021 u64 64) u128 128),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4105 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5027 u12 12) u62 62) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2321 109),(R Z6432 u118 118),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3062,(R (R Z7369 u64 64) u128 128),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3454,(R (R Z7753 u64 64) u128 128),(R u1 Z102 1)⟩,⟨(R u24 Z1154 24),Z4432,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1868,(R Z5501 u62 62),Z1868,Z1868⟩,⟨Z2575,(R Z6654 u118 118),Z2575,Z2575⟩⟩,⟨⟨(R Z325 u8 8),Z3684,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1369,Z4712,Z1369,Z1369⟩,⟨(R u72 Z2072 72),Z5870,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2803,(R Z6843 u118 118),Z2803,Z2803⟩⟩,⟨⟨(R Z560 u76 76),Z3884,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2230,Z6182,Z2230,Z2230⟩,⟨Z2989,Z7091,Z2989,Z2989⟩⟩,⟨⟨Z927,Z4130,Z927,Z927⟩,⟨Z1759,(R (R Z5043 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u109 Z2365 109),Z6524,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3094,Z7499,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3232 u47 47) u64 64),(R Z7552 u118 118),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),Z4208,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1818,Z5137,Z1818,Z1818⟩,⟨(R u80 Z2479 80),Z6564,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3505,(R (R Z7796 u64 64) u128 128),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u29 Z1255 29),Z4520,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,Z5602,Z1954,Z1954⟩,⟨(R u113 Z2617 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,Z3741,Z406,Z406⟩,⟨Z1412,(R (R (R Z4919 u12 12) u62 62) u76 76),Z1412,Z1412⟩,⟨Z2145,Z6034,Z2145,Z2145⟩,⟨Z2846,(R Z6874 u118 118),Z2846,Z2846⟩⟩,⟨⟨Z724,(R (R Z4072 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1564 29),(R (R Z4999 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2259,Z6264,Z2259,Z2259⟩,⟨Z3021,(R (R Z7247 u64 64) u128 128),Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,(R (R (R Z7626 u64 64) u118 118) u128 128),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z4330,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z5418,Z1834,Z1834⟩,⟨(R u113 Z2510 113),Z6592,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z265,Z3589,(R Z7824 u118 118),Z265⟩,⟨Z1327,Z4576,Z1327,Z1327⟩,⟨Z1989,Z5712,Z1989,Z1989⟩,⟨Z2666,Z6760,Z2666,Z2666⟩⟩,⟨⟨Z492,Z3797,Z492,Z492⟩,⟨(R u84 Z1450 84),(R (R Z4936 u12 12) u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2179,Z6086,Z2179,Z2179⟩,⟨(R u49 Z2895 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1606,(R (R Z5015 u12 12) u76 76),Z1606,Z1606⟩,⟨(R Z2293 u76 76),(R (R Z6398 u64 64) u128 128),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3045,Z7307,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3378,Z7734,(R u65 Z69 65)⟩,⟨(R u24 Z1111 24),Z4378,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1855,Z5464,Z1855,Z1855⟩,⟨(R u49 Z2527 49),(R (R Z6626 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,Z3642,Z293,Z293⟩,⟨Z1351,Z4652,Z1351,Z1351⟩,⟨Z2044,Z5778,Z2044,Z2044⟩,⟨Z2750,(R Z6813 u118 118),Z2750,Z2750⟩⟩,⟨⟨Z531,Z3855,Z531,Z531⟩,⟨(R u93 Z1489 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2209,Z6138,Z2209,Z2209⟩,⟨Z2973,(R (R (R Z7030 u64 64) u118 118) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4110 u12 12) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1730,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1730,Z1730⟩,⟨(R u109 Z2325 109),Z6444,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3073 u64 64),(R (R Z7382 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R (R Z7765 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1167,Z4447,Z1167,Z1167⟩,⟨(R u45 Z1873 45),Z5526,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2579 49),Z6664,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3694,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1381,Z4728,Z1381,Z1381⟩,⟨(R u72 Z2076 72),Z5974,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2815,Z6849,Z2815,Z2815⟩⟩,⟨⟨Z564,(R (R Z4049 u12 12) u76 76),Z564,Z564⟩,⟨(R u29 Z1506 29),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2236,Z6196,Z2236,Z2236⟩,⟨Z2993,(R (R Z7106 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z936,Z4144,Z936,Z936⟩,⟨Z1763,(R (R Z5047 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u109 Z2412 109),Z6534,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3101 u128 128),Z7516,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3254,(R (R Z7563 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u84 Z1024 84),Z4220,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1822,(R Z5181 u62 62),Z1822,Z1822⟩,⟨(R u49 Z2493 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3546,(R Z7803 u118 118),(R u72 Z180 72)⟩,⟨(R u93 Z1281 93),Z4531,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,Z5646,Z1968,Z1968⟩,⟨Z2645,(R (R Z6730 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z440 65),Z3760,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1420,(R (R Z4924 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2156,Z6058,Z2156,Z2156⟩,⟨(R u24 Z2853 24),(R (R Z6880 u64 64) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z4076 u12 12) u76 76),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1568 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2270,Z6280,Z2270,Z2270⟩,⟨Z3029,Z7258,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3335,Z7697,(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R Z4338 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z5433,Z1838,Z1838⟩,⟨(R u113 Z2514 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3613,(R (R Z7832 u64 64) u128 128),(R Z270 u8 8)⟩,⟨Z1333,(R Z4592 u103 103),Z1333,Z1333⟩,⟨(R Z1999 u47 47),(R Z5731 u103 103),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2671,Z6771,Z2671,Z2671⟩⟩,⟨⟨Z504,Z3811,Z504,Z504⟩,⟨(R Z1462 u76 76),(R (R Z4955 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2184,Z6096,Z2184,Z2184⟩,⟨(R u113 Z2934 113),Z6994,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z830,(R (R Z4096 u12 12) u76 76),Z830,Z830⟩,⟨Z1659,(R (R (R Z5019 u12 12) u62 62) u76 76),Z1659,Z1659⟩,⟨(R u109 Z2313 109),Z6412,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3049,(R (R Z7319 u64 64) u128 128),Z3049,Z3049⟩⟩⟩,⟨⟨⟨Z88,Z3413,Z7742,Z88⟩,⟨(R (R Z1143 u88 88) u118 118),(R Z4392 u103 103),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1859,(R Z5479 u62 62),Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R Z6636 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z315,Z3651,Z315,Z315⟩,⟨Z1356,(R Z4667 u62 62),Z1356,Z1356⟩,⟨(R Z2054 u8 8),(R (R Z5794 u62 62) u103 103),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2790,Z6829,Z2790,Z2790⟩⟩,⟨⟨Z550,Z3863,Z550,Z550⟩,⟨(R u93 Z1493 93),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2214 u47 47),Z6148,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2979,(R (R Z7067 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z908,(R (R (R Z4114 u12 12) u62 62) u76 76),Z908,Z908⟩,⟨Z1736,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1736,Z1736⟩,⟨(R u109 Z2357 109),Z6496,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3080,(R (R (R Z7391 u64 64) u118 118) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,Z7770,(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),Z4468,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1920 u103 103),Z5531,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),(R Z6674 u118 118),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3715,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1388,(R (R Z4907 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u45 Z2089 45),Z5994,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2822,(R (R Z6855 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4054 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2240,Z6210,Z2240,Z2240⟩,⟨Z2997,(R Z7147 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R Z959 u20 20),(R Z4160 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1783,(R (R Z5051 u12 12) u76 76),Z1783,Z1783⟩,⟨(R Z2433 u103 103),Z6540,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7525,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 (R u93 Z3151 93) 109),Z7536,(R u1 Z7 1)⟩,⟨(R u84 Z969 84),(R Z4184 u62 62),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1799,(R (R (R Z5056 u12 12) u62 62) u76 76),Z1799,Z1799⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R Z6550 u118 118),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩⟩,⟨⟨Z139,Z3493,Z7776,Z139⟩,⟨(R u24 Z1203 24),Z4491,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1937,(R Z5565 u103 103),Z1937,Z1937⟩,⟨(R u113 Z2604 113),(R (R (R Z6688 u64 64) u118 118) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3724,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1402,(R (R Z4912 u12 12) u76 76),Z1402,Z1402⟩,⟨(R u109 Z2116 109),(R Z6012 u118 118),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2836 u103 103),Z6860,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z4063 u12 12) u76 76),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1535 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2245,(R (R Z6232 u64 64) u128 128),Z2245,Z2245⟩,⟨Z3005,(R (R (R Z7166 u64 64) u118 118) u128 128),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3263,(R (R Z7604 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u84 Z1035 84),Z4316,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1827,(R Z5260 u103 103),Z1827,Z1827⟩,⟨(R u49 Z2499 49),Z6578,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3566,(R (R (R Z7811 u64 64) u118 118) u128 128),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),Z4550,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1975 u118 118),(R Z5670 u62 62),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2653 u20 20),Z6745,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z459,Z3765,Z459,Z459⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R (R Z4929 u12 12) u76 76) u103 103),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2162 u46 46),Z6068,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R Z6916 u64 64) u128 128),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z768,(R (R Z4082 u12 12) u76 76),Z768,Z768⟩,⟨(R u93 Z1583 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2279,Z6350,Z2279,Z2279⟩,⟨Z3034,(R Z7273 u118 118),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R (R Z7711 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u24 Z1096 24),Z4350,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1848,Z5442,Z1848,Z1848⟩,⟨(R u113 Z2519 113),(R Z6610 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3619,(R (R (R Z7848 u64 64) u118 118) u128 128),(R u72 Z284 72)⟩,⟨Z1343,(R Z4616 u62 62),Z1343,Z1343⟩,⟨Z2032,Z5757,Z2032,Z2032⟩,⟨(R u49 Z2682 49),(R Z6801 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z509 u76 76),Z3830,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨Z2956,(R Z7011 u118 118),Z2956,Z2956⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4102 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5024 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2318 109),Z6426,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3056,(R (R Z7352 u64 64) u128 128),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3430,(R (R Z7747 u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1148,Z4420,Z1148,Z1148⟩,⟨Z1865,Z5495,Z1865,Z1865⟩,⟨(R u113 Z2556 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3680,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1363,Z4692,Z1363,Z1363⟩,⟨(R u72 Z2069 72),Z5856,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2797,Z6840,Z2797,Z2797⟩⟩,⟨⟨Z557,Z3881,Z557,Z557⟩,⟨(R u93 Z1498 93),(R (R Z4976 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2224,(R (R Z6166 u64 64) u128 128),Z2224,Z2224⟩,⟨Z2986,Z7088,Z2986,Z2986⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4119 u12 12) u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1752,(R (R (R Z5040 u12 12) u62 62) u76 76),Z1752,Z1752⟩,⟨(R u109 Z2362 109),(R Z6516 u118 118),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3088,Z7492,Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3208 u118 118) u128 128),Z7546,(R u1 Z12 1)⟩,⟨Z979,Z4199,Z979,Z979⟩,⟨(R Z1814 u103 103),(R Z5100 u62 62),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u80 Z2470 80),Z6558,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3500,(R (R (R Z7790 u64 64) u118 118) u128 128),(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R Z4508 u62 62),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R Z1946 u46 46),Z5592,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2614 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3735,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1409,(R (R Z4916 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2133,(R (R Z6027 u64 64) u128 128),Z2133,Z2133⟩,⟨Z2840,(R (R Z6868 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4068 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1555 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2253,Z6254,Z2253,Z2253⟩,⟨Z3012,Z7209,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3320,(R (R Z7617 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4324,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1831,Z5267,Z1831,Z1831⟩,⟨(R u113 Z2507 113),Z6586,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z255,Z3581,(R (R Z7817 u64 64) u128 128),Z255⟩,⟨Z1321,(R Z4560 u103 103),Z1321,Z1321⟩,⟨Z1983,Z5701,Z1983,Z1983⟩,⟨(R u84 Z2663 84),Z6755,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z478,Z3793,Z478,Z478⟩,⟨(R u84 Z1444 84),(R (R Z4933 u12 12) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2176,Z6076,Z2176,Z2176⟩,⟨(R (R Z2891 u88 88) u128 128),Z6952,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4087 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1593 93),(R (R Z5012 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2290 u76 76),Z6378,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3042,(R Z7284 u118 118),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R (R Z7731 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u24 Z1107 24),(R Z4362 u62 62),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1852,Z5453,Z1852,Z1852⟩,⟨(R u49 Z2524 49),Z6622,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3635,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1348,(R (R Z4644 u62 62) u103 103),Z1348,Z1348⟩,⟨Z2038,(R Z5767 u103 103),Z2038,Z2038⟩,⟨(R Z2731 u118 118),Z6809,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z524,Z3850,Z524,Z524⟩,⟨(R u93 Z1486 93),(R (R (R Z4964 u12 12) u62 62) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2199,Z6132,Z2199,Z2199⟩,⟨(R Z2969 u62 62),(R Z7022 u118 118),(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨Z883,(R (R Z4106 u12 12) u76 76),Z883,Z883⟩,⟨Z1712,(R (R Z5028 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u109 Z2322 109),Z6434,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3066,(R Z7372 u118 118),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3455,(R Z7754 u118 118),(R u1 Z103 1)⟩,⟨(R u24 Z1155 24),Z4436,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1869,Z5503,Z1869,Z1869⟩,⟨(R u49 Z2576 49),(R Z6656 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3689,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1370,(R Z4716 u62 62),Z1370,Z1370⟩,⟨Z2073,(R Z5935 u118 118),Z2073,Z2073⟩,⟨Z2804,Z6845,Z2804,Z2804⟩⟩,⟨⟨(R Z561 u76 76),Z3885,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2232,Z6184,Z2232,Z2232⟩,⟨Z2990,Z7092,Z2990,Z2990⟩⟩,⟨⟨Z928,Z4132,Z928,Z928⟩,⟨Z1760,(R (R Z5044 u12 12) u76 76),Z1760,Z1760⟩,⟨Z2381,Z6528,Z2381,Z2381⟩,⟨Z3098,(R (R Z7500 u64 64) u128 128),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3234 u47 47) u64 64),Z7554,(R u65 Z20 65)⟩,⟨(R u84 Z1018 84),Z4210,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1819,(R Z5146 u62 62),Z1819,Z1819⟩,⟨(R Z2482 u128 128),(R (R Z6565 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3506,Z7797,(R u84 (R u72 Z173 72) 84)⟩,⟨(R u29 Z1260 29),(R Z4522 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1957,(R Z5609 u103 103),Z1957,Z1957⟩,⟨Z2626,(R (R Z6712 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z408 1),Z3756,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,(R (R Z4920 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2150,Z6038,Z2150,Z2150⟩,⟨(R u24 Z2847 24),(R Z6875 u118 118),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z4073 u12 12) u76 76),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u29 Z1565 29),(R (R (R Z5000 u12 12) u62 62) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2265 u12 12),Z6268,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3023,Z7249,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,Z7688,(R u1 Z37 1)⟩,⟨Z1065,Z4332,Z1065,Z1065⟩,⟨Z1835,Z5422,Z1835,Z1835⟩,⟨(R u113 Z2511 113),Z6596,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z266,Z3591,(R (R (R Z7826 u64 64) u118 118) u128 128),Z266⟩,⟨Z1328,Z4580,Z1328,Z1328⟩,⟨Z1993,Z5713,Z1993,Z1993⟩,⟨(R u84 Z2667 84),(R (R Z6763 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z495,Z3799,Z495,Z495⟩,⟨Z1452,(R (R Z4952 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2180,Z6088,Z2180,Z2180⟩,⟨(R u49 Z2907 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u24 Z1617 24),(R (R Z5016 u12 12) u76 76),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2294 u76 76),(R (R Z6400 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3046,Z7311,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,Z7738,(R u65 Z70 65)⟩,⟨Z1114,Z4380,Z1114,Z1114⟩,⟨Z1856,Z5468,Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R (R Z6627 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z298,Z3644,Z298,Z298⟩,⟨Z1353,Z4656,Z1353,Z1353⟩,⟨Z2047,Z5783,Z2047,Z2047⟩,⟨Z2757,Z6815,Z2757,Z2757⟩⟩,⟨⟨(R Z535 u12 12),Z3857,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2210 u47 47),Z6140,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2975,(R (R Z7035 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4111 u12 12) u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1733,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1733,Z1733⟩,⟨(R u109 Z2326 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3075 u64 64),(R Z7383 u118 118),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R (R Z7767 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1187,Z4448,Z1187,Z1187⟩,⟨(R u45 Z1879 45),Z5527,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2586 49),Z6668,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3706,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1382,(R Z4732 u62 62),Z1382,Z1382⟩,⟨(R Z2077 u103 103),Z5976,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2817,Z6850,Z2817,Z2817⟩⟩,⟨⟨Z618,(R (R Z4050 u12 12) u76 76),Z618,Z618⟩,⟨(R u29 Z1508 29),(R (R Z4984 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2237,Z6198,Z2237,Z2237⟩,⟨Z2994,(R (R Z7127 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z953,Z4148,Z953,Z953⟩,⟨Z1765,(R (R Z5048 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u109 Z2420 109),Z6536,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3102,(R Z7517 u118 118),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3258 u128 128),(R (R Z7587 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u84 Z1025 84),(R Z4224 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1823,Z5186,Z1823,Z1823⟩,⟨(R u49 Z2494 49),Z6570,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3547,Z7804,(R u84 (R u72 Z186 72) 84)⟩,⟨(R u93 Z1286 93),Z4532,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1971 u118 118),(R Z5650 u62 62),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2649,Z6734,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z441 65),Z3761,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1426,(R (R Z4925 u12 12) u76 76),Z1426,Z1426⟩,⟨(R Z2157 u46 46),Z6060,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u24 Z2856 24),(R (R Z6882 u64 64) u128 128),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4077 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2271,Z6284,Z2271,Z2271⟩,⟨Z3030,(R (R Z7264 u64 64) u128 128),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,Z7699,(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R Z4339 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1839,Z5434,Z1839,Z1839⟩,⟨(R u113 Z2515 113),Z6604,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3614,(R (R (R Z7836 u64 64) u118 118) u128 128),(R u72 Z275 72)⟩,⟨Z1335,Z4596,Z1335,Z1335⟩,⟨(R Z2001 u47 47),(R Z5741 u62 62),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u84 Z2672 84),(R Z6774 u118 118),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z505,Z3813,Z505,Z505⟩,⟨(R u29 Z1468 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2185,(R (R Z6098 u64 64) u128 128),Z2185,Z2185⟩,⟨Z2942,(R (R Z7000 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4098 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5020 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2314 109),Z6416,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3050,Z7323,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3417,(R Z7743 u118 118),(R u1 Z89 1)⟩,⟨(R (R Z1144 u88 88) u118 118),Z4402,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1860,(R Z5482 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2532 49),Z6640,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z317,Z3653,Z317,Z317⟩,⟨Z1357,Z4683,Z1357,Z1357⟩,⟨(R Z2055 u8 8),(R Z5819 u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2792,Z6830,Z2792,Z2792⟩⟩,⟨⟨Z551,Z3866,Z551,Z551⟩,⟨(R u93 Z1494 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2217,(R Z6150 u118 118),Z2217,Z2217⟩,⟨Z2982,Z7082,Z2982,Z2982⟩⟩,⟨⟨(R u84 Z920 84),(R (R (R Z4115 u12 12) u62 62) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1737,(R (R Z5036 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u109 Z2358 109),Z6500,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3081,(R (R Z7394 u64 64) u128 128),Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R Z7771 u118 118),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),Z4472,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1924,Z5541,Z1924,Z1924⟩,⟨(R u49 Z2590 49),(R Z6676 u118 118),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3716,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1394,(R (R Z4908 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u45 Z2090 45),Z5996,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2828,Z6856,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4055 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2241,(R Z6214 u118 118),Z2241,Z2241⟩,⟨Z2998,(R (R Z7151 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R Z960 u20 20),Z4164,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1786,(R (R (R Z5052 u12 12) u62 62) u76 76),Z1786,Z1786⟩,⟨Z2435,Z6542,Z2435,Z2435⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7530 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3205 u118 118) u128 128),Z7537,(R u1 Z8 1)⟩,⟨(R u84 Z970 84),Z4188,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1800,Z5068,Z1800,Z1800⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6552 u118 118),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z141,Z3495,(R (R Z7781 u64 64) u128 128),Z141⟩,⟨(R u24 Z1205 24),Z4492,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1940,Z5568,Z1940,Z1940⟩,⟨(R u113 Z2605 113),Z6692,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3729,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1406,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2121 109),Z6014,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2837 u103 103),(R (R Z6862 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z4064 u12 12) u76 76),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1536 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2247,Z6238,Z2247,Z2247⟩,⟨Z3006,(R (R Z7172 u64 64) u128 128),Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,(R Z7607 u118 118),(R u65 Z29 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4318,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1828,Z5261,Z1828,Z1828⟩,⟨(R u49 Z2502 49),Z6580,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,Z7813,(R u65 Z232 65)⟩,⟨Z1304,Z4552,Z1304,Z1304⟩,⟨(R Z1976 u118 118),(R Z5684 u103 103),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2654 u20 20),(R (R Z6747 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z465,Z3767,Z465,Z465⟩,⟨Z1440,(R (R Z4930 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2164,Z6070,Z2164,Z2164⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R Z6931 u64 64) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z776,(R (R Z4083 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1590 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2280,Z6362,Z2280,Z2280⟩,⟨Z3035,(R (R Z7277 u64 64) u128 128),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R (R Z7717 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u24 Z1098 24),Z4354,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1849,Z5444,Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R Z6612 u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3620,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1344,Z4620,Z1344,Z1344⟩,⟨Z2033,(R Z5761 u103 103),Z2033,Z2033⟩,⟨Z2705,Z6802,Z2705,Z2705⟩⟩,⟨⟨Z510,Z3843,Z510,Z510⟩,⟨(R u29 Z1483 29),(R (R Z4961 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2191,Z6120,Z2191,Z2191⟩,⟨Z2961,(R (R Z7015 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4103 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5025 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2319 109),Z6428,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3060,Z7354,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,Z7748,(R u1 Z100 1)⟩,⟨(R u24 Z1149 24),Z4422,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1866,(R Z5497 u62 62),Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R (R Z6651 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3682,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1364,(R Z4704 u62 62),Z1364,Z1364⟩,⟨Z2070,(R Z5860 u62 62),Z2070,Z2070⟩,⟨Z2801,Z6841,Z2801,Z2801⟩⟩,⟨⟨Z558,Z3882,Z558,Z558⟩,⟨(R u93 Z1499 93),(R (R (R Z4977 u12 12) u62 62) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2225,(R (R Z6168 u64 64) u128 128),Z2225,Z2225⟩,⟨Z2987,Z7089,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4120 u12 12) u76 76),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1755,(R (R Z5041 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u109 Z2363 109),Z6518,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3092,Z7494,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3209 u118 118),(R Z7547 u118 118),(R u1 Z16 1)⟩,⟨Z980,Z4200,Z980,Z980⟩,⟨Z1815,(R Z5107 u103 103),Z1815,Z1815⟩,⟨(R u80 Z2474 80),Z6560,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3501,(R (R Z7793 u64 64) u128 128),(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),Z4512,(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨(R Z1948 u46 46),Z5595,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2615 113),Z6704,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3738,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1410,(R (R Z4917 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2136,(R (R Z6028 u64 64) u128 128),Z2136,Z2136⟩,⟨Z2841,(R Z6869 u118 118),Z2841,Z2841⟩⟩,⟨⟨Z715,(R (R Z4070 u12 12) u76 76),Z715,Z715⟩,⟨(R u29 Z1556 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2254,Z6256,Z2254,Z2254⟩,⟨Z3017,(R Z7210 u118 118),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,(R Z7618 u118 118),(R u65 Z34 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4326,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1832,(R Z5269 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2508 113),Z6588,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,Z3582,(R Z7818 u118 118),Z256⟩,⟨Z1322,Z4564,Z1322,Z1322⟩,⟨Z1984,Z5702,Z1984,Z1984⟩,⟨(R u84 Z2664 84),Z6756,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z483 u12 12),Z3794,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1446,(R (R Z4934 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2177,Z6078,Z2177,Z2177⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),Z6953,(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4088 u12 12) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1594 93),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2291 u76 76),(R Z6382 u118 118),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3043,(R (R (R Z7286 u64 64) u118 118) u128 128),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R (R Z7732 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u24 Z1108 24),(R Z4364 u62 62),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1853,Z5454,Z1853,Z1853⟩,⟨(R u49 Z2525 49),Z6624,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3639,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1349,(R Z4648 u103 103),Z1349,Z1349⟩,⟨Z2041,Z5776,Z2041,Z2041⟩,⟨Z2738,Z6810,Z2738,Z2738⟩⟩,⟨⟨Z529,Z3852,Z529,Z529⟩,⟨(R u93 Z1487 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2203,Z6134,Z2203,Z2203⟩,⟨Z2970,(R (R Z7026 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z900,(R (R Z4107 u12 12) u76 76),Z900,Z900⟩,⟨Z1723,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1723,Z1723⟩,⟨(R u109 Z2323 109),Z6436,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,(R (R Z7376 u64 64) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,(R (R Z7758 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u24 Z1156 24),Z4443,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1870,(R Z5506 u62 62),Z1870,Z1870⟩,⟨(R u49 Z2577 49),Z6658,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3690,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1376,Z4720,Z1376,Z1376⟩,⟨(R u72 Z2074 72),Z5954,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2805,(R (R Z6847 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R Z562 u76 76),Z3886,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2234,Z6192,Z2234,Z2234⟩,⟨Z2991,Z7093,Z2991,Z2991⟩⟩,⟨⟨Z929,Z4136,Z929,Z929⟩,⟨Z1761,(R (R (R Z5045 u12 12) u62 62) u76 76),Z1761,Z1761⟩,⟨(R u109 Z2409 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3099 u128 128),Z7513,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3235 u47 47) u64 64),(R (R Z7556 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u84 Z1019 84),Z4212,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1820,Z5147,Z1820,Z1820⟩,⟨(R u49 Z2490 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3517,(R Z7798 u118 118),(R u72 Z174 72)⟩,⟨(R u29 Z1266 29),(R Z4524 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1961,Z5613,Z1961,Z1961⟩,⟨Z2628,Z6717,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z420 1),Z3758,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1414,(R (R Z4922 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2151,Z6046,Z2151,Z2151⟩,⟨(R u24 Z2850 24),(R (R (R Z6877 u64 64) u118 118) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4074 u12 12) u76 76),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1566 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2266 u12 12),Z6272,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3026,(R (R Z7256 u64 64) u128 128),Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,Z7691,(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z4334,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,(R Z5423 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2512 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3595,(R (R Z7829 u64 64) u128 128),Z267⟩,⟨Z1329,(R Z4584 u62 62),Z1329,Z1329⟩,⟨Z1996,Z5724,Z1996,Z1996⟩,⟨(R u84 Z2669 84),Z6766,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z502,Z3800,Z502,Z502⟩,⟨(R u84 Z1454 84),(R (R Z4953 u12 12) u76 76),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2182,Z6090,Z2182,Z2182⟩,⟨(R u113 Z2921 113),(R Z6987 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4094 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5017 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2306 45),Z6408,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3047,Z7313,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3384,(R (R Z7740 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1127,Z4384,Z1127,Z1127⟩,⟨Z1857,Z5469,Z1857,Z1857⟩,⟨(R u49 Z2529 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3645,Z300,Z300⟩,⟨Z1354,Z4660,Z1354,Z1354⟩,⟨(R Z2052 u8 8),Z5785,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2787,Z6816,Z2787,Z2787⟩⟩,⟨⟨(R Z536 u12 12),Z3860,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1491 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2211 u47 47),Z6144,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2976,Z7039,Z2976,Z2976⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4112 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1734,(R (R (R Z5033 u12 12) u76 76) u103 103),Z1734,Z1734⟩,⟨(R u109 Z2328 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3077 u64 64),(R (R Z7387 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R (R Z7768 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1193,Z4458,Z1193,Z1193⟩,⟨(R u109 Z1905 109),Z5528,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),(R (R Z6670 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z3708,Z340,Z340⟩,⟨Z1383,(R (R Z4904 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2083,Z5979,Z2083,Z2083⟩,⟨Z2818,(R Z6851 u118 118),Z2818,Z2818⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4051 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2238,Z6200,Z2238,Z2238⟩,⟨Z2995,(R (R Z7136 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R Z957 u20 20),Z4152,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1770,(R (R (R Z5049 u12 12) u62 62) u76 76),Z1770,Z1770⟩,⟨(R u109 Z2421 109),Z6538,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3103 u128 128),(R (R Z7521 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3259 u128 128),Z7589,(R u65 Z25 65)⟩,⟨(R u84 Z1029 84),(R Z4248 u62 62),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1824,Z5216,Z1824,Z1824⟩,⟨(R u49 Z2495 49),Z6571,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3550,(R (R Z7807 u64 64) u128 128),Z194⟩,⟨(R u93 Z1287 93),Z4538,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,(R Z5652 u62 62),Z1972,Z1972⟩,⟨(R Z2650 u20 20),Z6735,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u65 Z446 65),Z3762,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1435 u20 20),(R (R Z4926 u12 12) u76 76),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R Z2158 u46 46),Z6062,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u24 Z2859 24),(R (R Z6883 u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4078 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1580 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2273,Z6288,Z2273,Z2273⟩,⟨Z3031,Z7265,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,Z7701,(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R Z4340 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z5437,Z1845,Z1845⟩,⟨(R u113 Z2516 113),Z6606,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3615,(R (R Z7839 u64 64) u128 128),(R u72 Z276 72)⟩,⟨Z1337,Z4604,Z1337,Z1337⟩,⟨(R Z2003 u47 47),Z5747,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u84 Z2673 84),(R (R Z6778 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z506 u76 76),Z3816,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2186,(R (R Z6100 u64 64) u128 128),Z2186,Z2186⟩,⟨Z2946,(R Z7004 u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4099 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2315 109),Z6418,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,Z7324,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3422,Z7744,(R u1 Z90 1)⟩,⟨(R (R Z1145 u88 88) u118 118),Z4406,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1861,(R Z5484 u103 103),Z1861,Z1861⟩,⟨(R u113 Z2550 113),Z6644,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z318,Z3671,Z318,Z318⟩,⟨Z1358,Z4684,Z1358,Z1358⟩,⟨(R Z2056 u8 8),(R (R Z5826 u62 62) u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2793,Z6833,Z2793,Z2793⟩⟩,⟨⟨Z554,Z3868,Z554,Z554⟩,⟨(R u93 Z1495 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2218,Z6154,Z2218,Z2218⟩,⟨Z2983,Z7084,Z2983,Z2983⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4116 u12 12) u62 62) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1749,(R (R Z5037 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u109 Z2359 109),Z6504,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3082,(R (R Z7396 u64 64) u128 128),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,Z7772,(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),Z4474,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1930,Z5546,Z1930,Z1930⟩,⟨(R u49 Z2591 49),(R Z6678 u118 118),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3718,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1395,(R (R Z4909 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2107,Z5998,Z2107,Z2107⟩,⟨Z2831,Z6857,Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4056 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),(R (R (R Z4989 u12 12) u62 62) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2242,Z6220,Z2242,Z2242⟩,⟨Z2999,(R Z7153 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z962,Z4168,Z962,Z962⟩,⟨Z1788,(R (R Z5053 u12 12) u76 76),Z1788,Z1788⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6544,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7532,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36625 ok36625)
