import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s36069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 1062950677062189076) (lf 57349)) (node (lf 130304007577741) (lf 15033172003) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769540) (lf 16912449576) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781959) (lf 9298276037806919712880) (lf 16577781959) (lf 16577781959))) (node (node (lf 4899020805) (lf 3178833) (lf 118758396592166) (lf 4899020805)) (node (lf 101716973625493) (lf 900814488306286608) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 98967723868206) (lf 1728595) (lf 1728595)) (node (lf 139104127393965) (lf 16845684774) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013723795) (lf 3539325) (lf 7969930296323065118788) (lf 12013723795)) (node (lf 2056383) (lf 1117010363385823248) (lf 2056383) (lf 2056383)) (node (lf 8120901705) (lf 9372026952319524274228) (lf 8120901705) (lf 8120901705)) (node (lf 13724936103172250681444) (lf 16846323828) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 55528894308389) (lf 963864889196724268) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940559313576148996) (lf 1117002669220626504) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101272273) (lf 117661166649416) (lf 15101272273) (lf 15101272273)) (node (lf 1693419988264484952) (lf 7969930263337716285448) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 1335443) (lf 3195173) (lf 882806692101259286) (lf 1335443)) (node (lf 131403519221931) (lf 1008923975214694486) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551661581) (lf 1144052852273938472) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 1130534357481406472) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476787339) (lf 3440993) (lf 972891880533196880) (lf 11476787339)) (node (lf 11437512784544503578662) (lf 1116988373152940048) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16443449541) (lf 109962840309806) (lf 16443449541) (lf 16443449541)) (node (lf 140203907735783) (lf 138001998348358) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691175943) (lf 548880) (lf 129755660517446) (lf 3691175943)) (node (lf 12685058221) (lf 1277992) (lf 12685058221) (lf 12685058221)) (node (lf 761883) (lf 9298077847537477845046) (lf 761883) (lf 761883)) (node (lf 16980549861) (lf 81372987424776) (lf 16980549861) (lf 16980549861))) (node (node (lf 88859811084653856798556166) (lf 963869287243235380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044231) (lf 1117010365802020950) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892547) (lf 117661435084876) (lf 1892547) (lf 1892547)) (node (lf 1121530463204868280) (lf 82472767504396) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 135249997512726) (lf 13221568645)) (node (lf 132504104607919) (lf 1135039060579942512) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306960629901) (lf 100067101294636) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943819) (lf 1130494775464869902) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093893) (lf 3178861) (lf 891820490707484740) (lf 112710479093893)) (node (lf 135801968320663) (lf 1135007169977434128) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003799) (lf 9371954891426951331886) (lf 65426781003799) (lf 65426781003799)) (node (lf 1657386792662171728) (lf 1130517868967493702) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 153937533648904) (lf 107214598799414) (lf 134154915053656) (lf 153937533648904)) (node (lf 17114341567) (lf 1135001674567352364) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 9372080996614564446262) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162455) (lf 828753600028393480) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1333088032240467976) (lf 12885450816) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 57729259986953) (lf 1008905279020367912) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 9372026965513663807564) (lf 7852564549) (lf 7852564549)) (node (lf 1139548161054703804) (lf 12349177868) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 9076843009546522525732) (lf 4764917767)) (node (lf 16308920467) (lf 131951865233424) (lf 16308920467) (lf 16308920467)) (node (lf 62127843385361) (lf 9298077842039919706156) (lf 62127843385361) (lf 62127843385361)) (node (lf 110016824868412175078228012) (lf 1130534358420930582) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 95667109314694) (lf 3252619) (lf 1044953873154637912) (lf 95667109314694)) (node (lf 516157) (lf 1117002666804314128) (lf 516157) (lf 516157)) (node (lf 9076798002144061571270) (lf 9371846808334429126708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367919390896) (lf 1130533263338471512) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1843357) (lf 94568939094056) (lf 1843357) (lf 1843357)) (node (lf 12953559225) (lf 1080962877085319220) (lf 12953559225) (lf 12953559225)) (node (lf 15101321431) (lf 139650862661696) (lf 15101321431) (lf 15101321431)) (node (lf 140204310323415) (lf 936849886690279432) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 59926403915789) (lf 1080973869248479267) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013063) (lf 1008916274136809512) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986815079) (lf 138555109113976) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 936849887092932622) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 118757188632596) (lf 1106053)) (node (lf 6936768500368374268044) (lf 16107044899) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443769480) (lf 1117010363385823272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 1130481580922486792) (lf 1908841) (lf 1908841))) (node (node (lf 40134926016521) (lf 3162451) (lf 114361558761552) (lf 40134926016521)) (node (lf 134702322458773) (lf 1008900880973791248) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 7379517380278345973806) (lf 1990867) (lf 1990867)) (node (lf 9298240007368015970476) (lf 138001864065092) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3556941843) (lf 3441023) (lf 8560262135479863541828) (lf 3556941843)) (node (lf 1126004373065187498) (lf 1135030259721961488) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16711885015) (lf 9150449851752004452406) (lf 16711885015) (lf 16711885015)) (node (lf 139104933028083) (lf 7969624018563054534664) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88255274414894044026257412) (lf 819750800632234030) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369576645) (lf 1008918477186793548) (lf 15369576645) (lf 15369576645)) (node (lf 942183) (lf 138551887888456) (lf 942183) (lf 942183)) (node (lf 136905775456473) (lf 8560262102494514708488) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 872488965) (lf 3326245) (lf 1062950677196406806) (lf 872488965)) (node (lf 131403519221903) (lf 1144031966183538774) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323595) (lf 8264925065921484406828) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388489) (lf 1130481581190922252) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3539297) (lf 13960085584) (lf 1155085)) (node (lf 101717107957927) (lf 864790088797028368) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832672917) (lf 117659421818926) (lf 14832672917) (lf 14832672917)) (node (lf 140203773452463) (lf 138004682702958) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782145171) (lf 123151745310736) (lf 118761215164496) (lf 118209782145171)) (node (lf 16980091053) (lf 136349911810088) (lf 16980091053) (lf 16980091053)) (node (lf 1827037) (lf 131953610063926) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513076) (lf 828744803935240200) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 127005875364007) (lf 1116991671687995444) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 1135030261869674592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 138552156323916) (lf 1925283) (lf 1925283)) (node (lf 2072827) (lf 91268860657676) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 8707610890496253411364) (lf 11074183301)) (node (lf 1080969475564880044) (lf 1144050655733727352) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854109071898132620) (lf 105564659515436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1130537656418992142) (lf 1941613) (lf 1941613))) (node (node (lf 918820095354028164) (lf 3162479) (lf 1107993272821661764) (lf 918820095354028164)) (node (lf 9076626847213796245654) (lf 12885426192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 100067638165556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107217) (lf 1130537660177088582) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14832345237) (lf 112163273539660) (lf 135255768875116) (lf 14832345237)) (node (lf 1564847) (lf 918829991964803118) (lf 1564847) (lf 1564847)) (node (lf 15101305037) (lf 9298059838636526469184) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672243) (lf 9076545756577952743432) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3154485291) (lf 1116998268757762112) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 1008906378532012072) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 123159664394326) (lf 16443580645) (lf 16443580645)) (node (lf 2089087) (lf 8707836057283482812428) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 936845490657034278) (lf 11208302727)) (node (lf 64324987412501) (lf 98959536488464) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396716465226405969936) (lf 136350985551916) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104127639757) (lf 16845668388) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361882121) (lf 3424633) (lf 1062977067757174888) (lf 44531361882121)) (node (lf 516147) (lf 1008918473160097808) (lf 516147) (lf 516147)) (node (lf 9076798002144061472918) (lf 9150503893848021368884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913395) (lf 1130533264412213352) (lf 7986913395) (lf 7986913395))) (node (node (lf 1335331) (lf 112161125400616) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 918834390011314230) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 8855446067257749012544) (lf 1827031) (lf 1827031)) (node (lf 9372063017957968363734) (lf 1107986672530669576) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11068532865973856059404) (lf 13691543628) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502125705) (lf 1144024264971190312) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927751) (lf 9150593984532266614870) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 8707836058382994440206) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3522833) (lf 8560027923010472411158) (lf 1597573)) (node (lf 8707709974640019669132) (lf 16644333688) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1117015860944044072) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 138000521560072) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 109960357789828) (lf 3211609) (lf 135252279689334) (lf 109960357789828)) (node (lf 9002839869819446395028) (lf 1144008871808172048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564352197) (lf 8264961095818015064110) (lf 14564352197) (lf 14564352197)) (node (lf 69826572574823) (lf 138004279984232) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516339626117) (lf 131954482479139) (lf 127556503011396) (lf 99516339626117)) (node (lf 8389140541) (lf 1135043453861691408) (lf 8389140541) (lf 8389140541)) (node (lf 15101272265) (lf 8265042165009354391606) (lf 15101272265) (lf 15101272265)) (node (lf 139104664576181) (lf 6124958618387998687240) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810742502000967812) (lf 11678277678) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 1144026466008154188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 9371909869724328706120) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905641238713) (lf 8707908112678497615880) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 114359276273686) (lf 2483134469)) (node (lf 7010555477762724118670) (lf 1117015860944044099) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871693) (lf 7379508371979579588652) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992019110461640) (lf 138001058463756) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42332338626565) (lf 3260771) (lf 1062977067220303976) (lf 42332338626565)) (node (lf 105015777091735) (lf 1080962874132037648) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269854691476) (lf 138550143057966) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1144046262788374702) (lf 1130512371275055172) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 963870385950048390) (lf 138551552344080) (lf 130855843250256) (lf 963870385950048390)) (node (lf 4362592303) (lf 810742501396086828) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 8265105215404137693238) (lf 1827027) (lf 1827027)) (node (lf 66528440377399) (lf 82472499068936) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1035927981531652258) (lf 1080963977066709046) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166964805) (lf 1144050655263965304) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 9298122895628379537484) (lf 1876069) (lf 1876069)) (node (lf 2072701) (lf 11812306956) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1044931881579905060) (lf 1105927)) (node (lf 3691421747) (lf 10469310480) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 9150449846254446313516) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930637) (lf 138001058529300) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828892453707908) (lf 3408241) (lf 1044943977549987910) (lf 918828892453707908)) (node (lf 136901614297269) (lf 1116998268757737488) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311441649815) (lf 105565196386356) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507191877809) (lf 1130531063778312272) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237135) (lf 117660831678550) (lf 1237135) (lf 1237135)) (node (lf 175926223028284) (lf 1080959578550435886) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810589) (lf 9150503900445091135552) (lf 1810589) (lf 1810589)) (node (lf 140204444672215) (lf 891809492369981448) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15772000427) (lf 1144021520621748288) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 12885426216) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676933) (lf 139652339056726) (lf 15906676933) (lf 15906676933)) (node (lf 14093884496544902398014) (lf 82472901722126) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 972878685722574886) (lf 13355835527)) (node (lf 11363716799950764785684) (lf 123151745089552) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 132506252353741) (lf 8855446056262632734764) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057823949) (lf 1130512369261789222) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1225023080250851336) (lf 3187075) (lf 1108016362565845102) (lf 1225023080250851336)) (node (lf 417835) (lf 1144026463994478608) (lf 417835) (lf 417835)) (node (lf 66526963769431) (lf 136351522422836) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880243) (lf 16846225512) (lf 16577880243) (lf 16577880243))) (node (node (lf 417827) (lf 117658683621416) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1116992773615976502) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 9298239982621621616704) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957162926262) (lf 7969876220142187741192) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 130304007577771) (lf 1008918479804039244) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 1080976068271767592) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 9298239994716249522262) (lf 6912794663) (lf 6912794663)) (node (lf 3449251) (lf 828744804740546580) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 91269531746326) (lf 1597575)) (node (lf 11142112669538808283150) (lf 16913031292) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132727140421) (lf 1135039055815114792) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807751488355205487820872) (lf 1130517864806744072) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1006739467) (lf 3490139) (lf 13154779204) (lf 1006739467)) (node (lf 30239992635415) (lf 900815587817930768) (lf 30239992635415) (lf 30239992635415)) (node (lf 14161584277) (lf 8265006131814288850990) (lf 14161584277) (lf 14161584277)) (node (lf 110621361578709332567834670) (lf 138005219508342) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 810733704834072708) (lf 94568939094032) (lf 114362497499206) (lf 810733704834072708)) (node (lf 12953559221) (lf 95667980976168) (lf 12953559221) (lf 12953559221)) (node (lf 1117015867454570696) (lf 112162400469046) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104933028021) (lf 8707502788712033533960) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8412526040113556504708) (lf 900818886352986164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 16644276344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 9298239987019668127816) (lf 1876163) (lf 1876163)) (node (lf 1121531563521933496) (lf 9003074032256896827400) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 127553416003606) (lf 4630814725)) (node (lf 8781505959783715618958) (lf 1144037459110920259) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 8855247897879028072492) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 1130531059214909452) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 3211625) (lf 15839133804) (lf 95118293049483)) (node (lf 135802102669463) (lf 900819985864507408) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 9371909855430677545006) (lf 1761367) (lf 1761367)) (node (lf 62129856946281) (lf 1130534361507938372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5972860937) (lf 94568940011564) (lf 8781713147352444665944) (lf 5972860937)) (node (lf 8523341871) (lf 11544002604) (lf 8523341871) (lf 8523341871)) (node (lf 2056403) (lf 9298167919530025418806) (lf 2056403) (lf 2056403)) (node (lf 66528440148023) (lf 8707601867903835865096) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 22542605918217) (lf 900825483422752832) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 963864884028997672) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 9298167931624653324364) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675216444) (lf 972878683977744396) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 12349374500) (lf 1543626759)) (node (lf 12148170899) (lf 100066027552784) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 112161729380396) (lf 53331750395921) (lf 53331750395921)) (node (lf 68726792429613) (lf 138000521674774) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961448974183116652550) (lf 3195253) (lf 1044949475108126800) (lf 9961448974183116652550)) (node (lf 1116998273120780468) (lf 13422362640) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804116164759) (lf 109963242962996) (lf 135804116164759) (lf 135804116164759)) (node (lf 132506789224625) (lf 1130538760359821392) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1826959) (lf 138549405122684) (lf 1826959) (lf 1826959)) (node (lf 21475369022) (lf 918833290499686452) (lf 21475369022) (lf 21475369022)) (node (lf 1826911) (lf 123158187999296) (lf 1826911) (lf 1826911)) (node (lf 136905775308983) (lf 1062946278210371592) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1417261) (lf 963880277192015907) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1135012667535654952) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 139653010145376) (lf 15369543845) (lf 15369543845)) (node (lf 1148555360443678910) (lf 8560036925811680657422) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 8560226090190170095654) (lf 7305658333200028598407)) (node (lf 99517816152213) (lf 783720896249823248) (lf 99517816152213) (lf 99517816152213)) (node (lf 131955422757064) (lf 9298276000423524368428) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057627309) (lf 1130533259983028262) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 7674737355146901635140) (lf 82814444134824463330082835)) (node (lf 1548459) (lf 16643981328) (lf 1548459) (lf 1548459)) (node (lf 8120901719) (lf 9298167918430513791028) (lf 8120901719) (lf 8120901719)) (node (lf 68727597867123) (lf 1130537662861443182) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1466531) (lf 139648916504616) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1116998271174115392) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098192) (lf 112163608428616) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528440393817) (lf 7674737322161552801800) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 103915728511141) (lf 1135019269370642508) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668971721) (lf 14362001448) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 9298240000213807661152) (lf 15638257831) (lf 15638257831)) (node (lf 3383707) (lf 972874286468104212) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 12349243412) (lf 286725)) (node (lf 103915460010125) (lf 15033720928) (lf 103915460010125) (lf 103915460010125)) (node (lf 7969930299079227113608) (lf 17046683688) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 9372081032898448162936) (lf 16577781927) (lf 16577781927))) (node (node (lf 40134925950981) (lf 3211601) (lf 8707908129171172032550) (lf 40134925950981)) (node (lf 134702591025317) (lf 918828887084204048) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839151123) (lf 8264952088618760306734) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007368016167116) (lf 12349472795) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 3359103) (lf 8560226106682844512324) (lf 14161207443)) (node (lf 1466539) (lf 1135024762163740688) (lf 1466539) (lf 1466539)) (node (lf 12691900407449987498056) (lf 7527136373262611120182) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 13724936103172250681396) (lf 16846340214) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 88255274414894044227608610) (lf 1008900880973791267) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13758963909) (lf 1135017067730141256) (lf 13758963909) (lf 13758963909)) (node (lf 1013431976714764496) (lf 123158724870216) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1693419988130267224) (lf 8560226073697495678984) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1597587) (lf 3227941) (lf 891813891356016662) (lf 1597587)) (node (lf 105015240155303) (lf 1080981571400237142) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 6641611587432091074604) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404873) (lf 1130537656016338952) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624270987) (lf 3473761) (lf 1044949474571255888) (lf 13624270987)) (node (lf 11437512784544503578646) (lf 1135002771930857488) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564237461) (lf 8265042160611307880494) (lf 14564237461) (lf 14564237461)) (node (lf 132507192058031) (lf 138002669437008) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838921751) (lf 1597456) (lf 8560262142076933308496) (lf 5838921751)) (node (lf 12685058205) (lf 117658213859368) (lf 12685058205) (lf 12685058205)) (node (lf 778315) (lf 9371864823832450269238) (lf 778315) (lf 778315)) (node (lf 139104664461493) (lf 6051207670890045292552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811120682653817520134) (lf 1008905279020367907) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 1144031963566293078) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892515) (lf 123158993305676) (lf 1892515) (lf 1892515)) (node (lf 2056315) (lf 792723703766220812) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 792724804888477732) (lf 10000375941)) (node (lf 132504104607917) (lf 1144046255204073539) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132676) (lf 9150404810258172526636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 138000521609230) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 3195245) (lf 936856486981271620) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 1144014369366392848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 9372026949020989390894) (lf 65426780905495) (lf 65426780905495)) (node (lf 1657386792662138960) (lf 1130522267014070342) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 153937533632520) (lf 107215269888064) (lf 135254426697816) (lf 153937533632520)) (node (lf 12819292335) (lf 1144008873822109740) (lf 12819292335) (lf 12819292335)) (node (lf 8389402717) (lf 7527172407557188288576) (lf 8389402717) (lf 8389402717)) (node (lf 69826975162423) (lf 7674593206973476683784) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1333122667058085896) (lf 13087801408) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 48933703852101) (lf 864791188308672552) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 9298276018015710412876) (lf 7852564517) (lf 7852564517)) (node (lf 1139548161054572732) (lf 7969876222341210996748) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 127554355527716) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 136349911810064) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192721) (lf 117659287601196) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091627) (lf 1130537656955863062) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9346855575561) (lf 3277175) (lf 1071975470918910040) (lf 9346855575561)) (node (lf 499755) (lf 1135017065582231568) (lf 499755) (lf 499755)) (node (lf 8191327264458147414166) (lf 112162266251316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367650955440) (lf 1130534362850115672) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1843393) (lf 105564055535656) (lf 1843393) (lf 1843393)) (node (lf 12953559217) (lf 1116991674104348724) (lf 12953559217) (lf 12953559217)) (node (lf 17114603743) (lf 8265105220901695832128) (lf 17114603743) (lf 17114603743)) (node (lf 140204310323383) (lf 972878683709308936) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11068316684945203691532) (lf 1080973874818842696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035271) (lf 1080973869248479272) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 139654620758136) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 972878684111962126) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3326223) (lf 8707908119275567382548) (lf 1138821)) (node (lf 8707709976289488486564) (lf 16107462768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443753096) (lf 1135024762163740712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129454227529) (lf 1130484879457419272) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 4899282953) (lf 3359063) (lf 118759605272664) (lf 4899282953)) (node (lf 6936804533563976614036) (lf 1080958476085461008) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728659) (lf 7527091332868290822190) (lf 1728659) (lf 1728659)) (node (lf 9298226494919463764140) (lf 138001998282822) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626131) (lf 3506559) (lf 8707836088069808390212) (lf 99516339626131)) (node (lf 1548349) (lf 1144037459110920208) (lf 1548349) (lf 1548349)) (node (lf 123709622509769) (lf 9298023804341949300790) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712114419) (lf 8559919828922833928200) (lf 16712114419) (lf 16712114419))) (node (node (lf 99517413499013) (lf 864786796906020910) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495621) (lf 1080976071224852556) (lf 13490495621) (lf 13490495621)) (node (lf 942187) (lf 139651399532616) (lf 942187) (lf 942187)) (node (lf 136905775456441) (lf 8707836055084459556872) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 12349259798) (lf 1409359877)) (node (lf 131403384971431) (lf 1080987066810892384) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082829) (lf 9371729710346070769708) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 1130484879725854732) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 24740152582155) (lf 3162467) (lf 1044953872617767000) (lf 24740152582155)) (node (lf 101717107957911) (lf 900818886352863248) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443285653) (lf 123156980039726) (lf 16443285653) (lf 16443285653)) (node (lf 1144046262788374758) (lf 138005085356148) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12282159239) (lf 131954482479120) (lf 8707908152260916215888) (lf 12282159239)) (node (lf 16980091037) (lf 138548935098408) (lf 16980091037) (lf 16980091037)) (node (lf 1810643) (lf 136351656640566) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 7969669054559328321544) (lf 2023543) (lf 2023543))) (node (node (lf 127005338427527) (lf 1116999922052169780) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 1117024659453182064) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 139651667968076) (lf 1990851) (lf 1990851)) (node (lf 2089211) (lf 101166882062348) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 91270471270436) (lf 13221666949)) (node (lf 131954281685166) (lf 1144050653250650179) (lf 131954281685166) (lf 131954281685166)) (node (lf 8707854107422429315212) (lf 7896071249239915102252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930667) (lf 16845488142) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918828891447050372) (lf 3244399) (lf 13154844740) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 963875879145439248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 9297978767246163886132) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192107185) (lf 1130538759688732742) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12684861581) (lf 1335452) (lf 12684861581) (lf 12684861581)) (node (lf 17114325167) (lf 11678220334) (lf 17114325167) (lf 17114325167)) (node (lf 16980386013) (lf 112163071557696) (lf 16980386013) (lf 16980386013)) (node (lf 136905775538391) (lf 91268592222216) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7181033515) (lf 1116999922857476160) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 1135007169977434152) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 131955757547606) (lf 15638241477) (lf 15638241477)) (node (lf 69826975227999) (lf 118756651761676) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 1044931881714122790) (lf 13355786375)) (node (lf 64324987297813) (lf 105557411561488) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078755344) (lf 138550008840236) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 139104127639725) (lf 138000521805862) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1224988445433233416) (lf 3449251) (lf 1108013064030961768) (lf 1224988445433233416)) (node (lf 516139) (lf 1080976068271767568) (lf 516139) (lf 516139)) (node (lf 9076798001593970114710) (lf 9298077846437966217268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 1130534363923857512) (lf 16577896691) (lf 16577896691))) (node (node (lf 303139) (lf 112163272884264) (lf 303139) (lf 303139)) (node (lf 581699) (lf 12215091254) (lf 581699) (lf 581699)) (node (lf 2089183) (lf 9150593972437638709312) (lf 2089183) (lf 2089183)) (node (lf 9372063017957968363702) (lf 12349145096) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11068532865973856010252) (lf 13690830915) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147913) (lf 13690830888) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 9298167937122211463254) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 118756785979406) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3358995) (lf 90170020102166) (lf 1138823)) (node (lf 8707709976289488437388) (lf 16643981379) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053954476615417994) (lf 1135030259721961512) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 66528037642281) (lf 138001058430984) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 109960357789828) (lf 3277145) (lf 1507504) (lf 109960357789828)) (node (lf 9002857884217955877012) (lf 810743593928343568) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443449555) (lf 9150404811357684154414) (lf 16443449555) (lf 16443449555)) (node (lf 69826572574767) (lf 138004548419692) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537312389) (lf 10940022800) (lf 129755526299716) (lf 10537312389)) (node (lf 4094074925) (lf 1144050653250650128) (lf 4094074925) (lf 4094074925)) (node (lf 16711950553) (lf 8855337975369133785142) (lf 16711950553) (lf 16711950553)) (node (lf 16443662517) (lf 792711608869699592) (lf 16443662517) (lf 16443662517))) (node (node (lf 1026919682631049378) (lf 1080959579020197934) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 14362574934) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 9150593976835685220424) (lf 1892581) (lf 1892581)) (node (lf 136905641107641) (lf 9076842994153359736840) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 8707836062781040951318) (lf 4630618117)) (node (lf 8781505959783715651750) (lf 1135030262339436640) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 7527082324569524437036) (lf 121510062301381) (lf 121510062301381)) (node (lf 1117020816129425608) (lf 1130511268005314572) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42334217707533) (lf 3309923) (lf 1071984266475061352) (lf 42334217707533)) (node (lf 135802505339063) (lf 1135006070465789968) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098997070428668052) (lf 139649654702126) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1144046262788341934) (lf 1130522266879852612) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1543675913) (lf 139646432993296) (lf 135253889826896) (lf 1543675913)) (node (lf 8523358271) (lf 819749700650844204) (lf 8523358271) (lf 8523358271)) (node (lf 1827019) (lf 9150548930943806783542) (lf 1827019) (lf 1827019)) (node (lf 69827109511255) (lf 792723703497785352) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1035923583015338118) (lf 1135007169977540662) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 1144052854287220860) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 9371909871923351961676) (lf 7315726437) (lf 7315726437)) (node (lf 68727329366109) (lf 882806691430170636) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 11812503588) (lf 1006706695)) (node (lf 3557187603) (lf 94568469331984) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418185) (lf 9298023798844391161900) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727060930605) (lf 1130512368053829652) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3457393) (lf 1107994372333289542) (lf 1171471)) (node (lf 136902151184567) (lf 1135012667535654928) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804250415255) (lf 8265006135112823734324) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856721) (lf 1130533262801600592) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1564823) (lf 131952335356016) (lf 1564823) (lf 1564823)) (node (lf 175926223028284) (lf 1116988375569465390) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980353229) (lf 9298077853035035983936) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672183) (lf 936845488643768328) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11745452171) (lf 13423108168) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 1008911876090232872) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 131956428636256) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544365527102) (lf 6125057700878335901710) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 1062950678270148646) (lf 11208417415)) (node (lf 101716973740197) (lf 131948911853584) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353737) (lf 9150593961442522431532) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057823917) (lf 1130517866820010022) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225023080250834952) (lf 3219847) (lf 15973417070) (lf 1225023080250834952)) (node (lf 94905178124558540946620442) (lf 14362001424) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288983) (lf 138550545711156) (lf 6510288983) (lf 6510288983)) (node (lf 16309182643) (lf 1130534364192292972) (lf 16309182643) (lf 16309182643))) (node (node (lf 1351843) (lf 123156241842216) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1135007172125491254) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 9298276011418640646208) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372058511608756486326) (lf 8560172030501967134728) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 95119232770189) (lf 1080976071694614604) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906181) (lf 1117004865827602472) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 9298276023513268551766) (lf 16040927463) (lf 16040927463)) (node (lf 3482023) (lf 82473304375316) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3473689) (lf 101166882144278) (lf 1204363)) (node (lf 11142328850567594852390) (lf 17046986878) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162629) (lf 1144046255204073512) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487820840) (lf 1130522262853320712) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9597722763) (lf 3318163) (lf 972886382975057990) (lf 9597722763)) (node (lf 65424633258023) (lf 11677319184) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443400341) (lf 9150449847353957941294) (lf 16443400341) (lf 16443400341)) (node (lf 13503521126143666995246) (lf 1441819) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1237015) (lf 107214463729680) (lf 8560262136579375169606) (lf 1237015)) (node (lf 12953559213) (lf 100066027552808) (lf 12953559213) (lf 12953559213)) (node (lf 778333) (lf 8265060179407863906358) (lf 778333) (lf 778333)) (node (lf 16712114405) (lf 78074452492296) (lf 16712114405) (lf 16712114405))) (node (node (lf 1368103) (lf 12080021539) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 16912711804) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 9372026963314640552008) (lf 1876131) (lf 1876131)) (node (lf 1121531563521802424) (lf 129751499767816) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 129752439291926) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 1117024657037197347) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 9297969755648862617644) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 1130533258238197772) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093899) (lf 3228009) (lf 15973351534) (lf 112710479093899)) (node (lf 100617327796375) (lf 918834384642424848) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 8855446057362144362542) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946257) (lf 1130537660042870852) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 153933104447496) (lf 107213927710764) (lf 9003074076237361938520) (lf 153933104447496)) (node (lf 12953575607) (lf 963864888726962220) (lf 12953575607) (lf 12953575607)) (node (lf 2056395) (lf 9371954895824997842998) (lf 2056395) (lf 2056395)) (node (lf 69826975260759) (lf 9076536749378697986056) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 57727112241189) (lf 918841539252813888) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 1008900880973791272) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 9371954907919625748556) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050138345532) (lf 1044936278015803404) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 114360215797796) (lf 2617368583)) (node (lf 16308936883) (lf 105563585773584) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418129) (lf 8265060173910305767468) (lf 62127843418129) (lf 62127843418129)) (node (lf 68726792233005) (lf 1130511268676403222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961448974183116652550) (lf 3228021) (lf 1062963873617641552) (lf 9961448974183116652550)) (node (lf 136351858475188) (lf 963880277192015888) (lf 136351858475188) (lf 136351858475188)) (node (lf 135804653068487) (lf 7896107282434980642868) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085498367919587536) (lf 13959299099) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14966513807) (lf 138551552606332) (lf 14966513807) (lf 14966513807)) (node (lf 21475369020) (lf 12080873524) (lf 21475369020) (lf 21475369020)) (node (lf 6510338135) (lf 131954281152576) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421719) (lf 11812274184) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 24741897609229) (lf 963880277192015939) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125765) (lf 918844280247222312) (lf 119310502125765) (lf 119310502125765)) (node (lf 9003074085041038983332) (lf 136355548954736) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1148555360443547838) (lf 101166882078734) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1122313) (lf 3391821) (lf 114360350015526) (lf 1122313)) (node (lf 134702322573461) (lf 810742494416699408) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430988) (lf 9372062976718496792620) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127590605) (lf 1130534359494672422) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 3441021) (lf 7969885260326791331908) (lf 10134659219)) (node (lf 2056381) (lf 16912449552) (lf 2056381) (lf 2056381)) (node (lf 66526963769417) (lf 9371954894725486215220) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329415221) (lf 1130538762373087342) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1351717) (lf 139646432993320) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755778) (lf 1144019868938387520) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15101321433) (lf 8265060189303468556360) (lf 15101321433) (lf 15101321433)) (node (lf 66528440295513) (lf 7969885227341442498568) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 97318390243469) (lf 1144026463994478659) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013001) (lf 15033172008) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 9298276029010826690656) (lf 16577847527) (lf 16577847527)) (node (lf 3178761) (lf 11812372500) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548871) (lf 3326221) (lf 114359142055956) (lf 548871)) (node (lf 130304812884133) (lf 15033172035) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 1008923970718318632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 2056219) (lf 15503777959) (lf 15503777959))) (node (node (lf 2751602697) (lf 3244369) (lf 9076843010646034153510) (lf 2751602697)) (node (lf 134702591025301) (lf 11543085072) (lf 134702591025301) (lf 134702591025301)) (node (lf 12470512451469747699730) (lf 9297969756748374245422) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9298240007368016167084) (lf 12349472891) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 945853788350218387) (lf 3383707) (lf 8707800059272789360708) (lf 945853788350218387)) (node (lf 2056371) (lf 1080987063388209168) (lf 2056371) (lf 2056371)) (node (lf 15101272279) (lf 105565330604086) (lf 15101272279) (lf 15101272279)) (node (lf 13724918087124272316468) (lf 792710509358055432) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 88255274378863047984037892) (lf 1135014320024813612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 13691486284) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 131954818023496) (lf 843877) (lf 843877)) (node (lf 136905775554793) (lf 8707800026287440527368) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 936849887629803542) (lf 7158066364012550996100)) (node (lf 97318524477583) (lf 1117010368419266646) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 6715398563727063498796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 1130538755527983112) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624500363) (lf 3490145) (lf 1062963873080770640) (lf 13624500363)) (node (lf 11437512780695877238806) (lf 1144009971319816208) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16443449493) (lf 112161863598126) (lf 16443449493) (lf 16443449493)) (node (lf 140203907735727) (lf 138003206307928) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282159251) (lf 117660831105040) (lf 8707836094666878156880) (lf 12282159251)) (node (lf 16980091061) (lf 123155772080168) (lf 16980091061) (lf 16980091061)) (node (lf 778267) (lf 117659958689846) (lf 778267) (lf 778267)) (node (lf 16980549813) (lf 6124994647185017716744) (lf 16980549813) (lf 16980549813))) (node (node (lf 88859811120685952352403462) (lf 1008905283517022260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963880284776317062) (lf 1080987066341130336) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990891) (lf 131955086458956) (lf 1990891) (lf 1990891)) (node (lf 1024123) (lf 792724803277864972) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 828753601907441700) (lf 11074117765)) (node (lf 105564995961004) (lf 1144046259834699888) (lf 105564995961004) (lf 105564995961004)) (node (lf 8117504253868195217548) (lf 9297978762848117375020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 1130511268139532302) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552966797) (lf 3244397) (lf 1044942878038360132) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 900825483422728208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 9298276001523035996206) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657386792527921232) (lf 1130531063107223622) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 221203) (lf 109964250284104) (lf 8781713156148537688168) (lf 221203)) (node (lf 1564855) (lf 810743600907714606) (lf 1564855) (lf 1564855)) (node (lf 8389369933) (lf 109964048269376) (lf 8389369933) (lf 8389369933)) (node (lf 69826975031351) (lf 7969741112153366380552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1333122667058069512) (lf 1008911876090257472) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57729796874309) (lf 900819985864507432) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 9372062994310682837068) (lf 6778560549) (lf 6778560549)) (node (lf 1139548160517701820) (lf 7969930265536739541004) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 101166882275366) (lf 9597689991)) (node (lf 1482805) (lf 138548935098384) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078755400) (lf 123156845821996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057873101) (lf 16845553686) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898509) (lf 3342711) (lf 1108004267937939544) (lf 44531361898509)) (node (lf 499739) (lf 1144024264971190288) (lf 499739) (lf 499739)) (node (lf 9076798002144061571222) (lf 8265060178308352278580) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085497268139327664) (lf 1130537661385048152) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15101075613) (lf 109962102112296) (lf 15101075613) (lf 15101075613)) (node (lf 12953526449) (lf 1135006072613863476) (lf 12953526449) (lf 12953526449)) (node (lf 1843423) (lf 9150548936441364922432) (lf 1843423) (lf 1843423)) (node (lf 140204310192311) (lf 1044936277747367944) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11068532865973856059428) (lf 1135017070347386952) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 1117002666804314152) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 139654889193596) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 12349194254) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 6125057705276382412822) (lf 1204357)) (node (lf 8707655931444491223180) (lf 16107044931) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 1144031961552699432) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 1130485978969063432) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 127555698294888) (lf 79791760605864921497911300)) (node (lf 9002857885867424759972) (lf 1116987273641295888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 100067235512366) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007367613317292) (lf 138002669371472) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10537312403) (lf 3539327) (lf 118760409858116) (lf 10537312403)) (node (lf 4362575925) (lf 1135039055815114768) (lf 4362575925) (lf 4362575925)) (node (lf 136904298930391) (lf 9371810780636921724982) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641320629) (lf 76974940848136) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 125906229502117) (lf 900815587817930787) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609413) (lf 1117004868243882060) (lf 15369609413) (lf 15369609413)) (node (lf 876611) (lf 8855401035659521736776) (lf 876611) (lf 876611)) (node (lf 136905775325369) (lf 9076770936559321677832) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 107762206408726) (lf 2483101701)) (node (lf 131403384971407) (lf 1080987068958376032) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 6715425585324827770924) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803273) (lf 1130494775330652172) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42332338626571) (lf 3195235) (lf 1062968271127281752) (lf 42332338626571)) (node (lf 135802102669491) (lf 918833285130780688) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854691524) (lf 131953073193006) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9372026984762366017710) (lf 1507355) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429642887) (lf 136347495456784) (lf 127557308317776) (lf 14429642887)) (node (lf 1564735) (lf 139648446742568) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 138550679928886) (lf 1810635) (lf 1810635)) (node (lf 69827109511283) (lf 8559964864919107715080) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 127005875298439) (lf 1135014320561684532) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 1135039057962696816) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 8265105227498765598796) (lf 1990819) (lf 1990819)) (node (lf 2056435) (lf 936845488912203788) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221798021) (lf 3473719) (lf 101166882258980) (lf 13221798021)) (node (lf 131954281685164) (lf 1144050657881211000) (lf 131954281685164) (lf 131954281685164)) (node (lf 8707854109071898083468) (lf 8265006130714777223212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478797) (lf 1130494775867523092) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828892453707914) (lf 3285391) (lf 936857586492899398) (lf 918828892453707914)) (node (lf 9076653868811560468630) (lf 1008911876090232848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 7379562419573154644020) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074449) (lf 16845946950) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832345229) (lf 1278019) (lf 14832345229) (lf 14832345229)) (node (lf 2089151) (lf 963865988238589998) (lf 2089151) (lf 2089151)) (node (lf 1810637) (lf 8265060184905422045248) (lf 1810637) (lf 1810637)) (node (lf 136905775538359) (lf 101166882029576) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11745468587) (lf 1135014321366990912) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 900825483422728232) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 136353804124246) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902529118) (lf 8707908114877520871436) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 11812519974) (lf 10134610055)) (node (lf 11363464594523139899412) (lf 112155286634512) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 123709085556937) (lf 139649520484396) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307900154029) (lf 138001058676774) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035389073414974177288) (lf 3506553) (lf 15570763880) (lf 10035389073414974177288)) (node (lf 516123) (lf 1117004865827602448) (lf 516123) (lf 516123)) (node (lf 1777753) (lf 123157382692916) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 1130537662458789992) (lf 16443662515) (lf 16443662515))) (node (node (lf 319523) (lf 1335336) (lf 319523) (lf 319523)) (node (lf 614467) (lf 963870386285101110) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 9298167925027583557696) (lf 1843297) (lf 1843297)) (node (lf 9372063017957968232630) (lf 7305793433487435923464) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 97318390292645) (lf 13691805772) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013061) (lf 963882476215304232) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798663) (lf 9371954913417183887446) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 8707908115977032499214) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3391763) (lf 792724803948953622) (lf 1204359)) (node (lf 1433647) (lf 16912769148) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1144037459110920232) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 1130511267736879112) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13422895238) (lf 3359067) (lf 891820490170613828) (lf 13422895238)) (node (lf 9002857885867424645268) (lf 819750793317302288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564352149) (lf 9371765740242601426990) (lf 14564352149) (lf 14564352149)) (node (lf 69826438324271) (lf 138004682637422) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147990677) (lf 13087506448) (lf 7969930297422576746566) (lf 12147990677)) (node (lf 8389107765) (lf 1144052852273938448) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 9298059833138968330294) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028069) (lf 828740405888663560) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1026915284114751620) (lf 1144009973803499566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736550504451858498) (lf 15033663584) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925349) (lf 9371954905720602493000) (lf 1925349) (lf 1925349)) (node (lf 136904835801273) (lf 127552476479496) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 118757322850326) (lf 2483200005)) (node (lf 8781442908838841073806) (lf 1135030264486920288) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 98967589650476) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117024664621465800) (lf 1130512367516958732) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 81000834017446539126980612) (lf 3342691) (lf 15570698344) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 1144013269854748688) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269451923604) (lf 8265105211006091182126) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1144045712696983726) (lf 1130531062973005892) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5972877333) (lf 139651063988240) (lf 8707908156658962727000) (lf 5972877333)) (node (lf 4228309039) (lf 900814493943660588) (lf 4228309039) (lf 4228309039)) (node (lf 2056415) (lf 8855446061760190873654) (lf 2056415) (lf 2056415)) (node (lf 69827109511223) (lf 828752500516749320) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1035927981061849222) (lf 1144014371850010678) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 864785690750451752) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 8855446073854818779212) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675347548) (lf 891813890684928012) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 972878685588357156) (lf 2617319431)) (node (lf 7717969971) (lf 95667980976144) (lf 7717969971) (lf 7717969971)) (node (lf 44535388905489) (lf 9371810775139363586092) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722466349) (lf 1130533258775068692) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25839664226315) (lf 3482023) (lf 13289062470) (lf 25839664226315)) (node (lf 136902151184565) (lf 1144019866924613648) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804116164807) (lf 9298023803242437673012) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507057856689) (lf 1130534362313244752) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1826967) (lf 131954482839664) (lf 1826967) (lf 1826967)) (node (lf 175926223028284) (lf 1135002774078980142) (lf 175926223028284) (lf 175926223028284)) (node (lf 14832738461) (lf 9371864829330008408128) (lf 14832738461) (lf 14832738461)) (node (lf 136905775440087) (lf 972874285662797832) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15772016811) (lf 13422362691) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 1080969471201902632) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 136354475212896) (lf 16443547845) (lf 16443547845)) (node (lf 140204310388927) (lf 8560027918612425900046) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 1107986674543935526) (lf 13355901063)) (node (lf 101716973740181) (lf 136347495235600) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080987069898653896) (lf 9298167914032467279916) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104396091597) (lf 1130522264866586662) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1543675923) (lf 3375485) (lf 16376070260) (lf 1543675923)) (node (lf 1564861) (lf 15033171984) (lf 1564861) (lf 1564861)) (node (lf 66526426882121) (lf 139650057355316) (lf 66526426882121) (lf 66526426882121)) (node (lf 9224480056519836713138) (lf 1130537662727225452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368227) (lf 123158389325864) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 918839887569453120) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 9372062987713613070400) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2039929) (lf 8707745983091911983112) (lf 2039929) (lf 2039929))) (node (node (lf 130303739125925) (lf 1117004865827602499) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 1135019264605519912) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 9372062999808240975958) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 792724803814735892) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3490073) (lf 972874286602321942) (lf 1335435)) (node (lf 97318524510375) (lf 17046683715) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 1135043453861691432) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807456308923179341512744) (lf 1130531058946473992) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476770955) (lf 3375457) (lf 1044943977013116998) (lf 11476770955)) (node (lf 65424633159703) (lf 963865983540641808) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482329) (lf 9298023799943902789678) (lf 16443482329) (lf 16443482329)) (node (lf 140203907735787) (lf 2056368) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3691175955) (lf 109964249595920) (lf 118760544075846) (lf 3691175955)) (node (lf 12953559197) (lf 109961632350248) (lf 12953559197) (lf 12953559197)) (node (lf 761939) (lf 8855355989767643299894) (lf 761939) (lf 761939)) (node (lf 136905641205941) (lf 792714907404632072) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 30239724216359) (lf 12080144436) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 17046929534) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 9372062992111659581512) (lf 1925351) (lf 1925351)) (node (lf 9187586568371679461560) (lf 135249057988616) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 10000343173) (lf 3522861) (lf 130851950936086) (lf 10000343173)) (node (lf 106114751783085) (lf 1117024657037197379) (lf 106114751783085) (lf 106114751783085)) (node (lf 121509793800333) (lf 9371756731943835041836) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 1130537656284774412) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 3309929) (lf 16376004724) (lf 112711552835723)) (node (lf 135801968418967) (lf 12214255632) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 9150593962542034059310) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913489) (lf 1130538759554515012) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056275651919880) (lf 95668451639342) (lf 129756868477016) (lf 1261056275651919880)) (node (lf 12953575599) (lf 1080958479038808108) (lf 12953575599) (lf 12953575599)) (node (lf 1126021967398977738) (lf 9298239977124063477814) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69826975260727) (lf 90169080578056) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 57727112241161) (lf 12885426211) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745223) (lf 1008901980485435432) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 9150666036628746534988) (lf 7315693637) (lf 7315693637)) (node (lf 139104664527037) (lf 1062950676525318156) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 8560262117887677497380) (lf 4764852231)) (node (lf 12282388627) (lf 112160655638544) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 8855355984270085161004) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016824881924623630630988) (lf 1130522263792844822) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745222795) (lf 3277173) (lf 1107999869891428432) (lf 11745222795)) (node (lf 136352328261814) (lf 1008916274136809488) (lf 136352328261814) (lf 136352328261814)) (node (lf 122609976533143) (lf 8855337974269622157364) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587504) (lf 16846028880) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 122058542596238) (lf 139648916750462) (lf 122058542596238) (lf 122058542596238)) (node (lf 12953575609) (lf 963869286773473332) (lf 12953575609) (lf 12953575609)) (node (lf 8523620447) (lf 136352327729216) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421687) (lf 882806691161735176) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 59926403964941) (lf 963880284506996808) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 13422362664) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 138554572243056) (lf 1892455) (lf 1892455)) (node (lf 1148555359906676926) (lf 936845489046421518) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1140924423) (lf 3457357) (lf 8560262118987189125158) (lf 1140924423)) (node (lf 103916265447589) (lf 819749693805658128) (lf 103916265447589) (lf 103916265447589)) (node (lf 131956429430984) (lf 9372080991117006307372) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104127590573) (lf 1130537658029604902) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 3473789) (lf 8560181070686570725444) (lf 12013707411)) (node (lf 1564851) (lf 17046683664) (lf 1564851) (lf 1564851)) (node (lf 6510288969) (lf 9150666023434607001652) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867061) (lf 16846274670) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29140078370853) (lf 878307491996762156) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953832472922519257092) (lf 13423050824) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101321425) (lf 8855355999663247949896) (lf 15101321425) (lf 15101321425)) (node (lf 66528306077785) (lf 8560181037701221892104) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 130304007577765) (lf 1144026468625399884) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 16107044904) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 9372063005305799114848) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 891813891221798932) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 8707836061681529323540) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 15033983072) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 1080981565829988392) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 1130480481410842632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 4899086345) (lf 3342673) (lf 127554489745446) (lf 4899086345)) (node (lf 103915996881045) (lf 963864884028997648) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761491) (lf 7084369475098456277038) (lf 1761491) (lf 1761491)) (node (lf 8855504637150434525356) (lf 16845832368) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 3408255) (lf 114362363281476) (lf 1220629)) (node (lf 2056363) (lf 1117015860944044048) (lf 2056363) (lf 2056363)) (node (lf 14564384969) (lf 8855301946572114755638) (lf 14564384969) (lf 14564384969)) (node (lf 13724936103172250566708) (lf 828739306377019400) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 88255274414891845003001860) (lf 1144008874291871788) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 963882480913006668) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 136352864600136) (lf 942181) (lf 942181)) (node (lf 136905775554745) (lf 114358336749576) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1089541) (lf 3309861) (lf 972878684648833046) (lf 1089541)) (node (lf 131403519221927) (lf 1135024766928781398) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082885) (lf 95669054717996) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803301) (lf 16845438984) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 909820592747806859) (lf 3514795) (lf 1071971072335528016) (lf 909820592747806859)) (node (lf 11437512784544503480342) (lf 819754091852234768) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16443482309) (lf 8265060175009817395246) (lf 16443482309) (lf 16443482309)) (node (lf 140203773485231) (lf 138004548485228) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429642899) (lf 123156241842192) (lf 9076770976141740277840) (lf 14429642899)) (node (lf 12684992669) (lf 131951865233448) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608356753915930) (lf 123157516910646) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443547829) (lf 792716006916276232) (lf 16443547829) (lf 16443547829))) (node (node (lf 100617059360903) (lf 1008905279020490804) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 1117015863360159840) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925315) (lf 136353133035596) (lf 1925315) (lf 1925315)) (node (lf 1040507) (lf 828753600296828940) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 7969741127546529169444) (lf 13221601413)) (node (lf 131953275027628) (lf 1135043458626453624) (lf 131953275027628) (lf 131953275027628)) (node (lf 8707800064226900869260) (lf 7379562415175108132908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 1130533258372415502) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774704907278172292) (lf 3260781) (lf 1062957276547874884) (lf 774704907278172292)) (node (lf 9076653869361651925142) (lf 918839882200645648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 7527091336166825705524) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107241) (lf 1130533262130511942) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537312397) (lf 112161126056012) (lf 9003074085033454960744) (lf 10537312397)) (node (lf 17114325175) (lf 819750800162471982) (lf 17114325175) (lf 17114325175)) (node (lf 1843421) (lf 8855337980866691924032) (lf 1843421) (lf 1843421)) (node (lf 113038991888536552793096246) (lf 8707610875103090622472) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1400875) (lf 1080969474624847936) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 963870381587218472) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 9372081008709192351820) (lf 15906709733) (lf 15906709733)) (node (lf 9335178535360133824700) (lf 114358605185036) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 882802295128490022) (lf 10134560903)) (node (lf 64324987412517) (lf 139648446742544) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396644407632368042000) (lf 131952938975276) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057873069) (lf 138000521789476) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361898505) (lf 3408249) (lf 14497022040) (lf 44531361898505)) (node (lf 1007677) (lf 13690830864) (lf 1007677) (lf 1007677)) (node (lf 9076770979996205891734) (lf 8855355988668131672116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1990771) (lf 16846094424) (lf 1990771) (lf 1990771))) (node (node (lf 15033958556) (lf 112155286634531) (lf 15033958556) (lf 15033958556)) (node (lf 869299194305118384) (lf 864791194482769974) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587351) (lf 9371909865326282195008) (lf 17114587351) (lf 17114587351)) (node (lf 135805189939383) (lf 1062950676256882696) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11068532857727317475340) (lf 1144024269602144328) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906183) (lf 1135017065582231592) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986864231) (lf 8855446079352376918102) (lf 7986864231) (lf 7986864231)) (node (lf 3293443) (lf 114358739402766) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 828752501456273430) (lf 1335429)) (node (lf 8707709976289488486540) (lf 16107724912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 1080987063388209192) (lf 15772262603) (lf 15772262603)) (node (lf 57731139051561) (lf 1130494775062216712) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9195012228) (lf 3539287) (lf 129754721550444) (lf 9195012228)) (node (lf 9002857885867424759956) (lf 1135001672419213328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 7896026214343152943150) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 138003206242392) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 112161125400643) (lf 8707908145663846449220) (lf 12147925139)) (node (lf 4362575917) (lf 1144046255204073488) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043081) (lf 7896107283534492270646) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549875) (lf 6051171642093026263048) (lf 16980549875) (lf 16980549875))) (node (node (lf 125906229436549) (lf 918829992434565166) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758931077) (lf 1135019266753396812) (lf 13758931077) (lf 13758931077)) (node (lf 942147) (lf 9150548940839411433544) (lf 942147) (lf 942147)) (node (lf 136905641238745) (lf 118756383326216) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 108861718052886) (lf 4630585349)) (node (lf 131403384938639) (lf 1117015863829921888) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 7084360466799689891884) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621465828) (lf 138000521592844) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 24740152582149) (lf 3228003) (lf 14496956504) (lf 24740152582149)) (node (lf 105015777091751) (lf 12080021520) (lf 105015777091751) (lf 105015777091751)) (node (lf 990910679371776148) (lf 136351119769646) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1080995317913796782) (lf 2056376) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14429905047) (lf 136352529055760) (lf 129756331606096) (lf 14429905047)) (node (lf 4362592311) (lf 783720903631814700) (lf 4362592311) (lf 4362592311)) (node (lf 2056413) (lf 139650191573046) (lf 2056413) (lf 2056413)) (node (lf 66528440377431) (lf 8707538817509052563464) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 819750800901554310) (lf 12214362166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 1135043456009207928) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 9150548943038434689100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056427) (lf 972874285931233292) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7231862348606289805445) (lf 3506487) (lf 972874287541846052) (lf 7231862348606289805445)) (node (lf 1466419) (lf 1144052856904466556) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 8855301941074556616748) (lf 1712209) (lf 1712209)) (node (lf 68726792478765) (lf 138000521658388) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046286980775231620) (lf 3375473) (lf 972886383511928902) (lf 7527046286980775231620)) (node (lf 106115288719541) (lf 1080969471201902608) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 7527136372163099492404) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192074417) (lf 1130522267685158992) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 990895282651824268) (lf 1597596) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1581121) (lf 1008901984512376878) (lf 1581121) (lf 1581121)) (node (lf 2072797) (lf 8855355995265201438784) (lf 2072797) (lf 2072797)) (node (lf 140204444672231) (lf 882802293115224072) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11611234443) (lf 1144019869408149568) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 918839882200645672) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443613413) (lf 138552827412566) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544902529086) (lf 129751768203276) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 936849888703545382) (lf 11208351879)) (node (lf 11363716799950764785700) (lf 327696) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 132505178579145) (lf 8265105209906579554348) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104396091621) (lf 1130511269750145062) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1225023080250851340) (lf 3539321) (lf 15839199340) (lf 1225023080250851340)) (node (lf 1007679) (lf 1135019264605519888) (lf 1007679) (lf 1007679)) (node (lf 53332287348809) (lf 131953475846196) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880275) (lf 1130538761970434152) (lf 16577880275) (lf 16577880275))) (node (node (lf 352291) (lf 1597480) (lf 352291) (lf 352291)) (node (lf 680003) (lf 1008906382558887990) (lf 680003) (lf 680003)) (node (lf 12986944728738600517712) (lf 9371954901322555981888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9150697582724241866934) (lf 7674728314962298044424) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 97318390292621) (lf 1008918477656555596) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 1008918473160097832) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 9150666042126304673878) (lf 7986798631) (lf 7986798631)) (node (lf 3416479) (lf 792716007721582612) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 8560036930209727168534) (lf 1335431)) (node (lf 61026049777679) (lf 16912449603) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 1117024657037197352) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 1130512367248523272) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13422895236) (lf 3391835) (lf 1044942877501489220) (lf 13422895236)) (node (lf 1499191) (lf 864786790262095888) (lf 1499191) (lf 1499191)) (node (lf 16443400389) (lf 105564793733166) (lf 16443400389) (lf 16443400389)) (node (lf 69826438291503) (lf 138005085290612) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147925125) (lf 10939072528) (lf 8560226107782356140102) (lf 12147925125)) (node (lf 8389107757) (lf 94568469332008) (lf 8389107757) (lf 8389107757)) (node (lf 136904298930377) (lf 9371846809433940754486) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980582645) (lf 8559928836122088685576) (lf 16980582645) (lf 16980582645))) (node (node (lf 1026919682161262724) (lf 878307492533633076) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736542807803314182) (lf 16107405424) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990885) (lf 9150666034429723279432) (lf 1990885) (lf 1990885)) (node (lf 1121531563521933528) (lf 8781713103371979554824) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 8707908120375079010326) (lf 4630683653)) (node (lf 8781505959783715651726) (lf 1144037461594194016) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 8264952087519248678956) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117024664621449416) (lf 1130517865075179532) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9887797121270128132100) (lf 3178857) (lf 1071986465498316908) (lf 9887797121270128132100)) (node (lf 135802102669479) (lf 864791188308672528) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854576788) (lf 9150548926545760272430) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1974385) (lf 1130533261996294212) (lf 1974385) (lf 1974385))) (node (node (lf 5972877321) (lf 10940022824) (lf 127557845188696) (lf 5972877321)) (node (lf 8523341879) (lf 918828892453175340) (lf 8523341879) (lf 8523341879)) (node (lf 1728715) (lf 9150593966940080570422) (lf 1728715) (lf 1728715)) (node (lf 66528440279095) (lf 7969732104954111623176) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 8486322024707295297670) (lf 1144021519950659638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 900814488306286632) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258181) (lf 9150593979034708475980) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347516) (lf 936849886958714892) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 1107986674409717796) (lf 4764803079)) (node (lf 12282405043) (lf 98966515908624) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 9371846803936382615596) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792429645) (lf 16845537300) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 25839664226311) (lf 3178869) (lf 972891881070067792) (lf 25839664226311)) (node (lf 105565532897460) (lf 918844280247222288) (lf 105565532897460) (lf 105565532897460)) (node (lf 118211661586583) (lf 9371810779537410097204) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057660081) (lf 1130537660848177232) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1564815) (lf 136352529350776) (lf 1564815) (lf 1564815)) (node (lf 175926223028284) (lf 1144009973333737518) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980353181) (lf 117660629778496) (lf 16980353181) (lf 16980353181)) (node (lf 136905775440055) (lf 1044931879700856840) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8633859947400709554314) (lf 13423370312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877768) (lf 1116998268757737512) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 138553498501216) (lf 16443547813) (lf 16443547813)) (node (lf 1148555360443678942) (lf 828753600431046670) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 12349390886) (lf 13356032135)) (node (lf 134702591025331) (lf 138546786926608) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734856) (lf 9371954890327439704108) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104396091565) (lf 1130531060959739942) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5570224147) (lf 3391869) (lf 16510287990) (lf 5570224147)) (node (lf 1548467) (lf 16107044880) (lf 1548467) (lf 1548467)) (node (lf 5973401673) (lf 9150593965840568942644) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 16846258284) (lf 2007157) (lf 2007157))) (node (node (lf 1400995) (lf 131952334995496) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 12886179904) (lf 1728707) (lf 1728707)) (node (lf 1585320401457315920) (lf 9372081002112122585152) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528440393833) (lf 107761266884616) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 130303739125901) (lf 1117004870861127756) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 1144026463994478632) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 9150666047623862812768) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 101166882127892) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 11812388886) (lf 1597579)) (node (lf 97318524510351) (lf 17047249022) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162573) (lf 1144050653250650152) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751456828358694338600) (lf 1130533257969762312) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624254603) (lf 3408225) (lf 13288996934) (lf 13624254603)) (node (lf 11437260579116744491030) (lf 1008901980485435408) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832836757) (lf 9371810776238875213870) (lf 14832836757) (lf 14832836757)) (node (lf 132507192090799) (lf 138001864130628) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838659603) (lf 1335312) (lf 127556637229126) (lf 5838659603)) (node (lf 16980123837) (lf 112160655638568) (lf 16980123837) (lf 16980123837)) (node (lf 1007709) (lf 9150503894947532996662) (lf 1007709) (lf 1007709)) (node (lf 16712114357) (lf 8707529810309797806088) (lf 16712114357) (lf 16712114357))) (node (node (lf 56628540153895) (lf 13087703092) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007083520135) (lf 1080981568782991446) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990887) (lf 9372081006510169096264) (lf 1990887) (lf 1990887)) (node (lf 1121531562716496056) (lf 792711609138135052) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 134150485868566) (lf 11074084997)) (node (lf 132503030849709) (lf 1117024662070427760) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886822541) (lf 7084369473998944649260) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 16845471756) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049477) (lf 3342697) (lf 16510222454) (lf 95118293049477)) (node (lf 135802505322647) (lf 1116992771199516688) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254295) (lf 9298167915131978907694) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695761) (lf 16845930564) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 153937533648916) (lf 107214464581684) (lf 130856380121176) (lf 153937533648916)) (node (lf 1581247) (lf 1116987276057837612) (lf 1581247) (lf 1581247)) (node (lf 1810525) (lf 9298276005921082507318) (lf 1810525) (lf 1810525)) (node (lf 65428660084791) (lf 792724803009429512) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 57727112224777) (lf 12886237248) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964745) (lf 864790088797028392) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 9298239989218691383372) (lf 7315693605) (lf 7315693605)) (node (lf 1139548161054703836) (lf 1071957875780075532) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 8707908128071660404772) (lf 2617434119)) (node (lf 16308953267) (lf 1277968) (lf 16308953267) (lf 16308953267)) (node (lf 53331750363153) (lf 9150503889449974857772) (lf 53331750363153) (lf 53331750363153)) (node (lf 110016382146554406048989228) (lf 1130533258909286422) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222791) (lf 3309941) (lf 13960151120) (lf 11745222791)) (node (lf 136352328261812) (lf 1080973869248479248) (lf 136352328261812) (lf 136352328261812)) (node (lf 135804116066455) (lf 9298059832039456702516) (lf 135804116066455) (lf 135804116066455)) (node (lf 8892402629997261095088) (lf 1130531064315183192) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1581213) (lf 139651064234110) (lf 1581213) (lf 1581213)) (node (lf 12953575601) (lf 1008905283047260212) (lf 12953575601) (lf 12953575601)) (node (lf 8523604055) (lf 138551351017536) (lf 8523604055) (lf 8523604055)) (node (lf 135805995245751) (lf 891813890416492552) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 59927477723173) (lf 1008916278633300040) (lf 59927477723173) (lf 59927477723173)) (node (lf 110514274869385) (lf 963880277192015912) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 139654083887216) (lf 7449944167) (lf 7449944167)) (node (lf 9408965512754617893054) (lf 11812323342) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4899020807) (lf 3539277) (lf 8707836071577133973542) (lf 4899020807)) (node (lf 103916265447573) (lf 864785690750451728) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080987069898653896) (lf 7084360467899201519662) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 130307497500845) (lf 1130538757541249062) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161191059) (lf 3506557) (lf 108864805060676) (lf 14161191059)) (node (lf 1564843) (lf 1008923970718318608) (lf 1564843) (lf 1564843)) (node (lf 8120967257) (lf 9298239976024551850036) (lf 8120967257) (lf 8120967257)) (node (lf 68727329300533) (lf 1130538762775740532) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 29139809902597) (lf 11544059948) (lf 29139809902597) (lf 29139809902597)) (node (lf 97926681079912863791333380) (lf 1080973872201597000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 9371864833728054919240) (lf 15101305041) (lf 15101305041)) (node (lf 1693419988264583256) (lf 108860778528776) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 103915728511117) (lf 14362001475) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107668906121) (lf 16643981352) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 9372081019704308629600) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 936849887495585812) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p36069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x239642a88e4915b23cc45685908f7b1a0c34387bd242121b60ba81b48fd31fa443652b18bee0f74957c5cb0c65026e04d80e0a55b010c0a3809d03de031a955c63b0d0d4aa615b81b4a54f0da40178380a54b18ec35752a38d8e17cc35752a189720a5c098529f8d8e46b2918c1d50611219e9188866a53b00bc274529b82da17bc14e81a2a53305b42f881a2a52f17e48ea529590ea4a240d0529386d617b425d8398a52307fc0f78308a51f051c0b3528da31e21ca945c76d0ede17ec8f85289913620ca943c53308854a1611086daa507169435a52818c3e49fe90d88b689d30da42e0838089cf139c29884e8a35301dc8d4527d890e139293dc6eb0baa16ba93cc043028e4912939c29d24e51ffe2f684c307310b2e44d87fe85930b2417e82caa4ef17243c78632a4eb17243c88632a4e705b4939482f8fb61ad2404c0d9105e238440452738bca017c0d152718dd61e1c3b743a386e60e8a937c3ff01290a5603883a685230a5417b8290a31b01dc8c64cd5899e0e8a617d26d19aa0c5c617526d86220c341878c3aa4d700ec0478013019549a60b9804503211a3607d81188d131a342ca8688a4cf11b42a4844ca4cb1e942a280b323f6196c0f4926391fa20ee46a883a907b218c41e52618bc6187a92fc5d90331126624c853ca4bb026c063525b8dd61ca292cc6eb24af175439442b385660ab4184525586860b0a929c46308b6368a45fc0b31711061642a88be806305ac01881e10309494608a828ea14f026c0654771824641023b6c76d0b3e1dc2852d0a5214e1ae485141b78c0606da8f7c33d23dd493e07081cf01360842926c651225d492e2b484e091d70a8c484884b91d6212a924c20b0426073c06452478ed61da416084e2a48b026c064524389121bd2920c87311b323cc46c523f82ee073c012522b80ae48aa91ec0170b5d48ee2f8839786d60e5a91cc36b00c60e62412c82511bb233446e523784ae0c2291ac1750bfe16ba919c6b30ff548c647987fca45f1acc45b522da4362202915c36b072e023443888f10ff548a61e983b91c2d489e0e68230a44b118c53751558f4a4552911c5af0f5a1bbc29e52218be618ba90fc2f310ae2414428521d82d646240c448f786620d4a3f7c8f70fde227c2b948e991f61dfc3f8c7f111d10dfe1b4837e903f207c90dc8f110e148660b581848f6f1e943db521780ce024290ac3690b6e0f141bf52138d5e0734184521183e20c22907c5b70792187a906c7250f8503462b5834d0fb90336066800b01a1482e8fa8572a41315341c18444a40f1eac2b387650fb54816316846f0dc9480e1a087ab0e921f6a900c331239547fe390870f0b5d47f63d387330f9947ee18b865b0f7547e618885430ab647de2ba91f586ae47ce45288a710bd1f163d583410ac61f6c2fd831f0a961f1431d91e4a3e3158c8f451ef839a08f411b51ed8f52153c38b87c6a3d715143289154a3d31eac1a087dca3cf154c3e251e58f521f0c3e286eb0b9e16ba8f1c2410db9025e0b9803f0bae0a0c0cb4095812e002404a47e580ce02523f1c0070fca1f8a8f0c6410825136600d809f0262136429e43ab80ea0eaa8efc7ab0e921f6c29886f4a3bb15d43e991dba2a2227240cc8eb10310eae1b984df0c020eaa8ecc34b0fbd475e2dc8184a3ab05d415a81b4894f1b641f18634892f125c253853ca3a705d42fc81b2a3a3097c18451cf8a9a11228e6c2570589472e1888356a39323c445b51c782ce0c9c12647df8f561f7a1d2c37307494716243853c919323c446447e98fd2237a8e1c4d70a79470641088b8a37f17640268390a37b226c43651bb8db2092a410c8f310410e9626883e1074946e61f188298bee46ca3f6c0fd0611088e3f68828843b088c10e8308a36f02cc59e4893919a224a8dac373074946ce1b983a6a36317f43028232a3530dcc8d451af8ba61a1a3dac7a50f6946b631d86aaa3571eac0db85ff0c061f7a8d4c605074d469e30181b4a34b044c0868024a347169439451a1839a08da8cfc54d095d4676300919b86e60eaa8ccd18b0ae9465e1b98605075546560ba8605036d464e2a4846d0889200e24384b4816f02dc43488e11005231647088c4a3231ea43e2518f91e6219a8c6c6050369222e482888a907323e441c518ba2a6227a446c8a711194626436889b104d461e18d91749123219c47988908fb31eac3ec518590ce23cc45c514f8b22453c46051838dfa0c543dc51818c761a12467c8cf0d81211e42388eb11f518de0e682328c6b18d42c98636a2ff167c2d286aaa2fb164c2ca86aa920717ec3b548cf92062414467517b822e0e3c25b48d38d821fce3f988d2a2f30b34181823aa2ef05dc0bc8308a2eb073410751738f520ca434087c6a2e3184c36147f98ff22124151516f865e22aa8b6d15b06a5203e42f80ef0feb1fd4407516b84e245a642c884591f221128b3c37506ee14f28b2c27322bd458e37b84b0a2c3095c8afc1cd06420c228aec107027d456e8a98858a2b31fe444584c89157094415146b391e220aa358c6b10b3a1aca430c3530fef1fdc43047e18fc222ac2c8484191aa210241fc905107d455e24384b0a2ab1b043dd88d122a723e447b5151920a240a8a7c8f1115545361ab835b9206241442b435986b60b841ac4579881e110a2bbc5790a3615da8a5c32f06b1) (ReplayFast.packedGroup 6 0x171490c918925e94e2e2fc85cd271321b40d9819722c206529c3c5d9032d4e1617f820ea7070fec04a53818db218c29bfc5d903294df60fd8194874f01ac1d3537b807e06429bcc06b10514dde01f808ea6eb0f9404853738452026a9b8c03925e911362f281bd0341111e223852d0899475e11791d6a6df0d14163449f8bc622dc90d8396892b127c24a52e980c24ba29b6c1f70c7e4d7a440c33b06cd1616019841d0b09204e2b98813113d161623488831102463c90d8584a6d7095c145536982ce4d9e0a38290960313cc580536584be16fa0eac1d50b5d1d1e25f8746a6c722e430c53618c864d7e04e81d6a6bb461430c4def89fe37ba8fdc5fb23f537be2798deea6b717cc2e386c70c5d4d662e3862ea6af21cc9aad18f06f54d4e20d9214a41b00cc906535190ca4d3e90d923aa69b1b3c910534b840249aa9a4c5650b054d1e10a81d9048d4d161a38308a687458416e5341a2fe1dca99fc54b0f7d4cf62e88682a67716cc35f8618a67317f48cd53378a8e12ba99ac10f0209491e019924688d70bd416640db88d6036a999c041110f172c1c8480b8bea1e2c319446b88d6202c443533180824cbe0358090a65b00dc274532b84b2041296cc5f50f0a4b62946d28d07314ca629b8444a64f22144345325916e1862991c06b2369469e03591a6a64315ac0ae53158822029a8bcc34322f116161bf8585072d1e3e3c784b4a5fb4a242db803725d722e48c792f4a52b178c1cb52898b6e187293dd23b24cb4a2492f5247883a4852906c41d06f947f61c884b4a3f745fc3b451eb844e475e2ff81b2a35718141d451a78bee0ea23dec5cf0f79136600984d8a307180c923517b8bf64bf2482c7a523d523e6021931491e317a494a48e3862e4992470c175235523563d7853c919b0dc48d348b580ca023a459c3bd25d522c61b8927a8fff0dac3ff48af82d6475a453c7a523f522963d4920c8f8b1f148f8489b8abe47f244cc54d22f5060e0b58182831305ac0c4418782d6061a1bdc36906f50df61b4837c834b05b40d2439986d60e620d0c16d03411f3e3d387ce8fa31e9c3e847cd8f4e1f32431c7a523051ee63d287b88f771e943dd47d38f4e1f4a1c0c3c9070120464318810902b229c40a4855914e229240ec8a710391fae42a87ea90172154405480590aa2012003c89b000d21d644d887490fb235443e487991aa21e241bc8d5106d203646a880c902723e440942f391f20bca3f3c8f90fcd21ee47c887a8a4f241429340f9920a03e2424c9051091225e46688e2910b2384442448591e212122c8c8b50b2122564598590911322c42c84853915e1642293c8950a4d205644c85269027225c293448591121212179c85305e503e640980f88fcf205407c40078fce001a3f5c7eb000d4c7e2d28684a63b17f41d152d780ba4b5a94cc067258d497e0319298852b0dcc14a524382e6497a2dfc7ad248500c62df8030a477018c91d51e186ea47828f3c7a923cd0e9603a83a4a3ab01cc8ea46f58f5a1bd20ebc17703ad1f5e3d587d68fb71eac3ed47dd8f561f720d9c175036506c60ba81b088270dd4209419982e606620cbc173032d064e0b98192832b05cc0ca41af82ea06ba323c7af0c8d1f0e3d487c28f831ea43e047bf8f521efa1d4c3730751098e0bc8262832305cc0c847c78f521f1a1c8c37107210b0603982c0a5c31804970529780e64a5a95dc06f2575481e1a3920681a31eac068519580ee46528dfc371237d45ce2a99172a34f10dc1c843958bc60dac94083948427121c27041a38bca05b48d381a2841b083417c8212a6370f7c8d953198d72186298bc06b23650e0601b8380a62b051c08c801b018d4c4e03593118bfa46ca987c63b0d054726034808e9057178c41591c924c14ae62e892b8a61b0b7c985c24b22be0932984c067011d4a86125824d22c30d0c8b0487180d24aa241ac855106920ae0b6836b105621c40d192a107314c1e2088448a60b0aa41845303811e002c070522fa45e1872980c04107ea485a97fc131001a023a8ecc56723b14bf61b886eb24f61a9c3b951a7a45e187a160c1750582469a97dd27f0c394be60ba82b70c0606c20dac175036a06cc154821ca55305d49544cd58c0233521c0c3690b6e0e02974c36b25d112a630182b724e112662548498a5ef0c8c0b352f586d20e02979c16d03454bc615a82dca52b05b496b821725294bbe2fd92a4a5db038c04641b780e605d416081b6a5d716d43be9260a31b05d48c652e9897a0e628c6c2b523194b9e038919aa553180c95452e58c7a14f2971c1f70611465e03b9196900315a42754185830a200295bc4db256d125624a853ca5c30dcc03a84df075147762a684b091e715748ee48c391e6230a96fc5c10e09232e47088caa5bb01040484851920a214417952db86ca093296cc6eb0ed14b5e2f48396a5ab169435752d3807a02421d3c3730bee0fac1d348e582ea463225bc74711ca20d2259c4b30a5612da968c31b04114b3e01e808ea59b165435752cb8a6e14cc27052c9860608c2963c03b011d4b1601d8090a55f0fdc95752c3857204c295cc371008e4ae2960c2b905b94afe16f82dd068a09fe13f827506114af631c865ea57708948e95289a51221d295cc43f072110f621e842f0a794ade26a853ca56b134c09852b38e9216ba908c3dd0c61)) (q (ReplayFast.packedGroup 6 0x80e02282028fff0dcc66a406180c21ffaa7cc27b29f14dfe026937ea8df155ca37533387ee4cca8d5c0772355490e0269242aa2f150422b8574aa2b044c0a754bd84ae0454a5e53fb8abe4feaa89c55f06661ccca308358aa2315242388582aa1f0c3c1a8550d8aba15caa85c1150e3e12c2a84c52f029d541e35280d0853745443e987cf0a4a0a6c428550589e615daa81c57323b61f429f2c56b27c9540628e851b06661ccca1687d0a9ff47cc2ba54fd8e321f02a7dc68123cd4ace3a792b2a6430d342b580d10fb61a8495952eb869a4c8221dc03f299910b6216843b0a790a9e01792ea854b0a9c17482a48d3318e434c54f981fa4f42226c05508994d762db929d0efa4d72962c3e5258953de8c793d6a63316cc98c537987ee4de2a7ac5f50f1218caa79c63b0bfa1aaaa78c5e10eee187aa77c26b030d53b603192faa9d7463ca7054e9801246caa73c383081548be91781a0a9cb10d434151898b8a00e48c448f180c623c291ec019247946261bf91892431538e34180c30d0953862db837ea9670f64a5954dd87b25372a6fd1990f75537621a91be840f011410354db80925332a6cc04d2999535e46e8704a9ab1b2ca6a52df8fd24b7aa6ac5ff044e4a92a5fc6d50bf252fa103c5d3040e0652a69c5f5255d534636a85c72755533e2fd86aea99b07f4a2553c98bae4f22a65c3b5072d4e9e36c93a6a99306e404654c7a792065c14084b0a98b16cc0de861ca9871e4c28c53a380ee4e8a41dc83b10b9530610b8a9aa75f0eec9d754bf8b8e18c2a55c5d100820fc4a5552a38c764a8a8d1d1a30d0952f6168828ea977012c34654b980ae0e62a5bc63b246952d61b88373080d52ce2e894aaa96317843bd861ea95f062c10454ad8ba20fb4a55c435072152a638b87c2a94f085c65254a58b3a1a2aa51c3f30f2a18ca90ed21d06fd219e1bf8867011922962a7832511494e2630280772711528608a82d6a93f199433885aea93b17442e784aca937150ca1054998ad21d6409784e48e130cac2ab946f23221c24a43484b86aa212c42d54978f5e5256320853ca927045c38f84b2a923049c0968024a91f11bc33a8553090e141c1c1947b095a15e48ff548d890e13aaa45c4870a0e12baa44c1d3046d521e33786630b5d521638887230b5d520e2ae93f723b615caa40c08501e5359e2ad855d1acd51fe20584030bee466a9fbc33727ed51f62bb80ef10232044454547b8c460e6c20042e38182053a0f5c5370a6613920f3c1eb05c6079aa3cc47d088d51de8818f83076a445aa3ac3af078e3d7aa39c5510e2e51baa38c63d082551be19587c2a87b4f3c29e543b8aae50ea82fc30f2879412679c905f037a4122a36c34b28d71d4411cc5670fb508d611c82ff0469229e2a0940b114d51a633a8442a8cb1a94a325467804a16a4209546586961f72a31c35328c30d6c3e84219907e0862a2fc17b03c5517630181b0a8b7150c43154598392238aa2bc48f0209515618f9190a8a701bc0d754518a760c22a27c613216951362b391e8a897174c0ca54498a8a1eeaa23c6f127d1511682990b92887174c0c954418ea61f6aa1fc5d70ba61f1a9fbc55d27ed50f60e481e8a8770cac8c854398a8a229aa1bc7190f854aae2e792aaa86b069c92a54338ce6199c2d754318666504e2af9412a85f0ccc3e8542d911a1322a15c85511d950a634987d2a84f095c14754258a661122a11d16d0f7150861a9941fa2b61eea423c315108e1ee2a0ec5d50721506e2ff81b0a83345443e9541784ba50562458104a0d706e483548ef8fee23baa09c7330fa150462e981968d8b184c362540f890e138aa06c19d0541213634988ce90832104426540b91fe21542b748cf919e1f4a9a0c5fb268150262788576a80f18041d14847908e09c2a02c90722a6218aa01c2930606082aa00c48709594b5617f820aa5174a2c2fd92d4a7ff196c5d653fd892614f29fdc7450fa14fe619b93f78e6a1f429fad17d0be618c247dc7f111f52236446890aa7e7180498b53f18bae064a47ec4130a7921f647e887d08494f9e02493e6a7df01240c853ed8b9a064a9f5c0752369469e1f591a6a423172c90853e981fa098a9f3c0ff02314f961a687daa7b3116c9ec53e38ac61f6a9f0c07126214f7e2ec83ed1199475e03791d6a7bb167c96a53db808a06529ecd35106fd4ee602493b8a7af17149b853d58012065a9e9c30927a31bb413153898bb201349c442898092175c1448196a79f027c8f053cd90b20d529e5c64303ad4bb6014805325d94f261418196a78f109c29e53c58b020d940b353c3842e11329e0c3d911994efe1408118a5f7177c35e92faa77b172c1f788cd808e23329d2c5cb27494eee0a3925ca77317349dbc281032d4ed603a8828a76717141bf41f98bee07e29d7c5e9275d4ec636c83ef0c614ebe01480e924554eb62078646a75717dc318523384ae0b1a2f5c5eb00aa039c10b808d246606829d4c6d904994e9e3ca83f90c6907e61f18294836b07e40da8593032e065413981ed043a0c2415781ae83f307e413e8190a74b0f741c853a38c0a06ca9d0c1ed0611080e13e8202a73f12e42c08518a5f74bec1cb539d86fe461430e539b8bae065a9ccc25706860b1a9cbc59323654e5601f8092a7270c848ba53918b9a06529c7c03f2611080e1018190a71b) (q (ReplayFast.packedGroup 6 0x19943d586a10ad60d349f28167064615548bb91670b5e096c37783092b4a14f25c4d5070c920c441ac88591072454c3dd853f0a8a329c62d8b89022a417c19195af8152053aad6c207052556ae37b8292aaa71d8caa955a9890213223fac7f510bd569e1199595046d54866ec8ced1eb2060ca90950704895696207841103ad568e1c18404ab43074c11d559f808e102a0ead17703aa0c22acdc24f06060a840cd823aaa4337646768f590306566ca90559d808a4e42a90d59d2a420b72ac9c04524b95486188958906a2216441c8857109218b490286e527ca113c3958bfb2b26034c975811b1a4e0a8c15282f1033a30a4a908ca6ab130cc4ac45593ab260d42acec2d12ac1566e6ec8ced2a0e3d62accc071080d565e03792a8ab2b01bc436559390ba203404280f0ab232eec4718beea5834dfc14941839ab24b040c1558d8d960342ac5c53f0f7556261978c90a5834b040685547803e0382960d54727ca562496092eaab130d349f286a10d4a19ccac5558784b60c22aa3c6a10d921b1c19087ab069a4f948bb87490f1a50cc8b2c37106e610020c1c18322ca551a2edc3890e4e176aabec5970b261dba8b2c0d122ca1b3c35086d106421eac2b5834d27ca4e84960815d249e55f403882dd080a0e24ac45547a2ca060caa395870c52188cac6558f861245dc0e885aeab1b15ac1a687df25820574ac5c2dd2b130c843d582570eba0c240e781d1247a0382ac3c6df089e45941ac885d101a15ac1a687df05ba0d342b583210f56095c15c875d0ec60c240ae81cf03a2034c07080ef247a02a4ac2c18d0419560e0428c10aabf459c91f5547a2ca1a8434e87ab0ad60d349f295470c52559c96081cf02ba038491e875d05b9551e372844f22ca4f941a6856b2abe0b741ac90b5057221740ae880d01a62fec0de80f0a2cb0c843d5834b047e07348b2820a83070eb4316835910ba20340c180d10c5a551c19087ab0da20d349f293a10f1a560497583ab081210040209308ab03493cabe80710811060eaa3877506421adc3d586e50dba42e4aaf90b5089e1a742f285b3069a18648bb88b91042060c0de81bb1eb603c482980d3031655fe98492ea830707644ba818326420634829557d80ca493a9d0c32104e64e82abdc01b02613d667ac8d58aaf3102c200806b233555de03481aeaad300ec984808f25df01949754f599eb255a49779560a68703947d852efa6864f9497780d0aae30c8432487bb0a8a14fc08a9571029d55d63d5834b2ae2059cab9c321029e09d48af5571815255c4ab980c502cd55ce5f79253290155c66da80c5174955a6324831106b221648a987b70dee55a4344953902cd55a6324831106b221648a987bb0a8a14fc3d583212ad2092caaf856b069a4f94068916722ee1e2c31d90b52566174c33f905303762fbaab4c3210c920c441ac885922a61eec29f87ab069607348af827304ea374cab48201029e059aab4c20902ce031423d925321513d667ac9568aadf0e0c2215569aad25586ab087ab05ba059c12b8347064615ac9f280d106124b04321815d2adb02840eb556186961eac16e816704ae0c8c2b593e501a20c249609560aad34d0cab4556ba7ca533c068553d8a9a54f2ab4c3210f560b7412b834727ca0344184876303a21aba9a1c7ab2685559e190820b2aaf09cc1844f59aaae3d62ab2c56b0fad3d66188824d06b221648a98dd302ce3d649f287872a713d66a248c5b17de194c04287bb1eb22e2429f926b0646558e08a814eaac308b40ae555785a20c441ac885910ba454c40695570496556c0b383210aaa03140a782810419557e83692f927c9556e1ac885d106e203442b883f0642556c6da8bef1a36329c042832f033a070c0e0817b041a082c05481c701e61af410d555b86b2217441b885922a60c84188854528921ee46078d3519762e9437b8085033a07040bd820d04160c0c0a38292aaaf1eac1a5955b2ab2555c0b3555d8d5216baaacc1cd06960c843d58db517de02149299558aab751246e95557839a0c840629556aab303cc0549557a2be09cc1085555aa521eeaaa9c75d0b5d554623d924caa43196ca90554f816603baaa6c1d1275954ce28a9532a2db0cbc8b6554b864e031410755498ea64f92aa3c6a5047e1b72471c3112872238c48082eb10c155161a28308aa87046c0a05541869208ea9bec04526f954fe29b8442aa7b059ca9dc321022a03140a754498ca25122a9cc515022a54caa9bc0d301ba037c0758025015204440a75535838205ec148828d020e093c0a182a109da1cac3ce5533870612caa98c323297954be2d7875703520b12a96c279042154ae8b0824aaa532404a93c7f706b154961068211039a092aa91c08502811d5e3a687570b5d548605981e8a6df095c9b7551f864208fc0c681cd041554760599480aa371a7c35185aea7b311849ec5519875e127a2c2c3af0b0923ce3d388f2a6bb0f549ae54ed877253b2a62c5e52989526e188949aa8cf0dd4a3352fb87724beaa5ec71f297950a619c9428aa171544a8553198bbe4c62a78c5b529e153be2e194eea997015ca6554a38b96528a9d8c5cb27614f0e02a93c2a71b00e49c64145806e4bd207cc14501f112161b784848fcf05143f353fb866e4feaa7ec32529f94b1603592c4a76700e49d952118bee484266ac3cb2539) (ReplayFast.packedGroup 6 0x216442e9153101a20dc5fd80850e3e08fc0e683492c1205ec0c595af03823d340cd808f01be08c2b04c23f039a0c84104820b015203143248673022a03ac3dd829301a6151412d8231046e27c4a5b55af86920734190817b050209cc0e0915f033614bc7088231029e037c9635563817e0822a5ec23f297a3a748b054bd85ba424a651c759025e0b1a0e5cdd702ce0c840e594bd19462fec0e5825702ce56bc04a834506420214ab155af84ae0c84042834522c6558e7138f5b25224fe62a89562a2c73754a898dc9025e15a42a88115090e141ca4583df09c5328e5fd81cb04ca052404a8ca305a2582a651c35910b2454c1328149012a2fec0e58167010a328c8b192071bb1458e28c8dd50a023e3a651c25706220c846ca87ab068e0c242a8953b022a053c6bd81f30a8a477c14941cb8622059c190958906a2215c42e885b22a220fc424880d106e2064b04916305ba2fec04281cb012a58646488ca327f632d49fc8143020e56ccad753f989da4fe2b0cc0851a4e4fec0ce8dc91e961424b0941cb810a072c64893fb196a585e28793f88397072c69342558a8a107c3dd41cb875a1dd435b819d038607040b585b903962814b0b87cf281a1a5c12a9324ac2f1cf43a193258fc24c920e5c1cb0d2a086ab0ac009035d4fe6243950aa2c75824ac4831106a2216c40c885d106e215c424816717f602148b193f92a6b02547b553f9995618b404283210e3e349c0ce9534a2c75624188835110b2454c42b91511ed60254abb90772c2a324465e93fb27f232d428d87b90aa20454243850722c558560ce8d26ac2751748ca81af00e6139ab04c26502920254ac4831106a2215cb04960f05ba2fec6ec8085069a15ac3ee87db0d421cac3c5878d0ea23d5c7aa83a32c263d441de8ca2ac1f02547a68be1810a021c5f0560984ca052404a960917f60214b0756139092349c6e49611833a048c152560f9bb21eac1a688e101a24e847a586cf2c1b3cf40dd8f94ac1309940a480952c12582e0428f6aac132f84b03c0871ed557e612b95df22c21eb4afc5605807a0a2a412c8250e09579eaf38d38ac070c0c149560186221ee2affc7650fbd57f638c946eabf73ec40718fdeabf3095c8b083430f5e54ba8bdd17b03c557de0718f6aa79b02a4059814f0aaa36e2990c0d10d3a4c8282fd05f061e20e49e655f5861205ec0e381e2abe71cac3ef55f1a2ce4792af7c34b0d5208cc301956491c30d342b5941b11c25592af6c2ff042157ae3d587a91bfd57a633a91e6abcf304c0ce8cbeab5f329c22a85512b5e03caaf2c52b0a6e112aa90c1792a41578e607944917dd50962949424ab6b56d40ae55e18f5e074418455df8642063438e828c85370a6c10d55dd8fea03c2ad9c0c52b65576639593e4abaf0f0486c55cd84b2457aadfc0df2b7d56060a48d58aa8f04441715367a53205728bdc17b051505266ec8ced030645ecae695d7029257628efc6f70f713d6608a8383291505260a481671eb20344350834d0f560c8418481d122ee15ac9f293670dd61c9c8ef536786420a340f69092a3bf16bc2a891669eb30344350869d04b60c0c1a687ab064245dc9f2876f23be57747ac51df86061a8434e825b069a1eac19091770ad6053405f80b9287a459ca4884cb0b5e50cc9758629031a082c368958082930d343d5832122ee15ac8ef80d102ce1a74350936702921c7499080232a8d4d9e1a691df0f560c848bb830304b2551c38e818d26ce5772aa3d3e50ea20344350869d069a15ac91e954702620572aeec3210ce60634108554781a21a8434e9321247a551aa1ec14d018a50f2aedc0730365086619892010392086442b55d781a2575caecc2452125575e2b586a10d3a0d1c12b83110f560c848bb816727ca1d740a486f72a520d1c3d5832122ee15ac34e87b90f6e14fc32491672aa6176e314818d0bb5566e0858111004954de19182592a6e566aaeac6f70efd574e2a6956eaba30e0c22355cfa6fe12ca928c32324a157368bd95071bb1572e190830304f208220a4c321051a0a3c0c6814922ce16baae4c11502cd23860db88e100de4baa966c593259945ee0c1917b2b89571e091813eab8b092c84955c3833a41920eac30305f20752ae0c30305f20a32adfc0dd004956f612d86f4a2f73764676818322f54b7e96f932cab770a341478049032956e61978356a2f745ec1269092ab6f36d44718c70a3bf096c38691deab6b034c078517ba2f603428ecc75123b1548612c8024a2f745ec1a587ab2b6a19fca9055b58d4e1aa41a587ab140e4a3aa90c16726d307341908555018a457c1088279029d45ee353834b2a4208a48bd868303fa173c2e885c702ce0a4423d81110ad64f940ae83ab261210128bdca07039a0c848bd95b5031a17249b48210ab6b1a9c354834b0f564a3a8bdd521045211ec8bd55b18e3a1e62947c32122be45dc12d85aea2f70d2c2b593e502ba059c1a587ab22be096412d83ab064245dc8b086a70d520734ad88599031a08449479299017e02e41488405292245eaad8d23d0b5e04c41b884d30801548635386a9039a0c841a587ab2a421a0c2e7818d05224a3c1045521839a0c841058173031a457c12d8f59940e16ba0c1c1831ab12e262a683832a7e12b20c1cdd919da3d640c195212a0e2e24ad880d0ab6715540a755b18ce2)))) (q (q (ReplayFast.packedGroup 6 0x14f2b3dc2570ea656bc18487df0bfe190c4174ca3868a328ab3bc123285927c68b3855513e1583e38f85512cf5498e92893db05153ab6a1c92632ced05265ca83231d5a1eac0a4855728760d3406891770c7657c2a20c34728810526b3f96831d5a1f240e582651bae0524122960ea4a30a2c2eb828ea2f711546c14ead914a37645ca8cab22f6072c6329683061e072419c87a72cde215c928824f1d5a2142b41d67f1ab15a0603a8130a2f737646eb81cb172a59fc6558c650dee072418b83390f4e0c8c6ac966f10ae216441c91530f721484428824f27f20c8c054814722f5551612b9544acff057c5ca567d8166587c075567b822a59a2b3cc28d0ba656eab3bc0b30cb6079ab3ac085182559cead28308ace3154c33a87c6acdf0ccc1ab566d810a050ab35c1c903c559a62849156accf011c92e56658ad20572163c753058d598e36787a0acc3106c9d9565f8a9a110ab2ec569025e0572b2dc6010ed559660e58c64acaf180c3b55655a2a61edab29c34106cd594629c852f095d234e4698358ac9f15ac8b3506b8cee50ea828c6030f3132ee963803b1975410e37492de9e673ccc828906b1ead3cce79981bd037e410aaafc15502560494aaf564d8c461b7a45dc8c51175592e0d5823aac9301940348230abe31ea49f280d10ad617ecaf848d391a62172b23c0e31e994b5696a8366a5c71ea4190855728de50ec142827725c6053ab22cf5b20da06e482955fb864209ccafd4f339e6606ec79f5643867a08f41b355638642062cab156418b42169c35541cb914a072ab1fc5ff0d5958f619087230cfa1f02b1dc5f90c5d58e600981aeac6f19dc36e56358d2643caaf1c6f7050a58d43bf41cbabc60cfc0e55575891a1d2c38695bc9a6b14d40ae4771858255920e5c1cb1ab21dc469a8bfb047a073404295749a6f18ecab34d319a6e1ccc6985605810a3d82a84c1331ffd4be61d98f789a6b1dc40e6823d0462037c69a92efac322fea69ac3211a69419e12b82c28ee3072ca8496050ee2356480ac2cf035e01cca2992f9274605742b4901f213e42fc2618dc89feb021c28081408ee3072c3b88d58997b024401d93f8904f019c9774771ac0a542441382cf05aa349c5fd80851fba3d6c65e806700ca05749758569198232d43b687350ee13f76042819d2c6e019c032901502ba048c2b48dc896df3d6c592cffb0266407a413d6052a120b3c0af8fdd164a2dbc0ec8265010a2d3c0ce963720864b3c04a808f1fea0eb4013804120ce17140c48827237a0512b1bc19d1e7d58d609b8f21826a3c82a0ac6cd08053f76190818b04e60a040478fdd2c3225d474e8309282a48fa7eec1511fb957ee0fa83089fbb3a7418481f31f3f57ec7ad4f139e263e7c0748fdcac673c4c78280e51ea558c60428f4cac1b0c0c1044f4bac1a3d2ab17c257059a4a649fc5509ac0a0d94af153a186424e840fd82812a1158ae406881aac2f0c2429d80a6ac0b58ac12b960517f6585cb05562d8c0601bc0d9562bac0a55dcb058bfa8fb318bc91085f50fb158762fa876aabe71a3caf95605abc6587412b82c32c0a057cb058b24ac530ce4a09561dac3a32aab13c2790611589628390e6ac3b2fec693961b833a41dab02c32100ce5814047561786424724b02c18b2c095826190818b02220a2aaf1c1cb1ab14c0e0329302ab8b06747a055af84ae1d4c162558b80ce04c2abac3211eb601a469acd35011d55ce03991eaaab70cf41b355598bf208caa9dc06700ca057297fc06725fd54de0d48232a95f08dc11885ff00d221b269ad2c7295d346e19f83669977004c0644299875a187a13ac849102d072e1a78dd719760ccc1888d1b06aa21648a981cb0532059c6e994492c3e0d2419082750a5e14d47139537029e04449848d3484eb0c841a4915f04ea56cc6d15537817e4da694c8d35916a057268dcd1b062232ec19981cb06ae216c40c885922a6215c8a8829902ce3abc8b08d352892587c1a48eaf1ed6025438f8da322be096c19091772b664da408392cf0cfe19b40a180190b5e13b431287a09a6b303c69a808527f63dac6f38df7ac2e025268dc31119760ccc0e5835710b2454c14c816706423abc8b0834922be45dc68d94490aa254ec6d14d1b86920c44199835710ba203442b884922a228b46078df71a6a021439a85510f9e1a3ca9b4cbb997609940a482990622072c0b3809506b2216442e9153101a374ca249609010a346c6dd8e27018a15541a495729a37512419087ab0696457c13a95b32ab255d4324958a997754a40b381cb04ca052404a83112c16582214dc0852bc50a66ae283112c36072c199835710b6206442c915310ae20fc3d28167049658741688cbb05320214aad8bbd1792071c349829a853332eca248e9b0f4a0c847ad957720da346cad995af020e071c09d88510532349a68dd5e3194e067468d4cbb981e32ec69a9623810a0674b10cf5b2aee41b2b0ed61b0396092cae2831106660d5c42c915302ce0b74b0e9609012a5862b0ed61d2c3f02145fd561da2c63d6aae2c1cb2b89586e0e5835910b2454c1328149012a092c18881672c1258660428f5aac13578cab8c5552a75556e0e5824b06b22174406885922a60c440b395af2ae2556aad7c3212b6603141408208aa3f0d248af54bd8ce6547a0e5cdd702ce072ca5e831106b2) (ReplayFast.packedGroup 6 0x1c2c2df55e39f6249a482955d18ca65112ad0c1bf211956467b592cf2005560e2e6820cab0311bcae85561ad3a14dc904555d8dee1e6a425c84b22dd556e38d870b1ad54e1e38d87a0a5ef1b3c06852c1807a04628b1c04d270d4056120955a96bf05245af4f59801a00540474dff8e3616ba6fec045273537a600e800f019134c61bb837109591c1e022804305151c0e3818d311a751c0e3818dfd0e7237b2381c7350e8a37a22c3c7070b0e1c0a6fdcfb71ec2038c7f04deb861e07926dccfab2c8e3f6a6b5c6a72ab9358e19296790f8d32f61478049051931be0ac91672b7d28de9298dd2946b004c00480ca94431db487b49f19f8257dc7f24975803e0044063488d864a1c943e04149914a0522386c38f022e467a26cc54d089614dc25a41cbad0e00fc1454183875a4eca0a4c1490396060c4f8825706861364b3f8167064625d4126870d2bd622346ff470d89b227c44ba82d11bf659fc6b68167039631d451a8a3302920d0ca8983591bd62174b2e812f2d462034069967d1b7113660a489f10686095c0c181cb2cfe25d40b3824d06461c3426c87ab111b15ac35283092aca087c15c815c8e1b0d0c15a8cbc89b31c34b3f89f102ce05241a182570306072c26c8d5906220d6442c8839144204bc637855106464fe408a888d01520a4c29c95f49443059c19181490686095c0e585511442057410f83090a722232510c531111923ee298815c89b31c34b3f89f112ea05241a188fb057204bc6b184d9146e28bca898a2089b3072cb3f870d13e225d447d812f18de0c5c37b814906860ae46b1835910b2454c3dc851b11c6059c2a8885722a204940aa815109b2376419987d30d1e08ec18381d322ce009465f8db72a2636b26b1c16706463cfc6b58d6f1ac658bc3998f9c91f725d414286f709b21c34b3f89f102ce0c8c0a4834304ae0994166872b1ab20c441ac885710b2216c8a891530fe21ee429f851b029e50bc96390151bfa578c79844d9acfe27c40b381490686095c0e580df02560574298852909b222361918115258212d226cc1cb030659fc38689f112ea05241a180df2cba31bc0b3832304ae04ac0ae85350612088418b82cd0e5614a40048013049a099437b828525b21bac0a787690196180403c80952b0211bc26c86db111a35ac324877f11f61eda69ac5a10bf656840124c6f989a31cc63b951318dd25d6b3f89f10396095cb4581668e1b59fc97b89f12cfe05241a182d104ae50d469a870d002225d4047960a9a6b003c8bb8973011e02147094cbd844a34d410e470d8292095c16894350686072c91881670e1a56ecb4a828f0216051cb4d49f19bae587c4f84c05873610224f8cd27030659fc0b381cb049a0524a838d5906b2215c8a8965911c6368c6ec8149197a2f8465f834906464fec60281552612389c8bb89f129223722602d3fb180932f665f83490646087c0ac9697116a389c1844c0594065a925f0c1d301764c52592c80d29011f260428c0e8307072c132909303060b3c16881670f9259d480a95831e7e0ccc1ac885722a2504c2a88be1010a56447ac8c048f93072c8498183059e0b44ab0909303060b3c0b38dd9059e3d6c6ac84d9812a0b448b141839bae32f40a4967f02ce424c13284d90f92541c0c1847d215203a40738fb11fbe051c0a88b24997b375cb3f96a70f92059c8498265030632f2b53cdd709b35a9cb3f81671d3a072c6328d5906b2238c42b91511bb2052469393fb0aa20d241919177140e3754b528da31b921cd40aa8cbf27f242fc26c9490ad4f587c6eb8d27212659fc0b381cb02920d241918e9d1eb645dcb53809506920c8c0a8815500ce4c2494c8fdf264e4b3c006803f1f620394181814f02620a4c854852b0a1e1e1c1f284e0ad4f407c0918c651ab2238cb52ca071b92368cb51c3490ad2057406f80dd197e5a5c012810b28ad5a862d2859d0edd5a7e28384872d3b0e0c8cf569b804a56fc0e99616a86b04aca1a56998b9e1a12b4bc259060a05e420a8cbf13e256fab4ac1112d27063c14850518c424142b48d14d0fa55a3e0bb817504655a362b387dea11f423c82681e11f555a2e19193f92d1304549315687851649440ca552f8ba61a12386c2570e3a1c34a9752318f5e48c2b19c4870a0e15341c184acabcf04ac0928024ab0f4c9c0398230aa8f0cf418c8366a79b1eb4ac353cb808601141485327846e08c42ff886ca5df0c94a1b51e78a9a471280ad67503062f82050c0a127953f7699384649e7f02145e94f13a58e00ec00980c69a7345dc69c4df7ac663c4c07180e71f5934e62ab943b2be218ec0684c918e4a51ba0a4c8a502912d3e2a991e70cd257c20a4cdd703962d3c0af81491922091469c92ef05a2057c132809522c6060a69cc15f1ab1209e4138090997f15541919546997b0c8c7ad88271979324664888e1069a072c5a7815f064609146fb8c75197e304caf38d39010a3f7479f92cf258e4f347d24df783962d3c0af8149048a32443e48265030602545f08f5a99232d3c0af8c9105ba0522648cbfb1922349a65ad2cf258e053a648c1cb169e057c64882452c4532466608c9919220d6442b915127f632d40e58bbd010a09146fb8f5a969f05240b382cf06ca2d3c80a8d272d0b06745fd501582920cfc80a906c911b35ac27c8d62898b22342625683891e)) (q (ReplayFast.packedGroup 6 0x4dfc25a567f8e0e0322b3ac5430a822e3ab2ac7130b7d2bbe2a1854115dd4ff627f84f309fa363a580c4ff1601127624e93fcab1f0c84ac75557a22a448c1e08f80a8070c84a01534585fa0bd4149507d80d64e5213ec27d2aad41763d582572689411e0a88104a08b43b482281bb037e3d02822cf35037a41127a2c5b729d93cde82e8f37037606fc7a24f379e6e06f4823505da0ba3e240dc907c97cb13fc27e8be4ac3f177c30e560386060be41495065a0ca42367a681bd2119578e2e685c92492083410580432c0557762b68166aba3173440555b78a8615046a955b390aa15d2a11c311284550368a994389f5f3ebc0f0904e99270cbc649501d866a50327fcd01d1eaa04cc7fc559190aa15daabdc4ff0f012a3e1878311151d5456aee8358a89f13cc27f8d649f733f8c7b180e31f7150ae3bf942b0aed5116009957a9bff1c2c6ff544386664fc68a6941294570d3451552ab8a9e5a6a5a7cb4f02b9494ea3792ab2875086e0e4821a9e7f4dfca219269088d3c6e2a791ff0f85379e37b87c29ba71bdcb6f4d6986120aa41184d398b8e173c3cc4c718bae1ca2637d0df1f8203a47b54b4f857a0c2205bc0b7172a2d3c0af814904d2552414d4bbb8aa212ba5d4c78d215d2e9e35f90a896bf0d343d5832b1a712d3e05b834d0ad603449f28b950f5659fc125824d039a08a4193830902ba052415e48d1869a5524a358130857b0af446847b78f6e3f92425c32f109528de00596968fb317343ec47158cfa1c543e04a2dab7e533a515c7ab22ee2d3a468c101119f1bc4131483382fa2f4a3e4c54f09590aae8a693fa83270c9cad940b79bb20524676819316be0c9cb3f8149016e1ea4a7d855728de50ec3e48215039a0d24184847b146e42a4100814f29f20aacb0f8f8685570aac86f437d837a41b214dc2d7212509a616f9092816f09a45af967f03261f2405b837d1e7e59d4199830d06ae21648a9829a86fb0d240e68215064e052423d92531dba3e1c18490df05ae0aae14b8095075a0b7c15582a9055a1dd4818907b2266017c2f781a5106220cc449887500c244641f49129097e140a05bd61f16be064c19395b3020e1f241a481cd2cfe052405b82d71d5e3dacac88309002a037c03496ab04c502de0c9967f16be1f242aa83272b6603141a481cd04d2233c713830904ba0c9c1a48e2722ee03147868555082a07645d28c6f1e3602640728f8708fa0eb41c18f77006602dc1be48cf86920254967812b01be01a40ae823b070614c429985590d1e112c2228649089e0fec46786c1095a0b8419988d10dee59546b647c9acfe2e9a134cb5f2cfe064c6b487c9174e0d645d2855110b6206442e880d10ae45441938a2b2b66053c054826894570d245168a2b020e043409d81432b7e046c0ae85590ad250bc25f8de6974f092c6e94ba58aa20c9c05f951496bf59fc0b347b79f82039486f4269946e03ca0eec1bb1f05076e2b4927c832705246768b5f069e09340a4819303b6077419595d120a62fec0be8c6483bb05241a7824d03b607745fd8c6502fa414c9f6944f174d0776134905327e251bc5d241db861a0ccc1ab8859069e09343d3814903b62ea20c9cb5f069e09340a4819303ba155c195946f2ba2414c3db8bbb21261e4485a81bb037e41b47ad806919691ede0be8bfa84d3303c0be8c7083bb0c34199835710b20d3c12687a70292076eadb8c651d36076c609817d20a65114af193f127de077485e8ffb04d20bca0edd1531d36194ca2287b704d65b747fd81db028e3ec2adbc34f049a05246078c711bf205f4adb9053117f4fc4a21926924864fbc26c419396be0d3c126814917f62ea4632817d20a6578c0c996a7117d2ea61a7824d17f605245d28c6502fa2ea25afc1492e02334c0af8b5eae0305245ca815f17a609346b48c4d02fa51143248653287635b2ae8d3f128861f025d4d5d117515bfe18f96b386765acab7ec31f29515bee10b906cadf30c341384dd38d62374c85d56f7861a0c3c61b56f582a208eab79c20104915bc618887baaddf106c6be56ed8e561e5ab75c48d0a795ba637b8796adcf1d2c3aa9432a447180491156e583920c4c179554b8cf2552ab71c045029d5b8628a8476adbf041c13856dd90720bcc13381e4a9f70ca4a7d56db86520c22b68c54d08965b4422456d98ba61a0ab6bc0a308255b3e1a687ab22ee5b3c8c856d58036005407056d380e2493ab58c7512d615b461c1847cad9f19acaf856cda4b212c2b65c54d0a7a10bc25a55c789f2571a376c6ed0e515b260998f4cad8f010c08c46f38de6123c13156c5820e09b2137c25104dd5a461999690ad873d6c7d880e9215109863d6826106115b0600d800d01915afe186966ead7b1ccc3bf56bb862a5122b5cc8bb0cbd5ade10781d10d695ad619f82db06cd5ace1698366a953153ca5456598cee59626e9ccab0d26374a475c12311d55ac6284927cad5f1a4c85d4d3b865e0ccc69d480f901e0d62b56c42d09595a9e2a996a6ad5745fc11d56a98dd61daab53c67b0e2a1efaaffc3472bfd5a962fb85aead47002c346569b8e2e1efab4bc00901c15a56069965d868a5972b3ec6f72cf3153c3e156598a9e5152b23c48b0912098a050c22d014123ae19b874511d64fea8d1c5cf23450aee15d8230ac5f082cafbc0452beb17340cb55eb84be) (q (ReplayFast.packedGroup 6 0x435411392d721e507be0dc85f11ed6469c86a40ff88fe1e243c2878b0c56173431385c70b9611d45828bb90b36166439587590ea60d1460c89d9212643d48778eaf20b21944329826b1afe315c8018c070a9a112c256804303de07fc125853101fe56fc5a749d98e561e143c585b10c5617342e385cb08fe1e2423a8b0517721d643a98c1906220ccc62389d913b60d4c86590f521de416442b86fb0ca2192c8a893b30f9e219434887e0988f1e243c2878b0c5617342e385cb08ea11fc5828bb90e561eca60ccce10f66336a5dccccd21ea43bc82c86510ca609ac6a18c472006301c2a684ad089603fc06296c6960b09942d88adfa19643bc82c86510ca600e490e489391261d643a98d909127343c3a88d168f670ccc2af94612e1111fe3c485cb08fe524c3c2878b0b9a0a4408a862b0c4e439c8658b7f07620f2c86a932f1ed511fe3c487850b96301c313862b08fe33743c585c721ce432c1e183b1079643bc86f90d517723dac9628ce70a9a112a23fc7890f0a1e2c31585cd0c4e171c2e58475255611fc6098be31a8e43d460390e7062a1cac86590ef0f662c1482c817f09d221ac4498adf1832344c3a98d9b0666157ca314adf8e561dd456f85031afb1574ad9942e98330cbc18a835310ae2124091916e98271e243c585cb0c56432c2fa90e718170ec41e58f6b262e43525dcc4211ed6437c86a92c51f8111fe2e586270c561e2c3c287891b323064045847f012a3d8a23fc4fd09ee37e46098df088eb1e243c590e70f1618ac2e584750f0a171c23f8bb91815303e23e912898175d945f7cae3010a54d2540c17d209911fe54084750b96189c315878b0f0a1e245f7847e960b113cb2f83c32ddd11fe23f90e695bf366c3a88d8c88ff11fc5368d8d09e6058c582447f890e12b42a3854d160a11fc5758adf09fa44a256fd60515bd301e29b852d09592bae6038adf08a22baa603c45f08b235f2582c0b716092fbe31580949503171c3c590ef0f1217d43c585950c4e303c3c2862b0b9a171c2e584751502302a56ec54d09592a0604a8add14da0254329960b15012b7604a8bb917de2b74603846308fa437a603d76715b52fbe603823d17de1abcb058a992c6a2b9256ec0b715b9303e60584750b9618ac3c58c0f012a2ee4328960b15ad4b5622e846315ad303e2e3878b21dd302e3c5878921cd11d60b18474980f0c6c96a4bef86360d048f88367047a1aba5dcc09514db3dac1e590ca88eb1e243c2878b0c56189c2e385cb08ea29b45f790e721de194c6038bb928f203142a684ad090e2c8c2778b1c97732edc277854d28022ee2603c0b714e12fbe3c487850f1618ac31385c70b9611d45368be3181e439c2779767180d29b65368c0b17c6303c27e8c0b17c62fbc60784512ed9302e6058bef97b62fbc27e8bf117b62fbc22e976d88fe44a2536ca6d17c62f6c605c65121dd29b604a8c0b14da021c7c784f718262fb2605cc0b221a5dbc328845308f24412605cc0b07960f0cbb686512edf13dc2a384ad090e301abb6c09508f23e12605c0951f1e302c0438a72981719442298479224911d63c285c72eca172c313862b0f161e245f3976d08ea302c53b8095010e3d8a605d76509ee302c609c547280111d6bb28be7182613f4bb28bf517ce306423a845321ad5db63c285c72eca172c3c4854d096612b429b844b028e2caabb5c0871f1d5da62a492870b055d9e2a69400aecb0c7c3e051578a8e14148ab52e5a93a1a0c3d792e491d7094447557298aba0c44b9451f5862247d4a86576391d25802a0fc3110ca6507ca87572f8e325cbabb0c6c10fe6228abafc67525555d7627f8576aeb35d641aa575b863e57a2b3bd67727f55d66ac8885eaeaf0d3caee57558bee0e8aba9c5770f8f47ccb37467b8cf61c843e35751861a0d529eac55b09e215ca8e9c06f23a5425e19c9502a12b425c1e683c1212906c60d881af0b264f52ad7c2d12b5d45ee22c917aac6f090cb1b55398e3e54e238ac3290e2953be01a94ee9057018c41554df8a86537aba7c3232b3654841494c87866e321aba6c75909c150662ae94190ae55cf6268973c992b0ccc198832f19295c1e1b981752e0d5d2e7b883c51f115d2618b87b8ae8f150c4ad57459ea606e483457438946597aba0c4a1051d5cfea1c8a7eae7b01d41d4573b8026002406357398c0a16ba581cb1116061ccc58a5737896212bc39380470721367627f84fd1b392b6e27e84f315b55cd616084e0a0f306fc0dc9078a12f425c1da909cae1b5c2cb8657338aba47dab86cf712e1a3e227a7cf571e9e0ecc7a857318a6e14b4258572f864a1f1aad9d5b312155066a0c889cae5b1574a17572b8aba5ca619991f6ae4f15dcb92d1f306b15c8e2ab87c6ae4310141b883850b5d5c7e799827d1d223844b8ec1bd1cd55c6e19988f2ae330c0c12b95a6ae2f003412c810f2d0d4fe619193f895c313f4570533589164cd2570c4ff15c15c560458140ae27021c0a0565584b65952b88c3cd220113ee60f84fb17d15c3e3b584eaae175c2c88483b522355c361d98f7aae170f041e690faae130c44b3757078c0a527ab82c5c90b9a0a32a7fc3590aba53fab81c7350e8a3592b80c33328455b7e8c587b8adbb0c94a4287c6aa071574a8156ab8aaa110a99ac25926695a6e2cd85a90d1552962c994a4ad2f) (ReplayFast.packedGroup 6 0x536c1d68e1d1c2a4dfc8b191bf000a183c2d985b50c16183470f8e230cf21c7c60b4005991a385462385fd1c4214d41b981730a5e1ebc29d85d9244638941d691bf082a458c132937f03b2536c70e96050b1a163c0028e19079e1af470d84a11c461ddc38288db118a197cad94005ac0a163c6468e15188e17f4710853506e605cc29787af0a7617649118e2528c6383c1d685dd22c609949bf94db1c3a0c1c17d87ab29ba23349ca820f1182231c4618fe50d66237445c80050c2e1c1470982831c45001600292f30c361cd44bd560582e6323470a85d928c6383c0b68c470bfa388429a83730a5e1ebc29d92231c4a17741d6804d29b63874b028e1929ba4e5470f88c50c72214c3748e232792384ab02c16d188e17748b18265079e386c2508e230eee1ba438288d70fc218e4ad9ce1f29b238429cacc470bfa38848df841526fe07642ec94db1c3a0c1c17d94dd119a083c70f8fe5257932361b987af060e14ec3d68535060214bc182817329ca0f34ad99463244616bc2fe939500ea01c40358e0d059a08ec7048e0f1c4a388414e821719194e56a7283cd075a4e5471355b3a9ca0f141e483cd075a4e5c83e8e18a72f175c2e985930b6e0da41808305052a4e5c028807500ee01ac7068e0f1c36387c7118e090bca4bb47108639042e565471293df058637f2acac16d0dd20a742c888350349539677894db82e6173490e52ed8f5e1eac2fe92ed29931b443554dfd8f5a1eac3008dfca92700bc9a954638f5e1eb41b99738a8c3150cb9454378c9a000c456540189465d029f4c7af0f523a4ca728e8ca7bf1eb43d5878d27514ec61d9932ca6531eb43d49328a75318042678768a7031df49074ccd988e33342da8e96a6f316dc9bc4ecb9d921ddc7654ccd9d1a0f4c666861ca6f30f3495352c5809a0c1c17d92c4a69f16cc2da8ef51dae5374764534b8f5a1ea4141879318e14d1e74c86e91d2d4ca61418c70a5db1ebc18383010f5617f49f082310d694b169ef94ad041d49963d687ab0ed21dac25c8297245d48e63998f02a45f49940ff521d8f5e1eb41b996a4a3eb01140fd90a69fbb1b5c7ee5189805200ac7154cd58eee33542508eaaa2bf10841bf50f39ce639bc73894dd1cf13f763d787a91fb93f963d787a90d6e1ae470f8fdd83fa54ba6fec4cf0ee537e61e083cd1d6137c62d986b90c35364676f83c11c35351e7668d439d7e0ed47134d139a26386c76183b51d65344e6898e15077e3ac2689c3b10796385a66dc4d127d533563bd8ea4999b1af47458c578bfa3a52623c7af0f5a05cc1b885d90b5d30662dd841b06f5304e7628eb5076a3872605c5b70b6a3aea5f7d66108363f725dcc5d522ad2c1616a901495bf115c32894de84f309e49f44a6d8bca187a4edc54d265212d24ecc28124d1224e2f2922e85770c0c15d4877aa1a21ae8f995b8900b0ccc3fdc54323e91fa634988f28f9f19e43704789862e194ca6f46e7864a152ca1b466186821f6a2c5c2831bf911fe190915f2bc21aba0a2c14508fe3dfa26dc4db280d11fe87f83cb223905160a28f8f076a44320a2c3b1077e3dda05ac19f0f1617d43c490e7028a02d423f8f6b26f243541db90df08ea424a23fc3ad077e4354970847e816b1e2c0a280b51ed60b061fb8094816b1e243c590e708fe05143c580b521aa0f7497040b58f160b0483b81450f1617d405a934f0ff502d605a8877247502d602b880502a23f9484993b121be039c05a8fc10b160afc82c458b805a53220f7c1fb26fd02d6073802925da02640dc905926fe53640ec90ef083e02d20a2c78b21261e2c3c490e7028a3dac0f7847f826e40aa15fc1fb2b3907be3c582bf21961e24873878521ea05147b58cd510ca486c0f7847f0756100a23fd2e121aa0b0491d9076857f067c2fa86d90c621e2c865878921ce1e1487a81451ed63354432921b03de067c3ba83e321aa0afc0ff9077026e0b0481542bf9ed6015c36c8cd510d6237443286b30b823abc2fa84b9097a40ac16090770be211fc82c858b0092065c0ca8265050e09e40f6870506121b9c15f834d0ee5162e7b585878272400a23fc1b9271a4d1c0d0414583de1e143c5878921ce432c87a819f0bea424c0a290df08eb0ff49c041458b8211d425c91a721aa12f481582c120ee11fc439918f06f613a40a2841b0072400c87794db20b111fe8d3923b21a911d62e083a721aa11d41bd8865243607fc83b82c100d240ac9678135200511d620a841b083a43bc9a58fc083ff17c491c41ef8f16432c3c490e70bea0eb460540ff8f121e2c87380ff0b961e2c536419f982603fe07f85c70c56067c9558be6833f1e2c2e690590f0a1e2c2e685cb01fe067c0bf817d01fe11d42e585c70c5616c43c587850eea43d486590ef21264bd4434886b118a2374380858b0cc2106c86f93a90e2a2fba0cfc5b10eea43d486590590072161c3f492f481ff11fc2e585c70b9a16c43c58adf0f121e143c5862b0b9a171c2e5847508fe2c145dc83110b621cac0cf80ff219643d4877905906660da437d86510c9605ac1a993b310ae21948a887e10d221f3a0cfd0cb21de41643288653231103fe07f847f0bea1e143c5862b0b9a171c2e585b12126432c87a90ef20b20da437d86510c9605ac9d9886524361f840ff9077033e07bc25c889283ff5654472945d1fca))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea42f192fd0d6e1a0c77b437b8006163451d837b083a2faa1bdca3b1cae0a2429c852f095a000c2c6800511b217046a3841b06f6463c45c8ef10bc61afc9444d479d5e288c14085d327de38ec0fd8e92982f3bd41038e3c8b8316dc2e08eec91b3012460b85cd11b2081c689d37d1d25305e2e680050f5e1eb43d5817308362f6c4b58bf70a2a141c2d78bf317da17d491c4c0b83f649aa51dc0031db925ee019915e9223081c71f48d99c765334717478f8836107472a82071c550a9e31691648007000c276897b000613b429785390959000e7578003054e3c0a380c7ad0f56180c15b876a854f3b9c9a5852f0a720a9c25a45b190e6463c60b42a78f1a1e3c00287ad0f56288c14093ef0b62164c2e982db0ed20adc25c9383054e3ad470e8ee91cee00bc0ff88731d22463c0fd837f084238e2153ce271d0206f493240619a261872001c78f07263abc46c80031a8e101a001c8d91d5e000c35b85ed0f1e0dac002934b07f63afc1538e1d1c4616dc3bb8619117222dc8c7921b276201847058e0d0e02288a153c0031d7e1e3c77885ed000a16dc153891091b33abc0018ee711b23afa488c6b7000a28ec30c48d992221e3c35b8d8d18164d2c2f6836b0a5e14e43808a2309691c062db80050b26174c8ea87011c463bd473e92a7230a5312380c5b70dd21ddc30c88b9231e23649bc92f506f61c04a1b8e1e9b1b3bc400285ed0b6e28ec30c88b9116e463c90d806126f202547064d478a5e14e404b84ac991b1ebc3d582272c7d302e01f83fb242d000e001878f1de23b9c77e8ebf14763a746058ef70f5645f42db8005191a4df471f842129c221948c7921b117201849308e651a8e3634ab98e809b1b06f49848e269a8f1ebc3d68011007e48d4689ce2719ab06f47404c8d804e00cc0ca81fb1c7d28ee51d88c898173f7474e40039222000c35c89e193c23a72001c0030b2624447738a3b0bda1e3c00288c91816186445c8eaf231e288c60bcf011d7e4ec472b4a2380924eda488c78f1de1000e5118003122228ee9a58eae922305cc3d687af0b5e00440cb878f1de21eac002836b0bda1e3c4648c0b1222099451d82811dee3f747278e8920863a5a488c6b9122228fc28789e294773a1c4f0cfdd1ded000e3c785d300063bdc35c8ef080071e3c2eb88c90ba616c42f6800500063ba430c88b72436018496b8e5f02a2391a001c78f0bae23242d885ed06d6001431c80031d6a3aec30c86e9117222dc456921b02da018496b8e6f1cb639148ea95db044a3a1a001c78f1446175c4648005000614242838d9691933bc434cc7771e01000e2eb85b114461e3c0028ef10c7217b41b587ab0c3222dc90d88c900c24b5c00187e10dd2398c724806d13c21cec6cd869918360fec10a8e23036606f473e49e19b1a52e41fd8e22800717b430c88b9231e000c51d89e129c2145c20a847a944717b4395878f07260dac00285350a723b7c75984e10b6e288c2e985d71dc23b9435c86390dd21ddc30c88b9116e22b490d816d1476018473a879d23aa3972511c5b7000a1ebc3d687ab02e616bc4888ee11fba3a3a488c6b90c7224445228a230e661cec992478f8f1e0fe4609c52f0a7212b44bdc2892ca1233675f929d1e011e3e74e86d90f1e11e232fcd8b0d263612002c3ad0cbe00148df897a8f1f163429d852f1fba0afc225458d8a7614bc22282070885001632f80051a8e1e3c2c693b90512197c00283ad188e128c2fa8c13086e23343cd86349827305c70b8ec107a23b0a3c7c58d0b9a0eb43c786350c6617cc46682072b3a07ec60993bd0dc1305e60b8e19076e386a60bc3bb077e3b3a609c65f12f700146a348cd8a7614bc466937f088a1b4c225478f8b1a197c002852f0a7225ec8b1878f1a2525ee17d852f060a14e438f84b10f2a0a3a466c3070a760bec297867908921b64107458d919a197c00283ad05f60c146098e1d1d8a4dfc8b191bf077e0eecab88d911da2163425084a3278a0a3a466c0050cbe305c1d691bf119a25ec6468e17077a160470d4c8d87820f542c08ec2982f37e470b83b31c2925ee002865f119a0bec1828c171c2e0ef41d98e1b12f6385260bc0050cbe233417d8305079a0f041ea8eb11d8625ee9bf91630b1a55c425084a302ce0d9414748cda45238641e08ec0918f163c8df465f875a02522c6d2c526fd00161d6858d20fa0012307d4db1d21163e29d852f29b207bc224458da9ca32341d683d307aa1634307858f0c2a06f432f91a91cdd197e1b983930f5e14ec29a852f02e601349bf85d922c6311c8df81d928c6488c13285fd082a43cc7368e7f1cf64f2495e8e7d118e1ba4a6b460f8eea182c307877719aa4ca4780460f8a6a0dcc0b9852f0f5e14ec2ec92231e05182e3ba87ad0f563acc30593a91d79182e3ba87771d3e4ca475d458f86e60e4c3d7853b0a6a14bc0b98ebf26fe17648b18c47237e0764a31922304ca17742fe84150b1e182c76a8ee31df6128477c86e90e0a235c3599273074a3982305cc470bba1764305861b1be21adc9f494d91ded182e8df841526fe076445c88b711861acc305860d8c721ae432f460b8c163b4ca6c8e8c8c1714d41b981730a5e1ebc29d85d9244653748a48ee124e60e9472f458fa1e639ec31c86b92d7237c22c6cc8d07263afc8b1934f050612847524005991a) (ReplayFast.packedGroup 6 0x39e42f2805514da4bcc14b87351bfa452246cc5b700ba16c4002817328c6175c77a94f122924f7c753405d8b62000c04d844f0b1a001432581bd0e7a3a9c73c805d27be01dc8f58ef522923bcc2f087770d7a18623c7c5b129b6000c04d844f0b1a00145ed864b0e7a3ba40de91a91cf1192e2d894db000605cc7488e93037a174ca318e6a86d31aec95e400380060da4a6d8ecc86d316c404d844f0b1a0da43258e1f0e7a3842019c0330f1d192e3258c128e7f0dcc04d844f0b1a1ebc3d681730ba61cf462b85ae8c9701ac01f864a8cbb3ba439e8e9086d322ec1b4464b87d2024a1b4c36906e6026c00287af0f5a05cc70e8e211c2a16cc2fe841b0b5e175c711864b0cba4cec9aa88b88cbb38742f285e11c1e389403b91eb25523a1a325c7770efa389470d93df1c250da604d80050c721aec45d8e1d1c2a16cc2ef841b1c22192c703924710ca21a48c788c5110a22e432e933b0e7e38241b48e0f044a4e8a1b4ce1506d205b43f08e130df20174711473f8d761cfa325c09b1c2a106c347844f0b1a0014183830126fa47d42c985d71c12388c3258d791c3623648cd80771c1e08eca5348d9899e143c71287771b4d22ee03593768c97244460c45bda63222ec306409b8b62539476e809b00063b3446c8e26813716c404d8edd13c216cc2de864b1df923360de88cc8c971ebc3d585fd0d6a1aac22682150d6e192cb8e80051cd6233602a88928b7b026c76e8e871d5211363d787ab0bfa532204dcedd01363a1c76e89e117ea026c4b58e27089a463c4f085b3000a0bec1828e9f005e25eca708a3b1c6111362ef86b90b6600140b988b90c32531473694630bae3aac3be91a907c23a9204dcbf512d6177c4f086b90b6600142de88b9116e463c3598e9d00ba192c04d8e151c4625ec9968e07089a382a04dc05d231e27842d9800501364f0c7378e7d12f64cb47168e4d089b07ec4ec409b93c2463c02e8005119a16cc73e809b042a113202ec28900b9026e75d8e4912f601c404d8e3c919b463c37b88cc8b7b27842d980050c321dd4994837313c200143d7853b0a6a14bc0b9869918061df4781922327be1c0473a94c50b7a182a601ce231dfe53143808e7c8d331dd4994869897eb25ac2ef89e10d7216cc00180051d623a2c70b8ea117ea463c45c94c50c3239c43ba870126523b2a5fac00512f638d40fd858b24d23b24140932d1ca528ee20a81fb019a5a24934496b800623647664911a31e1df445c931891b300fc03593748c9714d429c860511ca01dc8c682b72366466c1f084e48b7b386c1f093968b63000c7664589a3524bb22c2c4e9230a4e021bdd32d1caa0a04753405da6965942019c5b7265a4b7c8c7858926c5000e51d87af0f5600cc00185f30d561b3c74e40039d7e017420e891100063afc02e841b1d25000e75f805d08361074001858d000a1cf47748e3b03f64df48fa92690bae391c75382810b62192a02ec0331d7e000c2c6805d06f63a444b38ee9191a39dc2de80050f5645f491d937d10e638e48c7897a86f7000c02e858d1b4a0174001858d12ce1afc77b40618f5e0c1c18087ab0d561ac42ff823080bb00cc75f80030b1a001402e8585040e1cf471c80611c52475c735837b037a1cb4708458580ba00cc75f837b0006163400287af0f561b9446c8ef100c216148fa8e2d037a1cb470345859c8238a40de8c0b1c1101862db93570c95017635b80030b0a1b9477887ab0f5e00cc46c8ebf00ba491c8c788b900c1236611385ff0d69018675f85b70bc60014725872d00c11616001858d0e7a3a7202ec05d01ca1612019cefd00063afc2c688d9006625ac4b38ee90d7a3694001858d1d7e0e4c46c8033000a25ac4b38ee90d7a3614202841d1c76302c74949678f5e1ea4b6c40338006163475f88d912ce3afc10380030b1a1cf40198051883a38ba019cebf0006163439e8e910b6e0e4c0028d79080a00cc1bf918f00a100ce2e98207006e00cc7158beb944638c2028c5e9000a21cc1cb805126ed259e001858d1d7e1b6c46cc7af0f5a05cc2e689670b5e27b420d841d11b1259e2e680050f5e1ea42fc89670d0625ac73c923b10e63a4c8c7937d241a38ea4b5c41b0d7636924b3c5cd000a1ebc3d681730d6e259c20d841d1222344c71d49679b4a35e44f686230b5d1cfe20f80e508d11cf63d787a90ba607f4345472d807e22d2325c05d2529170690d86b306d605b492f81ff0e7e1d143f08c210c9a2fda1bdcebf000616341b580050f5e1eb43d487ab02e60dec01b85c10b7a1cf42e68a3b08362f6c5fa896b12ce2fdc1bf85af10ca177431285f30bea188c5f98bf10d76192c77d872d0fc11cf61bd81070a5e14e439e85d709691cf62e085bd06f600dc001858d06d600143d787ad0f521eac0b98beb18063b4420d8bf512d6259c5fb837f17e2192c2d788650d7617743598eeb0fc248d42fd8e771dde1cf492f4c0397d61704001858d1476106c35f8bf097d71704324837b006e000c00286b71de22fac9be86e497d716f42f1861d1172463c9a9897b1c6d17061bd81070b82594246cc9111ded17061bd810700061634002852f0a7212d42eb85c1000a2fac46c8bff0a2a2f725f5c50717b9236646c8bf90f561ccc60148d98bae1ebc3d488d90d1607f474c87ab25b23a4246cc7ab1dd24b648a445c18f5e)) (q (ReplayFast.packedGroup 6 0xec41de8f72918f1c5c3e448c38632594a3e4c37106ee1f220a2c37106e60512460c3c91ef921ae188886b0aed1ff61b983772e991e3e1e692f88e7f02a4079473d875a1cb600c801101210bce1b9909f076a3d6a0b8c16f02e20bca37cc23f27251a6618c8b048cbb13fc2798a248c9727b422b8a0e8c3b1bdc25a460f89e62772305c03b2b3d17ae2fd86cb254917061fe86d90c690abe15793048b7b18ec31f82368b67164c2ce86868b6316e430e458f8c665054910458ba12a3d3a1fac3170ca6150c3dd409b895e5074258402b875e4d44b304005a712000e01580031d46001404d43f3829229c21bdc75509c10b2e25e8e6480070dec001916305960a0c1448e5107e6000c1f8809487e704e4709437b800a3b9a165c003000a3abc2ec8a230a5e00ce29c84b0800b000c8b182fb060a50040158edd000600cc3d783710f5a176491a8efd0006311c01986031e060014001916305060134a5683ed237e1054165937f03b21a647808ef70b6a16f2165c003188e00cc2fc802b26fe0dec9628ed0806700ac001937f00660b2c001916305060fcc1bd83f507da1634001916305060b2c1f9837b07ea3a041f9837b00060fb48b1830126fe4e8400281bd16390fd600194d90056311c2ee916304ca00143d487ab1dae39cc463858f1da63b642da86e907ea0f6c3bb8e191d8206f438285c111ad0fce00183f3274e231a1bdc00322c60c049bf93a100564f1476842cb8006311c2fa8ef100060b2ca6c8c470bf618041bd8e811dfa05b400183ed237e458c1418c470bba4dfc0ec80050b16000c1f680050f522f9c0de858d812a389a2c5c4151d9a3c0477b836b0b6a18e430688c111861f8445c86f926310dee0158edc8597000c015937f00674b14746402b800600ac01983f5012906461cd84e08067163401580030bb214bc29c803280c3018c374929324821c12019c09700c100ae01980030b1600ac0c894db0c1e536477441918322000a015c0030b1600cc01581919d8e5364745402b8b1a113c001802b118e0f6c04d402b82e6000c2ec94631cd6000c62391630b6205cc2ec94630c1206441bd858d0506162c019844f0bba001402a802b011a0b2c45e8ccc8b63000c01995b28b1b3a1c019800329b23a9a2c5c03300063a74a6c8e1f1d4e00cc00181ef29b238ec0748029089e231c62385dd000a026c1f98ee90b163bcc2ff8e79037a48aa2c5c00329b200cc22788c701360fcc77485150bb2288c72a804d2792162c0de81331cf2397c1b292f08b17015c01993af25f616d460b437b806603a474982071c5d00ae00185d900560dec1038e5514463a9a1bdc0030bb200a45f59188806700cc713800326fe192418382fb06f6083c29a83010e5a4d9a1bdc003089e00cc463837b07ea389a019c03306f73abc04dc0030bb201342978539298d018651184b08067113c0018c4700660fcc03085ff01360dec0f7858f0b1a162c66a8ef08b1b1afc778458b97e2107c71f437b8006311c03085ff00660f6c1f985dd22c600141bd86bf0b66064430e88b724363a2c91d8e6a86f7000c01983f31d21064603d830706025c7c743409b80661444001803307e61924227937f22c6026c0f786e481370c1c17d820f27f2090c0b34061800600cc1f98649089e01840f7858f03221b6c04d41918d7e1aec775409b9c7e107c6d24061800600cc1f9844f0c921b7c9bf830705f6083c1ed807b188e17748b1800506023a2c74a8e9106d6015c31c86bb0b664bec1cb8a091d0e5c7c439858b0c064d1c4564033800614ec324844f237e5d0c46380331c9e04cc72c40338006192422788c7188e001401980610bf21b7c74a86bb1b0901861838301046605447358e431d2a039ca6040338006192422788c7188e17cc372815100c1000e2d8803300ee1814a6d800300f6026c22791a923360176283840a80a313fc402403380a23a2404d8033000a000c2d894db00a23a4435f9493231e22e4a628e6a80a316c4a6d8ef10066000c04d844f0b1a00143d787ab0d7e16cc0288e6f0bca06f402a94c5119a22dc10a86b325e6017420f8e3326fa47d42c98e4527861ad475c405d852e16c4a6d800300f6026c227858d000a1eac5ed8bf7081613b46fe860b1d7a2fcc3a2850f17d9014600280030066026c35f9493231e22e4a628e80806716c4a6d83730006026c227858d000a1ebc3d6817300ba014475b8ee9005e107471d804500663bcc2fe85af0bae3bd42f58e79037a015474991f503f6391c0c880e7011a1ff48c7837a8bd701442d880331de601dc8f58e928067014475b85b129b63ba4001809b089e00140b9868f0d7a177c2f58e7928c6175c77a935d1dc200cc32586df17c6141c8cb403380a23adc04d85b129b63ba435e85df000605cc2f58e7928c6175c77a935d1dc201dc47286052746017420e8e3b008a00140fd81912336099426884cf22924e643bb8281006517ae028809b00ba3adc20e8e3b0b62536c7748003005e113c2c68005037a17ac72391f51d25014602e809b089e1634103873d00a2026c227858d0cb9017604d844f0b1a017475b865d8e7a3a2202ec5b129b6026c227858d0cba000c017807b0b62536c04d844f0f1e102c2c680050f5616dc90a8865231e1acc45c805d17ee23644b3873f0d6e587a46cc5b700ba16c4001800511b2) (q (ReplayFast.packedGroup 6 0x192c40289311806281c48d453f939614fc39e87c91b1a51cc4af491d948a1fee23197268e7b14fc39e47c9819e293239ecd8d0e5b293c2a197250e7a15ca29fc3330f9214fc39687fb12611cb6a3989148c9715a4492453f8f920ccc2ae864b12760c3ca8788052416217c42a8577089e118c22f872d0a7e273448e453fa8e614fa396ca410e5a279249dc93b100a261249dd4731275192e3e489ab2e4a15dc22f864b139a2512325c44f20d6364432549ab900a256c1ac885f10aa54342bb89bb13f11f2640287c9148d24be2a18aea8f9324bc4ab8333140e26ac186835510be2154a8685770a82113c23189f717c628fa011c02300222fdc3e487250231287e2318576940f045460549ed8c9250ea4e8c5630fad273628a88c69397344c4e1484d867221324ddc44f1b21033e06780d092830cec4a04997859e47324bec55d285125ee23187e986721fa24a8cfdf2df642ea4a7c33d047a18da4a4c55d14e1250e51293f692830b3c919493f9e9606e40df9086924718b43cf48f58aba156c51448818a86502c1fa486181a651f239ec55d143d1b1e3f787ba8c3b0c1c6fe444b87720f4c7b64375ae8a416a067c0cf05e725ec50340cf8d1e0bcc30e873d06ea2524b8d80cf12860dd606782f306ea15044fc844b13750dd6067861d0e7a1b1a067c3750e7a033c6cb82412151112e6cb815f0e7a1874179801f0d1e157419987d3121621542bb84ed09fe231c225473d92460bcc22c89ec854f143c153472d8a2a0a9a30ecd97003e287a067cd97003e287c06782f31b2e1b2430e844f0d8f1a3cb8d89c2819f033c1798d970d921874368844f003e1a3c2d386c711e60cdc0af89408b4f0c6444040cf9b2e007c2d3834f0e5a169c067873d02be255a39ec5a702be1a3c179844f1b2e1b2430e88f30aba15d444e91510f9a226c395833706e60ddc4a089510ad204bc27545a7819e0bcc6cb844f003e1a3c2d3844a8c3b27e4a1d8948889727dc4e5844b1499169e6cb86c9089e0bcc00f868f09fe15dc44f91530c3a169ca1d89492e36257a30ec9bb132e1504431894328762732067cd970d92033c95585a79b2e113c179801f0d1e27e4b8d8a1e88971504b8d40cf8896365c36680cf09da1cf430e85a68e5b2744363c15f12bd187617989f91b2e1b34227801f0d1e0064008861d13ce023ca5a461d8aba23cc2ba82e1113a227c8a891530f9a1ee439596e88b4f27340af895a819f033c49f815f132d033e179844b13f2365c36886cd089e007c2b6868f00460044067811902be27344e883150aba15bc44e889f22a2454c3e687b90e561bdcb7087968b430cdc47940cf93f2113c2d0895f1286033c479831b066e5acc4a045a1889e0dc41bb8551177612d428486f702be27346b3831528161ee2225cd970d924aaa1bacd97003e169c2d086b485e723d46cb837506e2253c17996ab0d9642a2179c94f0aaa365c363886111ea0dd41b8846f0d92112c0af8d970d9250ec368801f06e60dc4179861d13ce1cb42c5461d92fa150c1b883770aba15d444f91530f72051c30e42f386e2279439682f32131382e7bb8e0b1efd23d61ba8371089e23d4b55894e91eb113c6cb8be30c9219e44a7815f11ea28642a1897d0f7523d66cb894f02be007c47a9151143e1a3c2ae87d30666270a4bec311062e25f2707d0f521da1ddc87b4e0d88f644ba705c3b31f293826ab383669c0f5d842bb4dfd8006082a6fcc2e12891366e001830705f608f41054d9792f6281c6c696409b230dd41b88555018a11124b5c23d12d534c62a88d309b1b3644689c15f129d305e188944895d70c449054a0f861a56e2504c4f32415278e18c8d129257283c2318922923b2474495845f13c52476231845d1239275e575845725a925d61e08f6e8d8f0dd41b886cd0d8e5aaa00fcd8d003d25be19491908b1f113c29fc53f1412252200fd757003d06ce1a6946a803f248c6cb89c30ad616842cc8373004600640088371003e057c8f4950727ca0384975930911a206cc18d9653182e05142c7840713ad06ce00f801901c21664008819512ea168400c81b312de3ccc3668df69b2f15ac2cc80190022270c12191e9032a47ac367808f06ca41144b74d918ada059c6c6c55118ad27e62a1854113f1351e2a684b49a270b541b34cd58a9a1112666cccd13d9230e16788c2999b116449149498a822522646c4a5029d315e3d5964e988f19d4a1d4c21865219dc3e04be38aa62822430c37506e219e45f148478dfa0c4443182e9908e2404174886098070ccc6014bbb86e20ddc5dd4c198656053a440c2cf11010a3e18c828e982f008c00c82b92569304e2a992ee858f095c1a382c698170dc41bb87250a9e12d2601c30d27e12fde1b8837717eb153c2574bf38f52155c8b3428f84ae0b3c14740cf9292256c2d3859900220dc400f80cf0d1624eca1c865b11fe444c7e78855083a15da5f8c3112b710b0e12b82cf06760b0a3e3c7c72a192fb6199950297d71b440684be38aaa03142254b05868e56ba538c4590ae928ee08d813302ba034c0764a25a3b615ba504c37506e251a24f0c08f080527762b1858293b308f48c3497b82c2253a4b5c33d244d1cf61b8873d07620ef4888473d86e60dc487f83c9223d051639e814492cf564447f4911ae160efc1ea83cb21f923662b3853c919b) (ReplayFast.packedGroup 6 0x460c15b88710f0e1dcc7138f01097206fca5c927f1165106600887af01ee3b341d28ee703463a042ff8175077a182429a85391e06138425d877b1b1e37fc3cb41a3877a000c73485b90376018c0d18f03296249fc94941a380c6000c73481bb077a178c2dc85fb24ca1dd453681a3116e0a5c90d858e874b163475783a50f1a1c0474081a101ee3b342f180031cd216e401683c124ca164c2fd8efd29da3b7420b939f2971105e0018e690f5e1ea44398875104222f445785b103b21adc35c86851ded0e960d080f71d9a14d429c8f03012a389c1e083a51cca13ac2618bde874b03dc76680951c4e0f040018e69005a3c0c0d085e30b7218241b5816b0f521eac1d28e81090a49842d888c908321adc14b841724be48bc77b882d106a1ccc39788210b22367c32788ae890b0f0402b849e883303dc76683c1000639a401685e30b721eac20c84c10e721214a5c881f2431130691787331a2d12160ec860911921dd41e080031cd200b42f185b906d605ac3d487390e6252e44398875104222b445e81870c9e16c41328ef70d6e468a20cc7a90f56367c39a8d14882f000c73487af0f525a640ec84a1271a3afa1d2c0031cd216e407b8ecd1d5e1eac15a83c10bc62fa45e287450e6a4a04a5c41a1800639a40df858c81ef107c75781a11dce03dc1d28ef10bee528a1d2c0f7082e0e9476e83d32662389a1d2ceaf03423b9c07b80031cd216e41d28e570832208445c8823118a192c78185891dfa130421b84851c7d13062f080031cd216e430487af0f521284464861b1be21adc99e8ef6890b000c73485b9082a10d477b81e10c1910660018e69006a1eb43d4818729de0994780879324ad105e0d08ee701ee192c78180031cd212842518f011cae53c48e094ee874b03dc0d084a31dcd03de0d08ee70c963c0c7578ebf0c1e025471380f70cba3bc420b83a51cc9105e0998e57000639a42e284a51e024dc48c294f081ef3a7476e80951c4e183c75f81a11dce192c7818e050f5e1e8c3d487ab0f9238fc5f38be90a5e2f6c20c841b082e3bdc10094a50d161a24a688bb72e7a173c3658ef1287239947808efd11fe1ba4a7887cb102a22dc07b84c1090914be30780951c4e1f2471f80031cd23afc2e280390c963c0c3d7853b0a5e1ea420a844327660804a68918f1de222e42f0939d29e21adcb4c8f008f933b7475f853b0a5e02a4074841d088a2b5a307cebf0c1e3bc41e6858c8c1f3afc0d08ee71d5e183c71383c70e7b3b7432ed3a71d39183e2fb81a11dce14bc29c806b25a649dc25a41a18c963c0c29a8301060a14e427681a11d7e183c73284e5097e46ac74082cd053a343c1e483cb1de2469c713460f8342192c781860f276a3bc2307c0031cd23afc2f0877b0792483ca7b88b88343192c0d086050bee3bc4307865d07aa389c396c041242d197632581a10c0a17dc3078e810e7a1cb4713460f9e063bc43bd8e8109da14d418083050a72399427282cd097e0a7469981350c1e1e5a0d0c4ed0c963c0c0018e690a6a14e432e8ef10b720684a5888b70d661f2473284e524e646ac74047c98c9619740d08eaf0e5a389c39e91d51d011cf60018e691e063bc42dc94b111722084016818704ca22dc35985e109da3abc02a813925e6395c14b84ab00961a343cb815f05b11cb603a92dc8343192c781865d1de21dec2f084ed1d5e14d429c83d5079e389c76e806b262252ac14a83a91dfa3bdc72584e51be2463445b8e810d66085c02d81a08cbb1ebc3d685cb247a46ca325c6010c964c5c713464ba5c2399475793df026e3b9a307c4ab1cad16ae3d687ab2c39166600881750f5e1eb41de83b11de23afc2fc85cb0b5d00c60018e69076e0ef41d88edd1de23afc9de94ab1c7e00c477b458f8bf61eb43d589030ee612e41cc83bd016a3bc229fc5930ed1107e7578011000639a43d787ad0a5e14e474e80951c4e06fc0dc8ef11d024aec0ba85f9297e392c2d792750b96107c9d384ac883f3afc77b853b0a5e3b7422180e7078e106c56b4377890e14142564373829e12bc25880470baa10bc1c8437188c647da179c3412d190a9e18182f9051503fe31a85f501fe18c20f3c17d03cd05167af8f6507723d82067cd4d1b7633946d68c031b6d008e01180cf1f8a106c7e140cf883e10848804023a24a3f2420e910a803f0ccca8740198e6650ba008c2f3003e13b40a289cb002224544a284ff12ae3634011895f2e8e256c18880190c5a255423180ce8023007c27680111a61033e2ae857511521fdcb3789ca80330dcc1b88401089e5ca2008c01f09da004408a8bba8023006400f84ed118e006437b80108033007c2cc85ab0cba1ca42b48bf2802336344e5801f09da0dcc1bb84f3002226b45278a27061a1574199835510ae4544a17872b249500466c689cb003e13b42a183112c0223fc48088550fee2fc400885590aba23d43fe89b68023272c00f84ed028a0dcc00c801106e215d422780cf13c2183a067c44f1b1a0514b3789e7054e24aa00fcd13138614fc067801f0ff6255200fc01f12be20144ad97252a1a163c2bb40cf8c961cf4067801f0e59033e325853f019e247239ec64b17e61564b9285730aee1504227892b003e2f8c4fe464b900a286450397250aee113c4cf830d2ea624ac5f18ccc8a7f14fc48a855118ae24d4402893117e6)))) (q (q (ReplayFast.packedGroup 6 0xdd64ac8374928f0cac0b3437592960dd41228937869224ea1bac00f002e023c2a789611832251c1ba893692c30c74699817502e62f6c0b3893b065a0d340ab8df7089e25847998d171b721e44a37496192e6258c4b0896912f20c3c2a0973297b70c746998bda9a2f005c9678d169a6705844a54d3186660cc44ca4d1785ba36e2687c6c90dae08d24acc7a912b126c649d83451a1e26c2689c4631a1f15d445487f7229533362318a0a98af2644505897d1405307ea948bf2981b084436b82089817158ca324c09862245b43dc4bf7a3164f525f9c5432c012f9e27f948297c713e439c877e97bb3e3c81a813320112f6e1a28bc79276059a5ddc5610a0a160a5dbc5430ae52b5e2ae87d294e31e349f248ef8efe23bc1ac4a6d88e21b92508c4ff1421293e2a19422949b1eac1a69176948f052c1844a458662482a520c4d30a3128ce2ab8c18863b0cfc18e4a2f88de55ba18ece9d02ee05e418e831f061125961f883fb09650c7618e897e86c31f4c35d8574863b45dc18e836112ca3ec40b981e120a52596007801d018d0dd60ba81731f4a3c140dc8fa286c345dc1b08374922705cc829458b878a4e721bac31d12250d868bb85a90b46166c007801721721a14b4d83610da610d423791b3012205d40b98f330b1625921b0c31d001e00740638a2f06c23eac0ba8173126e0dd40748f4c945f003c00b808e934b28bc4d286fd1465256619f831f22ed1a0e3418210927325643298938947f5a740a39208928f24e40598946945b11b42c14a2988e6160a513c00f003a031ca7d8de8943316a42cd94a925560ca43434a079d5e45da4fec9010fee5d424fcc5672d6124ee3d4832b22ed249649d83588c8f198c49287dd0a5214cc8c882f90c8d249617a82ff232214b432347df8ec22492352c6a50fbd27de2fb92e693cf2b644f2c45f08ba2bda4f0c46318cd27360598b429397150c5d649c3a04a3ffc0998f608c9708dc3258230937723944a749b781e220442ba49ad919a3db24d5c2372d1e1cba064c013001203224d0c5470706464c2888537095d267e277898588be15da4c0c85d06b125c624084b492bf2044078495b89e615ca4abc49f0fb52556247812709c925163b0875b090924ee8f98572926b562c006921692630c44a1042e38656155c08982e29257158c33043d789860f5a493c4b1297612b23fac7f501e524962b387d6923b152c2b0858325561c5c8ab8377281e012ca59491b8ac6152c3ed849f0fb9245637e9762840b07d4102830891eb02dc49348c992e226040be89a0918f1f0c29487db22ee197245ec3b908ca48b494a4867805e0f1c02a8866893f17ec8c8863b093d22b603891b4912718ec2fe848490eb18b43cb4835870e030422242138ac2084a415c76f20ba1da2411c63d013e104a008c0112e9d207e008958e902b0044b6e47fd802254823f2c01114591f2e0088f1a8f930044acd47c5802237fa3d1c0112bcd1d5e00896e68e7b00446b547318022556a397c0112b7d1c26008928e83ab00440ea470180224c82363c0112bf1197e00895528cbb0044959464b802252da30fc0112865186e008951a8c1f00443ab460d802252422d8c0110e1116be00894868b570044a4745998022527a2c7c0112909163600891a48b13004491f452f802248d227dc01123fd130600887c4893f00448f24485802216ba012c0110049107e8d9859d082510662b387510fad105e035931a874b0b448e643958be2018c9ec95190b610d4e2a1855d2a0615cc17096de8597150c2ae86c6856f010c9dd41ffa43e0d4a0d1c21700b6224a0d0d40d10b103ee0018e6b1cce06e470840f78cbe3282036c1351cc900c620f806d1de203dc7668eaf0a6a14e45ee80310f161e5407d84e11dce07fc1df83b11c4e1cb475f403197ba01b477880f71d9a3abc29a87ab0a7200c40d181a11dce0efc1db8e271dba4ccca698635183e13ec23884e109ea37b20d0c06d1de23abc07b8ecd17ba068c2e585350f5614e44058f030342399427584c31819068e75f83af07623b7432e8ee680632f740368ef101ee3b3475785350a7200c42fa85ab03460ae416584e280632f740368ef101ee3b3475785350a7200c427084eb056e06869808e2707761cf2018ceaf01ee3b340368ef117ba0684781803103fe3b9c180830518121cd45e382cd0bf20b2ea5182b683ff39947818301060a166474082cd053a2f1a018c1a117ba01b477880f71d9a3abc94b8e8118121cd492f882d104207fc77383bf0062389a0ffcbdd00da3bc407b8ecd03fe0ade9378d4283ff000c0ff8e68834301b477884b90346068478141ff8942128c78094ef1cad068e3d687ab0bea1da20d0c73317fd03ee3c587951e0612ec773406d81ee3b340018e690b720e9477383bd00da3c0c25d877b03420e52036ceaf000639a403681bb037e3a044388e2680db068c77e80f71d9a0e9477383bd1d5e1eac03687011d0249942c980fb0eda0a5c15c82cb245d03ee07b8ecd03463bf41d28ee7077a000c73485e30a6a14e425c84e303fe1f9420b802d1c4d01b61de85e3000639a42dc87750f0e187c78088b9116e208490d94ef25d24b5c72b8e651c9603ec15c806d105604c474084b910e252e471341a381ee3b341d28ee7077a178c75780031cd21eb429a87ab0a72068c74085ff0832) (q (ReplayFast.packedGroup 6 0x3c3e5460f801e1f22306c00f0f89180e00787a28b63003c3ab45af801e180a2d6c00f0e7916ae00787308b47003c3974599801e1c022c7c00f0d8d1636007865e89f7003c32e44c1801e187a242c00f0c350fae007860e863b003c30642b9801e16c2102c00f0b5d05e600785aa82ef003c2cc4175801e163a0b9c00f0b1905a600788b08127003c27d4061801e130202fc00f090900960078024804308140ca401d80be4a6a00bc04d2791003e00e800f063a24ec4b6400f803a424c049801d02ee003c74e92be801f024c007801712da00740ba8179068a0b343c585ac801f024c4b6801d02ea003c010817300c20b4415882b9025e046474e90530b5a591485f81690f2a469c46490af0976427a030c093002f0b5c14282650eea25b400e8175002e05cc829906d0b5a591405a90bd0b861e5496983eb217e42bc1d68061213d166e09a901a89d304d409c8f26812725b400e8175001e005c0b98ffb20a616b48499645006a166c3ba87910f1642f485f826b0b861ba438288df237a024c1d683f709d242622cdc96d02ea00740b99645212616b483690530b46166c00b80210c664abc1d683ff07d64264857909f27ae018c2f8886524364ba41cc9293203e12e496190be923315848cd431d803a05dc0b992d10639245e27f920a921f4124487908303723e42487c1bf03763d1a47ac6d5287516a683b905903723daa1b1d0ed20ee06ec82c435f8a8a24c2019c93f1e96412c0de9062803b247c2d48363003a00cc1af823f001e005c699808f062225fc50d8a0311c6150c40289e92e5613b427e8a11089e274c31694e68b5300cc1af8241137d0d8e019950706bf0d7c00ec01d14290d7e487835f138e057c4a9435f80660d2400e85a90b360d7c1b1823d02be45dc34289391ded0d7e0198349121e05d4007801712c623d48bb89b106be3a0247ac8f50ada471a487c90f062223d42a1803302ea003c00b8349129624640b4808f13623a0471381b9122e25e44b9897692330d64188854310b2454cb788a0b0ca624644c3897388c65caa4a5c90f00660d2447a87ab02d20d6442c915312fe0fd4505490faeae23d2468c8d125d523d669988f486bf06e4702403386be00cc1254169864e45da019c0331bfe252c1938a4c8067286c6ff8033048626fa019c01d006628520a6c5412e4a2522019cd331bfe090c0b38dff1a6200cc06286791bd900ceb84885922a6215c8a88311123e37fc35b81d902d200cc4c789ef121e150cb968bf3183224c42f386e90b761a548a792bc8067003c00b808f064e5c2442f885510ba203400e817902e61514b8089310dee19246f680a9028e0534149894912e626940428f6b01e600cc22a851513bd00ce121817905ae0d1401992909453151c5144dff9bfe0d7e1b2835e9bff37fc4df4e05811e389a6ffc34f0489281e37e942286bf0d7c1b18a069bfb118c3c44df19032216c1ac4ded82ee05cc1938210803b007448f4de98f8a36da6ddc7592c1e0b5a6dbc5510b1a59a2472c8e52e6936b6371863b0dc9365e0c587fc9b230974a2b4d8f80ee4c426c6c5d9144535ae2c983909ad3153c38b92ab0cde198c3e1879705ee18842df84849a87067c9c34d3589da13fc2798ad11596121ca4c4d17847e45d2474c5430dfa23a44314d1386565c8a514c511145110ce1c88433084e124429e4ccd801a002409842a9856a0aa40824c57862e555260cc55d2d212f6e1a1830304be192a5e3ca4d2be128be2a68a2e840b000c10248358aaa20d200cc55d003123361df88cc8f1f0f143c742bb85fa0aea5ddc003271529262a38bba944f00f498442138a0a084a4aac56912a9286618d96428d4b0d2c35249978676265a1bbc54706ed0b1e16882c68cf7154c33d41d585fe0752411c4311045187617d861c93e705d4a3149cf8cda55324dac3e5262526c60018e68932b0d0c6b446038c0634d24c9c3232d112646198905e93170bf4b8c484b861a212a4c4c0032bf51b1e16886c6836b000c0da427d800609f24b4c3292d9d075618381d492c3159c4a287da92bb0c7c1a0895792ae47a2144c32b22e61a040628193051254924acc4b3257228ca49ec34128d524de0e6954a9227150c60048678f525b6a356c34b061119de2e288668b5b05d4489906d037642d20a5c2512df100763d4801d065245dc4ac814b003a0ca40bb817306920d1449b8677199a16b410886490d022584356895312ba254449e4961939e262c4e389518aba2132356c14b0d5a25842ae884d12a215044f94961936a452c42f88552eba286452449518aba21344d846ad829626544c78989132615742a08d128b5b0d241a2815302ae19dc0a585ad0b52168c3568a2712c251bcb7989510f0e424a2d6c5a90b461ab42d6876b12c25bcc4a8c17520da407c85f8951053a262233bc01d065205dc0b9867704222586a1d8a26926f34cc5014375861a0dc20a5c01d0652293200ec00f003a0dd4063814b149a24da49dc175002e05cc9639644926f24dc007801d06ea031c49d8961137e003c00e8375018e24ec1968a1b12d224343fb950f12fd25a6007801d06ea031c065814b1a6657a462b4937801e00741ba8937018d25861af831c86eb34cc4ac837506922f1a1bac95906ea34cc4b08947928e57a24b0c017003a03842d485a302ea092435789511321) (ReplayFast.packedGroup 6 0x504a49dc257194524e642b835491cf1bdc3dd8649171123562b28a2890df5ceca3f43f38a9228b215ac6f72c65088e2b4940e83bf0c6491b418983e609f20bdc6f722a62fca04ec5a302b901b60ef816102f605242a182b50646095c08a815f04ca027482e9545000600c44d88e5705260eb401a86f700da3b9c25085071d7e359c2e293d70ae621bc44f822322a65d240c4406d8646045404e95451cae00c42769651071601b44ae8602813b05840bd8149056a4fe4191815f022a1544a98809d07e61c1e27f8d5c8ab34fe408a83232d1607cc145409d813a0d1412b8293008a07cc9bf8603127e12d499a85950a6200940eb80df02b90fce0ef816102f605242a182b502be045437b83f311ce23b48a988552e9215cc2bb855b08b215640c98d4a8ab30ad40af893918950fce38987270dee077c0b0817b0292150c15a815f27f254c41f985592e9223fc42a85730ab62354383872b0eca1dfc6b248d582c205ec0a482b502be24e46b34707aaca16b49b04559856a4fe40af9531176a314449c877f0f06312c39587330c263154627856b2aca1a949b043f38e261c9c37b93f9013a0c1c0b0817b02920ad40ef815f0aa254c41a28257017e557c40f9335004a06b4166872b0ec60d4c3bf8d7482f70ad40ef832304ae04549fc80a902be0584a988345159a2b445358d350a860fcc44e889f1142454441c91530fe21564183893915961c1c56a817b05261bdc39387132e921dfc3c18a7f0e56184c40f95650d422b3a0bdc1c7015205ec0f98a7f062e078a383c1c7282658a439982e1152e0d4c0e686f714fe517c149455995a2095c82e954515aa000c0188ee70526141c37b96bd15950fce0af9531056a2b440ef8161159a150c1918d3527aa15cc565855d1272417456a42b5856a54c45ff81df02c20ad41f9832304ae04549fc849312260d141ac885910be454c42a8bf327aa1bdca13829304fa24e45fc42b583be4fe40548161068a0ad41ac885d10b6217c406881910aa1c1c0a480850a8613fc07581410ae6034c08d855902b91c1e191811502c20ad41ac885722a21c1c46a905d2a8a2c2c0188e570666504c57f812f0a0e399409a8ee691ab1c1c191811527f205840ef82b506b2216441c91530622095c04e893915fe544c27c8b0b11aa0a4c37b87270e2623bc3dc872b0a8a559457486430b5a03140eb48d5838e02a40bd81f303c62a22383c323022a4fe40ef82b506b2216441c915310be2154188825701520d142a18bf327aa1bdca13829302f609f40e381f31272078c54342b583be0c8c0b093f9022a54c418880a9068a095c15a8b0706b2216441c915317e61bdca13829302f609f40e381f303c62a3215ac31101520d1412b814906b2216441c915317e61bdca13829302f609f40e381f303c631a20efd3f9022a095c19184932a62378438381610646095c08a93f909260ad40ef894501520d6442b885d22a2203446a80d301d6021460048d5a5d659746f294311b9d1c1e1918257022a4fe42498afa856b052458441df868a054438382b527f2257430180bf04ae0454191804505261c9c38981df12b20c1c918805f092624ec345815502be255c22788d52616088436d862315f6258622f8d8891ab113c02f8235082612142f9849d0c16275a0efc257022a0c8c9fc895d0c0601141498713017e05540af8551048a25840e3936d03ae4d842ce864503be23524b0ce9d2a89257638382b502a24fe41918257022a057c1a280b9013a55149e6827d05261c9c4ac82451d392566118823b090a4b6a4abd3f9025e046c4a2832304ae045424980a92a62255a383d3f904ae0c8cb4587070172180a4abc94b183a37cc2798b1112a702140a0962b01e5252e27f9726927732fc49d4945a7f20c8c0af811504ae124c6af493b8176180a3b4c577164a228a249c88d0e4a56b20efc6f7111a4fe4054832302be058408a953104ae121c2499263048a0a0c0ef81491276307c0a489451be613cc3b44945829213fc3b4493b8292513c3b4c245215d077e49d8b01215a1da48278a7f15962b4c0ef855b0a865b7c2b947699602252c3b489451606450a4a5cb012aca1cac4a288ef162125162a18bf3284623fc1988855153a4f54550493f84ae4f6c149493b953e2b345838a8915fe0cc4547944309f20d5458588592aca20e439581e311de05ecad54939a7f2027408a8551060e15a4097965d090e14f4322891f2ada037c10f92c716dd247e0c9841283ff0ccc3d381c9061e07fa48dc1cd05ee09741058d17008a009246fc8df22220ed488f48df879a0f0487f48c98aa205cc25a48b18e2e344ca9989588d8718b4237840a8d23150ca0293f680b3184c04286c50d86050407881c503861e0c3c086390d2201642e1959483c31fcc41b880d0c260214a4086c503c20712449c67913b120962a08948902b0c3cb9547a386820c7c2a987a28fcb3d8c0dc90548b83073411d436190be215442b9151066615742a1836129350d7e328835e88eb17d423a819f0b81061e13581868e8f1ba43bc8746830f20940c347cb8b9e18f402f400f801e37a23e4c00f1b6d1f160078d688f47003c4ab4757801e257239ec00f12c11cc600788928e5f003c4a2449f801e127a380c00f12351b1e007921c8023003c008465f801e205232ec00f2e41187e00787e48c37))) (q (ReplayFast.packedGroup 6 0xb943f0400785ca001a3f1c2e50fc528460e78602940b05845c949dd848628123c0c6110f0126e618d89b89357090cb2946f9869219e419081cd047e52f437c93cd0c3a030c24295cd1355145e2a4846d0a2e277249bc679018a5092482c4010c0255e2428c5811f1d1b0e2c0910c87130e0c28a86c2839314545c440fd9b92373c2a18a4314262bcc52580fd0712113c22c845f039236846c095071ba2157419997092e02526c42f86f70c9221545264525847e24da0e4caf308be116422783110a861e9448281d9195236846c0833124020724a11949b10ae217c37b864910aa29342928851049e28442aa87ab069a0e0cac0857926be291a526cbb709da2e22482c45f08b2318c6d08d810d8319e4062958087130e2418885432e56541c6e843898622150c1c4972b1ba10e262a1894b19520cc4900942310be1bdc42a8dcd0aee166427684fd27ca55246c08d430712528425940fd95e6280c6e78a4b01fa372c177c54305dd03f66e78a4b1486372c1b08dd1149a318c1a483270f5607341848af3129624145438da1032603f42b58dcd0ff60d6427684fd10ba2e946c087f30b461b045a79564950f55c46d049058622150c328890512621a3c6e6832f2aca1d4c6924a4d98c6372c5268da10aaa03146548af30a860cc4a11949b0dee1924b6887fb0a6e13b427e84ad07063602526ca4d0a8619441b08931066232e2526c3110a8619444a5915512621a3c198832f2aca32dc3a98c8e9497284c6ab4259866a22aa085c23f039a0c9c1a494bd279a558c24282371356042cae682590a72411a360c3830d1e16ac3609533180e19240a396d09487284c0b34a3f84a2407251ec23d13a928e622c8da09463462cbae4a2d89b25b4450ec3830a325cc250dc4ff11d120ae9e6882a942f57845a796d504c5285618a8ade9427057c5c94a118aba3742506c24313c5239e47387b89417439c7b5938321bd281633c92049407118c6e549ff89fe150c3f749fd8982246a4fdc0a914651c06194870093d70ccc8a69428820304044f547ef8fde218a4fac101047a25ac15d89eb80e604c24eac2d52a8d25a62a78968939317ec3d492a5299e11fca7e82572d41271e8f9970893830434b4e436186c25c224dcc2432d6526ce1c3947e875718041d549a98ad61d5a4ccc56705ea1f74a4b873c8f7f159c243854f0f521efc8c8872105ea1cf4a4a87dc931f1c7cb1946298c521b924aec71f051d0eae8cd83ab00e24baa3ebc60d0f32189caf5805e8deb1ea497794fd064a1c6429585290cde198c46384fb05fa1bd43eb86a10409253695585090f8a19bc33189338eaa1d2c02f492d8b664a92323c69d0c8d24a6ab284870ad624cc97547798ef21ee2490c1071465157e2af969090eb15a418e815c85cb0b944c7452793fa5bc2263d16902950b96172894c85cf02ec060802485cb0b9c1729473142d0b9e50984ff05cd0dbe2a8812d063a05cc4ab436da5d6088c03880a30b460382177c65318ad0b961728a1d05ce13fc1778a1285d30c442a182e917e50bbe17384f312590b9617282e709e627fa172c2e709da13f427f82e485db0e7411142e58aba150c3d2836f06da0bbc2ba889d113e22a429391530fee0bb417287b90dee154424384b1022a131cb1989210aba150c2ba889d06da0dbc3d2852712ba21d423d8eda924326a40af9751139121d62ae85430aea22748a8836d06de1e9429382ed0fa21cac172889f22a61ee437b8874898f26640af975113710bbe243844f1242131c50989d508b227ac4d98383147e1c2c38d947b12f10b9e4a68929131e0b9c0af82ee933b154424389c685df20144e042e785de27fc4a6815f142e24a44c7894d13820b9c4ce8921098e117c0bc89d4933b22342bb88a90fee5afc4ce42e793d6150417349d3904650ea173c55d05cd2236243855113a61c94446811527f24ae425a47df8d421f7a4f7c41113d3103c4efc72f138b159c243834d063a55940ae893383b613ac28393e092530bbc4a689331252271450b49d38aae121c3928115138f141c25849c5943a2d7c4a64929925227fa4d7c32f241524a650e8921138e24a44d7885910be454c42a8bf30aee1bdc22c845f136727acb1989d4935f0c442b395b906aa0cb43ed8765135d269ea9488629253257451c8a3102be27144948149134e1bf41ac895d1462216c3f895d90efd24ce1778a1d125b06cc4ff4813891e049c085932a86d71ea4243871723da1424b5642ef929a263c1b5815f05de2702262c54317ee218a177c9df1366150c09182ef142e0caca548813098a0ccc49689f513525d44623885f147a215450f481396be24cc40989fb188e290c231894a9367156c173481386562d7c4e942ef80da22944d942e78ae622a43fb836f06da0b9c40982ed05ca0d52173c2ef05ce0d524efc55b1382150449249d3a952292a499cb5f12650dae4a6836b138f057c4e0488f8dee5af2263c46314190dae4c7836b06de156c2639527111d1d5e2a78756937f15ac3d149b18dee51ba4d2c7930f85263e4ae8a04930f08f42d3497f8e56076a4bcc40f00bd25de1c78024923b247438b892692e70e8c8da859300120e424b6c39106ed0a56300829492c7021c7c0495d82c225324acc72b1097048c42549578716522a4a2c12f0eca076a262c33306de0dac2af8733098a) (q (ReplayFast.packedGroup 6 0xe42625cba50aa2121c2b48327025e049c096815302a20c7415e82d90b1202e427080a70a760c2413193d10b3e12b48d98c1f87be27c204ec34901393066873902b026e3daa600c48d09c92fe637681570ad2121c2a88ba5293209843aa8bf9057a088c6008c19183e051c25784b10baa4e949e0860d292e1b6a60fcba5064e08446dd8d43032d30665d285510ada11ec60c8147095e12c42ea83910f0e0f7c4e18c1d88c6377a60cc327029e0844107944700060c241a4824a980315a417f81cd060a057215ec327024e04b40a98151063a0af42c480b92c2d2fe624385b125c909862439499174a15a4193927d12aa04b40a98151063a162413080b9014e4f44a284ba3a2c64e6c25648118aee204407946ed8ada2e8c37685570f5215a41938487174a1424283853d28de11dc252870f029e02e4209859d03a2241c5fc8025083e041412e970e97f315a41938bf909d65aa4159965d00ca270a5fcc06b00e2597416c89c297ef098caf04ba3864e50ec33586ed03b6088c300861a92c344a481881371f0d242e20f853c91bf432c7b583b521a90cb646f8e0a84c30b5c3cd415782ae53ec0c980c50aaa15a42438ba5021a19f42eb84ed0a12141c018853d082205cc5d1872b099e09841968333067205742d18c9b193a31fc37ec6fd06a509862ae82610fa2150c485885512c215da5d1c569018a13ac0358ba28baf15a42aa8487169a03145d28193021a19f4a7d832703b6088c3008b0917ee496cb54867f0bae59742d196d297ef1804b1991b327e62e8e038965d05b227c25a6d497139d2c26243860d12662c1e1c68adc8cfb04b40a8831d082f162498a4093a2e61ea40c985550ad2121c5d284a50a7a1044207831d02e6024c1d0822282af055c2a085431b521bb40ab85410a8636a42438569064e19f42b48ba302ba59742a884870f5214f40ab8541064e51bc16c84172d5216743008413044602e4646441785fa2e942a884870ad20c9c2b681db09d6141c2528477082e053c08280b9004a01ac4e1441788be35e20abcba50aa2121c2b4832702ae04bc093812d02a6054418e85890172029c29d8b4f0612098c9e8859f082e142427084ad274a1e5a483c45f08b235e220bc2d9090e241c27084ad082e27c2483c507242e27c2376c127025e2e94096858902a60c9c0a8831d0172029c29d830927a251ba130c4870ad2088c27584ed0e56540a0abc56902ae057419684870aba098428484e50e561f44485915110aa20945838d4a84c315a40ab815d065a59742ae86ed090e0984272872b2e5a4544583467d8a1247b4272867d0cd624ca376caff0aea22748a88b2484c315742768573113a22a48a887f71611055e0ab84870aba15a45d18261060a088c2758b4d09da1cac6688573212e227c64e915310c6142464d43058aa2121c193807101c2028c29e87ad000600c49278507073613049724261974a15442438569064e073406f80dd0b4605cc1308105060a097429e88fd0b2a167437685090f92088c27284af06e61bdc3958787082e0f644838aff1385241eb9689071216454c42a9601104a36a2376c551090e0c1429e81730ed61bb4275899d083d2e8e2a884870ad21ea429e80a3082619aca1d4b9f817e0c725b6c4eb16da13925c3c13320092db62878637a3524f8431b4b4d89d62d3427148fd8ad2037447e85a296bb00f45194b4d89da1cac5f64b3b803623f624788fc964b35749fb8d04851314941444b0b861a47da584cb0919e2283c6954b0986665d449fb8cc8940702e45014b0790ae2274ba8882519c52c0e2d2859d0ed52c060e6823f04112bfe22c8d4a953b11646d34969833a0a7a179d41b28ba0bca4a4c0710049071617281c52cb221fa0e2cb0315e60b94a7d8acd0f5225a457f8a9d17422e8c5cf8b871602252427f9161114622845ae8b23106e20643f881c495ff2bcc566896916062bfa4b4c96905c92c0e17296fd10fd2c065cf846316012bfe5d08ba3173e2d344be846315fd2c065d08b6d17464fdc57fd1db2eb92ba6099900295bf10a423d4acf8c1e572c0e78866959b057c43f45c5890a1b821cac0390b8a0e5243fc87f17252b2e32492aa86530ca4a544a9f834e45e251cc101046121fe0b08dc902ce0b9451c8c4710fd28e60b38a9f1aae0b945798a3928e65c94412857709fe36ba54fc1671aae0b945798b5f1b6611644a594731be92a268358166940702fc012474981a24f94b53874893f71c54068874927c921fe43f8a88938305cc4fd487f82ce355c5798a0310fe252c6e6487fa8e60b923a4c7490b5920f624589c085d74bac5f0860283d30c3c23185410166195417595170a46109443f87f7107a07a2175c30f113e22a441c87f703d307a4175950e83d302cc32a81e8953b15045c34a89816e2bca0e2c0850c2659b40e2826b0f052a1e33e866b00bd293618689ea949745fc1314847820e211a523c597263d11d63cd87a108ea03fa502ca052579254622c865112a123762a18575231650e2465cb8701662cea429c09520891a6e34d88cb10a5222638288dd1111290e3d691d094270d2c3d581cd0326031419382790422165c9e68049032d09e619380c503260c2413c8210940b231442942e5940a03f202cc2e500b11fae17287ea90a70b94429489585ca22522c8c2e50b21222617288888fc3) (ReplayFast.packedGroup 6 0x167c2d2882e812701e413c8093111a41ac2b6847b193a1bf4276894505b20af43768147204a04d47ff42bd928a0d3404987ab0ace155c243853d111a2e941938a331f6e0434348836d10ea3f8415e81cf01c613844338f6129f2209c1ef84ac8dfb01e413c906b012632742b6847b069a1eac2b38487111a2e942bb88a3101a1bf405480b90dda051ca1e88752bfe034c16c80ed2a12409237ec0930f56159c2ab84870a7a22345d2832714661a44b2e82d91f6e435c7f0850701c6209c7b04691869a159c0a880a30bae24a420995ff288e57822ebc6412dad09e613c80790bae13b430fc5670f56121c2a8853d174a13ac0518151138a088c1b6876100e246cc41e86908baf0c9c03c8567069a09e43d584870aa214f45d281570bae13ac05189c508261d942ca95e124b6511c4ce91fc89d74bac15e93e4860b0c9c24383052daa028c0a884eb119e578420945d780f209841a682790f56159c24385510a7a2e940628193082256040868173063a271443a882706da128c0388765088e113c2bb88a90fee0d6416c88df1ed602145e641578ace1eac0ab80d127ca525c15e8b3b0c3e4baa13cc079174a15b4ab893f9015202e41a6887505da034c2768507120e51f20abd3e50ec21d6c903834d0f56055c0e682fd04f116fe23184591a9d09861a686670ce61cf20abc34d0f5603449f292070eb61d84a6782fd03a209e203cc15715fa055c03c82610b7e2234835855d15ce175c42f88552a2e2bda2ebc3330bad16fe0ab8ac884c301e40ab85bf04c21bf456a8b1515e22b941888451090e142427e857711521fdcadc949915851bf648f8261006216fc0ab83270ad2121c2a88ba50a12526429e86fd06e61cac08681db09c204b40a9858923660c242cf8262923f583c2df486b938e5432400c2d1127509860ab8afd0b7e583c243850f02ae526437e872b04c11bf656483332e5a24343fb86fd17e25d4455346fdaea22aca2dfc8010b7e055c03c965d15c22bbc37e8ad5162a2bc45728ac308a221aa400c5bf02ae01e4577965d1002245627f8af885db154440995c927f21bb41768a029003141c2b686fd15aa2c545618c1f2b92302437b899c8dfb15742b988a90fee1bf45688b1117e22afa37ed483156e5c2456045bf8b7e01c403c84870aa215a434880310a7a028c20f46918ad201c40a88ba50aa2141c182927d01ba02740b988130cfb522c92c899c8baf5d4455745bf8b7e13b42eb80310ada055c03c8aef090e19f434886fd0dda1cac40046fd922a2fb45698ad10dfa2aa248acad5162a2c4c48a8ab48d232e942a88487006201e40ab83270ada053c08684a30ad2168c29e84770146519c209806503a218f43208c8f042257d436d467d8aa2121cae493f901721bb42b4806d09d614f4581891e8b7f054411144cf860654b220bc257059901e6a7d807885fb19fc336805e8363105c01240799556064c062855502ae0c9c2b4965d00f255c42438ba5021a2d3433e815d05fa0bfc18093150a7a05cc1d0839d0362142463841b185b21a4457090e715c2133c25285bf1aae017c2e68e0f162220145894079832603146928509155659740ab957105b234d457090e7006259742b48193018a0c9c6998013002a0024096849510ea027417f8d570362025403c4d578ada084433c8adf13ce437a69ac193018a141c692cba5021a19f41114aaba9f655c455585090ad20544638875524f931c62b48555090e09845a68b0895572aacab88071032605442b48c71006234cc8d9860103b531c62b4807103260c9c2838ba5021a58cc0ed809d24b61bac33f8c71249d2aae0a88d35018a55c40c981511a4a088c2b485d7006215540ab8d330ad25234570806501be121c1118b4d0946323c33c8447089e15dc45487f71556359419685cd1aad359616c88de8d232b545698ad1156e1a445544aab958a2aacb5f8ae49aaf1d9c3af923c991f15b44f3847d22323e1c88383b5191d34960a88d251a6b14241114d258ad2175c018819302a234941118d33892a34c620881728baf05442eb4d25aae2055c032806f05be16a453745d78a0e088a0abc1572ae2175a65cd343215132deaf284e299531c648b9495f92be15da64ec46308b2369264dcfe722624464478907a991f1ac407b9130991b000cb1343ed87f60fb40274c878b12219a4bad4770f1e25d487c4c63a23a0f947c74b9f86660ce464346ed81722e7a2ebc56d02ae204c2b484870aa22e9403695c92c1e4fe405c831d004a0bb428380310a7a15b423b89070826401481885a50b3a1daca46806b02663e1a176c48705da5cda0abc6ed02ae024c2eb84ed0a12141c63f8577113e22a48a987f706b2318a63fc45f1b15318e66b8d7528b635da315c6250c56017a5fcc4591b551bb66318bf90dda15a42438551174a141c018853d18fe051c05c84130b4a165439491fc98ff121c2b685690aa22fe428380310a7a241c23b8ba50dda318c0ab83271f8e053c08684a3220e31fc097965d013a0c14051911902e6104c032863d1f0e44bc1da84211afd31fe28389070ada11dc16c90de98c714245fc4c578266312e04a8f86983f0b648734bf98dda2fe424385511896076c60f81472d9a12ba60fc6ed17f2312c11181db0c022e942a884870ad20c9c0a7810d013a0c14b2e82d90ed65aa42cb84ad183e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49240e881970b261ad21aec6b1161217ec1ae45db80f20c6c00680a7047228dc0af924502a2098c35885692daa2acc1ae86c9041e1624038948c86bb1ac41ae8b0884c7057c19f85690636481c3ed875b0ec22f94b5a84c10d3a49240c68b6c8473029c03c9303067e15a451b96d5063615b412186b108f6327411c92070fb618ecaf0826306ca05440af9245099e270a1aec5fd2919097e12f82cc8317141c20440a7814e01e418d818b254617cc1ae85a7240e1ad40e8896286bb062c2f992a3014e003403c831b17ca0d7435a81d10416083cafb833f07f7187418d8e0886bb0c6c1a096530d3a1cf449d85cd0b920b6ca0181472bc5062eb2e80a7001a01e45f285db1566062c04a89b514ea32ec1ae86c907f608349c784e686bb0c6c68d809506ba15a40ae93090082141c200418b801a029c03c8be503161b24130418b80f20cfc2b4815d025a1234006856d014e0c6c68d82db0bb62f9430e86e52ace11dc0e885890d6a062c2fe820d008e141c20345db80f200340538be5063615b42b383412ca61f6c350869d0e7a0b6c3ad84c10dca176c23b4be586361ac43d5834106ce08e416d81d11a6d2db61a0873c936b26d42fe8b089567240c2fd9282954f41a40dd90a289a70cec52142ff99723f7a179c1472805029e17f80790486003418d856d0d6211ec64e87ab0ace0d0490387db05e608e42f585950c824d345a7831b02ba0c241b2812d09a6137c05381fb25322acc2048be52251029e0538d9704210bfe03c824305fe074411cc6b1299e08e24fec1a713fa0c22310c1a90c4108ce11e81cd063608ca117c22f059127f612f81a913f9292e0d3896a93bb0ab455348d98f5623624ddc48717e924ee2e39582926714a49434929a59e4ddc14848e58ace57fa431c0a328e11e7e9d1962d29191b36b2e961510e9199ea2d8b2a8c431d9c16444af890e12bc29c809086f70dec5a945b18c025aa2257c041007a12ba29cc06700d6503a1bdcb5510c62d1213cc75f00bd06de0db84e2825304a46c8400d80f20c6c49e8a7504f2073451e823d067a2864b5985690a7200343c6837b23de25ac525859f82ba1a8c8ea437b82a22db2006c31b039a08f4b598a3d067a14e42b4800d0b3e05441bd8b6d13ba16c4119c9d90466082a2cfc569067a25ac472815c86f705444dd84e2801b0c6c0e68a3d067a14e42b4823d127a31c40a88b6d09c61d54ad3917d29e624cc105800d032d09e6284879f00f20c6c68d892900f21e7c16a837b090e18b418d96b3127a15a419f848d0d9a199c13c448d80360034b6a887484f3187436e86b504f21654499437b80f20b54494831b0f3e5acc2b6837b0c4e18843c5831b0ad20cfc2468d2486f70b5418d893d1aae167c2c984871aca11dc1bd893a9acb1b8c1bdc5fd0ad20dea6abcb0908ee19e436e86b50b2a0744107820b0186065a4b1d62f041d199e33385b10c1a1e5a494c07906361e7c68d807906361e7cb59893d0ada584c4b186b108f611f44e796331aae0bb43c88928919f0c2429c88cf09c92c1e83690b50376414a4b1c079127a1ac46b289cf12c61e7c243969d160e289c1824d65993a1e7c854496380f224f4358879f012a258c4e78b0785da15a418289550dda05440d880c31bed275e3d682fd0c39258e3cf89d7012a29d458389628fcb1f948384d358eaa067c3184d33a1da3dac0de90769567416c86c81bb20dd1e7e6998ab300f20cfc121893d06361ac43cf86251a6a355eb1989cf0c1934d62b68d349a8715b403c8243156634d623d8c9d21bd161e7b5858721cd34ce03c809515660cfc2b482430636121c3cf80ff1a4b076c647d3b509c11e7e24394990ad21e7c3d087551a86183438f87af03a224ccb6a8b4e98e308f4b2e8a4a983f1eec5fbc31516c12f369bb820893774f844dd4b1da756139a4b1cb1d09fa258a5ddc303039e59fa5a6c15103b52c263718dad0d69292e19e831b23de25ac525917f22fa48c42974a4b867a073499391ef002a292a583c0851ea52c0eb2492c695c3083c2e9820895670d9403c46f394860bf229cc5390de60c22555c0251406029a246c48d0de62a9eaf0805e926724cc46795e094eb057c03c4a6987aa0f247b749f989fe35d24e3c45f1a8927162318d5a928b159ca32493b8cf2273c36e862100bd24a61cd8606923f14aca9f48df8ca22982413c32f06622a5237ec727160d1bb624384e100ea49f2366c39b06f51ab6a418b1a8d232ecc4be8b548c3f121c284949889d7030c0d843058a12076c176c5090eaa2c22130d0a91fbe039c7ad4233808a491203cc0792bb906c60d880bd0049055e57b845715cd024e3d581cd0d5901e62b6807905da01e42b6869102ae4f943b2872b0ace0d34130906b0f56121c2a8853d174a024c275861f05b213b42838827046603140c9852509462384223830501a241dc36886cd21190c1653486fd14e908ce5d28327060a175c23b81cd047e037c11986df1776082a0abc56d00f2055c176d57127f21bb41764157890e15445d281568ddb159c3d593e501a2132ca1e42638eb61eac37682632bc21cba37ec8e914ed1bb62c985970b2a098c909469193f214243a88567090e138403a87ab0aa214f4b078ba50d2205cc05184ea8d230c9c376814e84f309e45fb882e8127024c0d98078857b118c22f8d8484f3) (ReplayFast.packedGroup 6 0x16161e4858480f30cc41978c8a80a31b240288079120e2b9a43ec54312751c460068a828a57191c192873d02ea14ac3e0866f040a1cbcade40518d922454028850f10fa01e46528da915ce0cc42a19201193a508c42b862d03661bdc8a88dab2dda5cb2028c87d0e22369c6d480511b551c4643e8da7194a36a41988543140e2e143888ce292c70c445c7493b8622245a48ac6c900f224ec48a494397f22bf249dcae7129a327248ac6c9001a15a443e8da7194a3164198950f10ae45445c28b5f1b560d6cb9685071a321cac49d46c9922a01e422c887d001a2a6c57d86c9150924ee097927c922b01e422b8459122a253457b49158a8201e422c887d001a2a6c542891506620c3c9058a5f0aba2d7c57e487d80f2218657f8ac88e7b0c940ba87c28d5b003435646c9866224ea356c861158d196e6859439187d148e46e94390cb6148c43e466d810e257a03cc73d0d5a01e43368dab28c236a2336c0790d5a06cc36440798e7a1ab403c866d1286309c6598cb10aba23724a1c54112c6250c2ba855d0b3e2bf24b1cde5102a31aa336c0790d5a1cf43368c271962238c54d466d80f21ab439e83310cda0c4449481b318d2516457c494391521fdc900466d836619b249dc65b293524a627f97588e7b1be435680791252329439e855d18b20c3c36489eb129a369239ec73d0d9924a603c86f90d5a15044948c27102a32ca494c541125201e437c86ad066224ec2ae857511521fdc4499751186a252cafe8c68927731b457e80b313da2642494cb850df21ab403c8541167220545ce46f996be5772356c6f9001a1ab4564486195a6237453f47118f5615a424385510a7a4fe49e780d08df3352c2a08929129a1504aee807916be2b2437c87070e222184b2e4929abba2d7c64b8d5b0fd2358240fc81f16f51c8e19287230f810d6e9fb835b11270c3c47b481f96ce2de43cfc4ff0ecb15744a1463b8ebe18ec41288a90fee252c8a58c428c77252c62f46378c6e18ec40a86cd11c6252c701463b8c7651843afc94b18f51d562a08755061e02cca8791f710b2148c43d8acb08491d56a398b428e7b51cc5c8472996be059a349caf715361a4c57e47119a9602cc62446ad9abe1ab464b46f99aba3584682870729051b364a58dc48d93252c6d346b58d6a20544a58de28d6b31b46208c690e6a35f2356cd4b28b2312231bc5430a8218da336c94b1bc118ee4a58c788c6f252c6e145dbae562bf22cfcde518da238c6d544eb87f64cba253c60f146506660cc8049008a28ca1fdc03b16b90fbe3f188b8867b07344fe422f8ace57fc3b2822e85ff141c93e400d801a01e4159c15f14bd0abe19f8a0c852b54ec49442398a1e584a0fdd45303f5083e553905a841b0d9487341fbacba58e4366406f873618943aa8606801b01e4006806f041a083c0fd86791b36224c05e833d047a073418d86f901be0c2448d96b4841f01e4037820d14320cf40e6800d063615a40af820f02a208cc33985db04721304242839b129e565ca46423994864f3416d420f867a47bc2cf896a841b01e4006806f047207ec18d823d1432083410782af052a253a157c1cd0352275c15742958636073410684d3240e08f42d394fb22fa1ca4b19420f8ada01e4006806f047207ec10681510ad2286419e823d039a0c6c31b847d057a523476e82b2841b0544a7d8a19067a08f40e6831b05b60fec4c4866d0cfe0824a7181fda66a168a0fdca19067a47bc4b585ff23aa59920d8c1cd2c9207345818bcc80df01bc03c81b12606025419f856903f506c60d8806f00f20c6c19f815f06ce12340fe8a3705fe06c403c831b067e01bc107848d03fa054451b86790c3a0d9c0af85690f3e121c14a91e708220384038948d041a1b8437290a90bf65744a5183ee841b1534213842b041a4f249df84b487df41b484f90b9213200ae0159052841f01e418d81b1067e0d9c037815f091a07f451b820f05ff58ccb4f82850231083e2b6847d057a42a20fec56902ba3e7c09684ea836306c4107807900de15a419f930303f70574513969e8363083c03c824300de00342b4833f02be12340d8825f014e0d940a882ff03f64e8cb16850709cd07ee69985a9094e0fbc1fc81fd03f632da17fcbff09fe5892131cae92055097e2318b9683630cfc2b4815d06ca04b40d880c313e1083e03c8243057a15b423e80a786ca437a037c2ff02a208e403c831b1a860cfc1b3815f014e00342ed806f26061ab417f80791a860034053815f047205442ed806f0b4e5134b0c820e80df0c6c19f83672d6a097c2468a37248a01bc36e95f5249101be339941104c63034181858900de0b3212fc6e30dc2474c2e3862304c6097c26042ff847201e418d8d43067e0d9c0af8569014e5134006965d02ba04b4b5a81af0c764b1c9bb80950d5a0bfc1fe8b07041f59d45ff84ff041d18ee03c8d43001a15b4130863b08ed1ab63d48c212c6e58f438882770c46207a31dc31b067e0d9cb2e96b50ad2057409681af1f3e0624b228bff09fe141c85745db8ada350c483847721510d7627f8bb0852b088c14a8b4c84c71d7c3b389dc8473350c2b6847b193a42a2107c6ad1659029e00680790636029c51b823902be4914131820f0be64d6cb5b420f80f200340538a370472098c358831b02be054492285690bb6169c1ae86c9041e)) (q (ReplayFast.packedGroup 6 0x13fc2bb889f22a650e432d8a64881b10345294271803e05364a2805080df2de45188ad0803f007c0ab801f128609c400f8b09061e150448b806f029a0c3c22c8abd2b7221648a99439129a289a0a6c45915f101be2a0891708b204bc57c84510eb2143c0ed401f84e2007c037814d084605341878424884707a46ef414d801a31b2037c2710a8253fa00fc271001a150400f814d0b3e01bc35a8755065e34ba037c59f0846053400f8271001a01442b6965d025e034c06f806f0ebe02cc407459f829a25342cf854104e2007c40a800d0c75167e2a08271003e205441288a90fee5afc0a68423001a01440ba8c34829b007c138800d029a167a00fc42304e200342a085a10bb6007c5488ac3061e0cbc494894d1625007e2ae857511521fdcb5f801f0c4257f453d45db8846014413885a1001a15042b6965d025e05d406f806f0b9e5cac4a58b128b9f0c3c1868a7a8b43003454784258a82176a211d75704e309c40ab8271084610942ab87a9001a15a4a37943b0b9e1a1c31e91c4884b108c2b684250b42059cb7e80b30cbe2ec427f87691659197e0598541104a228c40680ef01a659745cc879f16d51686212842304e215b40b396fd001a2d0c0068051104a228c450880d106e1fcc40c87f1167a085459f8aff00b22c5a212c42304e22c1c52d96fd0a82299c2ae857511461fcc530865514c61b14528442384e200342b68689084609c40068689019a10942d0865b81662d747e745a1801a2ce2212ca53084a15744e685231629109646e8a648847057c21184250166148c6b886551c19109656a855d0d59108e2b6800d0d12313caa88c52881b44bc7e391b70ca22d02138c27113e2218215cc45914bd09c62d08271129a057c15c879302be157446e8d5e857300345fa42718b420ae435b800d00a20d242a0865b02be2f3432f8d0d1aea2b544fc80b30aee1da444f88a31142211443d880d10321fc4059855702be1ea42b48487111a14f466b840d0626094421284230c92344c37b82710f061dfc51d87372e264bf232fc541001a0ae42d0815f179a15742ba88a3101a197ca8e854102be2f5c3cf8bc28cbf2b443cf8ab68cb7003432f865b02be1e4e6bb8ad50166148a32dc00d0a8215742ba88dd113e454c0af865b0f3e35ca32fc65f02be315232fc5410aba15d444f915302be196c3cf8c508b4316844a685a1057215043e1881e8c4329f43cf8a8c8b43003406682b90a8201445bb82410b42188444f865f0ae918868a9943914ca02cc7d845a180a218845ce8699048200342a0856d0aba15d444f915316662d0459885a1062a1a3c3dd86490ecb1b848f1862d08ed188600686210cbf15745ce46218a82188446e8baf16e61e7c5d9462196862bfc3b242b980a215b4b2e812f01be2f940af8bff17f2197c037c32b0aae0ae4a3786a30c4206a465a879300de11dc4b0465f80a200340ba965d025e0cac2ab815f00a2037c06e800d0ada32d416f81731466270c853895708ed05d6195965d01be037409785690692204c12b865f094e183c20b809d246201143b3817505252ffe2ae8d6097f3057c00686ad0a8215d4451880d2cba034caa78bf582be31225f2cbe50ada059c3e1c7a90ad2153c3e194550cc62cea5f2c56d02ce01441208bf52cba037c5ce85410aba15d444f88a317ca203446e8a652a3a2caa5fac2d32d660bdc6514be5848200345298aab0632095c1678b17039658c248bc55d0666245a5e6cc5518a21e7c61f4b7b82e628ca5bcd73f15a52db61a1923683974b3c0e54a378d4628da0d5c1ab046924feb628a328b67155ca1d85b30e79197e3d4832b0686095c18481d32462155c0d481a70cbe05d4253860f0cde24fa5b3c30f18f9086e19a819d04352896b4180248f9b157451287cc96bb19549ff4b4d82be2e42513c45915f51f0e18f87a90ad20cfc24388a50a9e46443e1853d0cc6104c05180a52cba4f4a4b3c46312ce0fd2053c72b025e2502028c05102be2e1451380a696131164583c00d1509148e2a0852295ff13fc59f40a7814e01444f3c15f169523ce27e8d9e814f23cc4f380a700a224f4583800d18da51646f248f38a820ce447989e7014e014449e8b07104a00340af833f019a2bfc4f680d3042e59740fd8fa8960f2bf4006855d150a237457d4aab9682454c55547658a822cfc3b28b329607229c53240a7814e057c02840a7814e00340668ae9001a297c4f68fca814f00340288507014d2bfe451880d14be27b407740a7819a15b423b80a714be27b47d64ae989fe2e62565ca1516892ace339958495572e64a2d8c3484c7098c7b546458c8a104a553c5ff2bb52a0e39381172d2529d61b285a888a3114422c8ad8836f06dc2704a378c461b8a4f3c9e7144f01444f8c4590565279e028815f001a279c02880cd13e215042ae8575114620340068a5f13da03cc4fec085164127c64e68fb106ca3f024f6c0b3167127364e68a668c8b191418449578a9e255a4f3c0510ace1d5a4eec30f062231824ebc115133926d62c48aaa89270c942494677837219da010c5d300410dce29b83728ab334d431a42bd857a279a0abcc9d02ad0a1e1438c8c899f0c84267433b860615620efc33b03bd071600681c493230f7c998493b80ca4b1a2c5c23d2a8d14b62db858a86e714b41b94915860e557a364c61d2acd) (q (ReplayFast.packedGroup 6 0x95cb0495df068a57841f5936f025604942c495450a7605444da4175803e21fc5648825113a45449fd8d05064e0d140ba81cd047e0cf619e8a430ce61304242953682eb325c668801f10fe2b24279854108b20ce4a0c906b1abe05d45e8433d847e07341a283271a2e187405c833d061208c406f891a82170d4c00f813d08ae209444e889f22a2454c085840d114a21fc9fd854109e601b468384231a1637e4a81440d827a007c43f845708b213cc2698bd082170d4c00f813d10fe13cc2a0840d021601b42118b9f2a05103609e845706a61034a3786f7003e21fc41288a10fe213ccb5e8d5c881b04f400f840d10fd134e04282df1415115e09e8ac886f726c43bf4353abba04f609e82328573048ca91423382be2e7209ec15f027906c63a2942c82eb15cc44f9153062a18dc3dc413d82ea0ae4291813d14be15042ae84f30ae6228c40681b12a3a2c820d8c54103625bf459f41b1863e1574279857311421fc4399967d0efd05d609e852309e615742a08573113e454c0ba845914a650e453241758a4615042ae84f30ae622748a893fb027a03340d8817504661a241a988dd16710d4e32d8b408467148c09e82330aba13cc0d8835308ae0904b59830b05a615042b682cb0c920dec34786a30d3e1f3439587d686f709043b243538482157427981b1067e0dec18c82cf06a6115e5a080b30ed22caa1a9c257286a15042ae8573113a454446e8b3f0e66226c1a9868f0dee509c65e810f0b465224012437b8aba13cc2a085730362227c8a98aab114e02cc3b48b650cce2eba119c55d09e606c41198b9b28b22ce2119c55d165e229c5aa41b19606294a09ec37b0362148c2ae84f30a8215bc44e915127f604f422b8b6b047a073418d84d32dfe08cc347889b173108ce8f7894f046606a454344578a460dec09e854108ae1fa45a544578aba13cc2b7889d22a22d44b1496fd175504f61bd813d0363115c22c8a60827b148c2ae84f30a8215bc44e915127f60dec09e81b116e608f42ae85410ade22748a893fb113e0cfc2d08d2916e2194451e859e8363150469487e9168d04f62ae852309e615042b7889f06f60cfc00f856d027a261c0d882d3041619245cd859fa2a615742a08c1f142a2d6a105c987047a073418d833f1b362764119820b06120324b60804526ee27d408c847b138506c64c3823d0b3e157427985410ade22748a8831b03621884b0c8b2a8c4308f42ae85a116c628545d5413d8a460dec2cf855d09e615042b7889d22a2188409e863b0d222eb209ec2d31142206418d833f04ae577caf083eb26de046c4ae8107027a021458c897b164d18ee2ae85410c762b2c5a8463b8aba13cc2b7889f22a622748a8833912f61f4c5b08bf70f722c9c31bc56f114220644518837010a59b44db826b042e0702310c55d09e615042b788a10fe2206445187f3106e203444e91510c6e25ecb1486211c0118de5a88b5300b22c62310c9512c522eaa2cfc55d0b3e261c2edca6114ca285452b459f8a8229843f48a5486f70ae4b2c85230aba13cc2a0856f113a45449fd824306360cfc2b6837b0b3e29645b985a116e22c6c0d880851f0e5b847c745a1839a504c44d82e10d1e0b2c11b86490465167e2ae84f30a8215bc44e915127f6090c2cf8b4716360ce404287d32c42085c4af459fa7f629621bdc31b06f60734269859f0ce6130424281a9129d167e0e682430636366c11989951a350dee4dc855d0a4613cc2a0856f113e454c44e91510486167c2d3837b2c522ca404290af21524e0c7ad459f94aa58a45314523803e2bcc0e288cb15e62094451880d15e61164079808516450796189817d03ce079405482f1127d138616887192bbe32f41f586032465108eb8187331a1110362798d5d1abe334439988e8845f1b2ca1d41e99abe50e4624417596e62374599414da5561f14337866307d501461888333100a5c2449c885922a2454c3bc972c803f01440ba946d02ea0534a39801f084608bc0f48333065e348a0f4c01f045e36ac211801f02ea053400689dd06aa21648a9885722a207a4b96872b081a1bdc5f98da8845f187c0bac14d045e2d7c270822f003e108c0ba800d029a176c291888d0849148eb37885722a24fdc68c422f884613841178157129508be27084ff045e007c2118569029a0144352872b15ce252c47789070dee36a447489d719c5138600f8da6845f007c00684e1084505d62b4800d084605340f4801f00a259740978523045e176c2cf84ff0b420c3c212871102ea1fec62e459facba037c06e80d30b3d176e4a186cc8b430cccb37892910ae4544b96872b15ce0bfc483459f95da2a744e0880e8a470034211801f240e1386270852315e2250c31b452389fe20146d444e195da370c62f8dc5153a11462a18814884b0c3c1868c32884707a400f8d4a881b15a424385512c1e1424b3484e1095a044c9d282d70f3909c63f6811883d3057c0a6c01f170901be2a7949d0f7d007e00f806f029a055a037c01f00a251b4138806f081a108c0f4894b1bb5108e4a58af8881b1034037422f82a20cac472822f045a417416f440d801a252c634406f803e10345af840d04e215b423d800d0d12108c0af806f016644bc29186551ae1108e006815f18a64934627440d801a09c42b6801f0ad2059c3ab80cd0ada11ec344840d1732) (ReplayFast.packedGroup 6 0x49600f802305ca032444e915127f62da40118019003e0b945c780230192227c8a9889d22a215745c5897d07ea04941698175166e163c5a44175a2a6008c5c583f5003e15b459b8a5d08c62d24105864916b20c54a6f4125894e0b3c59b858b1691006601180190bb605d42a18dc728e637140af8d55003e36cc1ac885f10aa250ca044019854a176ca3985db054a057c011801f02ea2b342798019024a32441bd8c032a02048c663437b99d223ac68f41258a3a146c68184232ced00662ed82a50046007c56684f306f610943998019024a2422212c06d19d22bb4b5f885f10aa2a74a82437b82be13cc0118d510e660dec476885510c25022152c1750a860a920d8d3fb024606c2152c0231b5109d613a952282eb007c01181751b66032445487f70c420d646aa41758bb618740118175084a57f431b84f317da1ccc3a282a51a3d18de31d85da884b05d4199855d004641ac2128a090c7505d600f8acd019222843f894730046007c56684f302be05d46a8461d8046007c30e8637098236ca31bc61d0bb6008c00f86370ca22b342798bed0e8a21aca988d208ca30ccc011863b019222a43fb96bf239633aa31dc01f159918de199855d0c6e13cc5f6873315d6370a31bcdb100a236ba310c15f0bb518762ed802302be352a309c4ff0fdd176e0118b848b430a1c2cfc1d30049129e5c68b8f098a2d620ebc0d10d3a541c9f2834d0f561bac3788c210612075cab684a68b130c6c4d5433d847e0d1419381cd06790bc6190834505a2095ca138cbd051a5784aef828707d60bc2269c89318890b1e301809c82171d4c1638b05154e5592064c55b12b5008e064810b16be008c269801f05c915061a68a3925d51386190954483d30cc4ba840c9aeae008e0858541003e008c22c80c909c221fc2ad84f30ae2227c8a9858916be07a22c4d5dd09c3042c2b5801f004603243ab82e50ab613cc2a084590ae2227c8a9815f167250e45cd40a1905602840eb84a7a88a4baa249d4cf0d5e17fc4cb40bf8016002405f84a68193032424986f90215124e08580230a82071427984590ab615c406488a11032124c2b5944109c1124e0648023092615040e284f308b2156c2b888a1103213865e882b91a0909660918258892757740368d5f038a35742628cd08193042c4d480c8881b048c39c82588193057c011856d019211ec0e284f308b2042c2b5840d0cc244a43c690de881b15040e284f308b2156c2b8856b069a2e645cb84e11641032618d8023038a13cc085824313564f945d4815f0a82071427984590ab615c44508819113e454c12181c509e603244618b2105722daa064cb9b1732516c5ad40238046042c00f82b315e613cc52d8b5f0a822bcc2ad80c8854b095c08a849327f107c60838113021a04fc08d809c819315cc44f915316f1008e01181f101922b22145c33512d1083e19087ab0e3253f438a866b118d03260af810b06820c843d5801f0ada103414581cd047a162c51e95ef2a3e09f4364820908f6055c4c5935b01922944436820e8517007c085854115e613cc2ad857311421fc440c889d1092296409193e514a21cac1528141051606f416a80b521d910362a08af309e6156c2b988a10fe2206444e884906822834a8393e50e562af409182a502822944145c19d037a55ec55041f18046042c3d58541003e07c452d832715e6156c2798573113a22844248819156e2aa4091813f0ad6041c2a8814f05160cd454b80932c8e50f4068428b8246576445541f1804607c40af840d0ab608f418d810b2a0e176c4fd96b483e3057c00f810b00462bcc2a084f30ab615cc44e88490ad6198452a8a5914a21cacb08402382161eac2c491610b1201b4aee815f0216162419082cf135610341a3801f00464f944e480d08047042c19082cf13561504279855b0ae6227c8a98257068e1eac2b595492a8a2eec2d381f103da0a3414586f7094a12ac011844f0b3e237c3da459f961a2c442708a768b13042c00f858902be2bcc554859f2a922b422cfc4c516be2b4a2c4c10b003e2bcc52d856b0eae55245578a63098a2992270c8a10fe2228c3f9861322e257ccabd410b8216007c1a784e110fe11642b7d7252a09138600f84e10215148e19888932ea230f2270caf309a71504260c55b09e624920e7c257068a219c0e783212bc2138222bc51500f610221a9c71906a65cba206c01f15e50bc6508936e827b0c340be8deb05e209b2085c13d021635821a9d54505a218fc8d795c082eb223ca374125a8de1fc4aea410b827a05d41a9810b024a51cc2064125803e04f443f817506a6042c2068d5d0656155c41288a10fe213cc092440d904a227c8a981e882eb0d4c085801f027a21fc6b3854109e615cc44f915316f205d4a398ad082eb15042798573113e454c5bc832b0aae22843f881258e66379c3bf410b803e04f443f8d6706a6042c0ba8ac9104a22748a893fb081a341419382d104ae5824aef83452bc20fac8e6923300e6049450185892a8a219c0018682881b04f400f887f09e60d4c564882511422064451880d08b210345e880852cda1cfc490440d86a6042c00f813d1ace05d45648825113e454c2068bd5177e5aec5ec440d803e05d443f84f315921164042856d08f644a47c38515012905d600f887f1592209444e915127f634140ba832705a2)))) (q (q (ReplayFast.packedGroup 6 0x5414b07887e82e307140b7c4f30ff505ae0b5816f02e201e42348cef0aa60b4412b87191952358a234c16b02de05c467f9531175905c61a7856d00f2251c679806d173505be0b5816f02e22c341b48ab082e305c457d4419aa722b8a0b7c16b02de33bc6ee8369982601e20b7c16f00f20da46428c4716890da603c8c13196105c603c834f0ada251a0b7c07902de0d3c2b6894719e505be0b7972509e6304c06481e302e2452c42d88190572244a0b8cb732a7234520b7cc13069e21fc0e2816f11521fdc8a584d282df078c609898f1b1105ae0b5816f2a9232043d8856d100203f42798171066654c45ab41718ab624ba0b5c16f0662552403c84150a861ec43ba856d2402293ca4d885710b2217c8a8883910aa03240b580fd100233d20b7c16f1a5201e420a816f0f6215b432880fd02e210643478cad17e2215c41f8651038a319c10d8bfc82e30d3c32881c504922fc442c832f06221e943ba8e9b02e211a41b48cc288d30d3c32881c504922fc442f885510b220e442b91510a863024197949b02d62c3cb118c1a82df05bc0d9856d0f6203f410cc543098105be03c8415192a05bc32783110a861ec43ba856d29360d5442b885910be454441c915310aa2fcc06480fd1a5e05aca8684fd131e32220b7c7b10ada196c0b7821886d3157419783110a86526cadc8c092d2216ec42b863922a25cb437487430d35086619783110a861dd45f8949b1812215c42f86490b76454442a8cb30aba21dcb48972d0aea13f434785e70c721ba422786db0e0a18b446b898d0fc105be327832f0a861dd403c8bf1082a526c604885710b2217c8a8883910aa05ac0b78b9c83c713f44c2416f8ada1ec42a18bf110be2154064960f01f905ae2dd83110a8615743e9972d2a1a15d434b86950dd213f438288d711b61f84462888502de05b40b5836908d2086407281e28c9f332432f832f0622150ca4d95b91812215c42f915110aa150c06481c519020cbc61a85bb0eea193c67a855d0fa65cb434b86e90e0a235c4cd87e08cbf1ec42b6865b836603f4328c55b065e0c442a18a08801f159c28491d90ea21aa4376800e8c8f1d8c3ae81770c6d0df685a837d1eb518fe0de8fd28c77103cb4c4637888e473c1c689788bff18bc2ff446b85ee11aa113c2270ee118be3178a6906f518be1e183cf07a23dca310d0e91ece06f4839461d9f06555c1de8f788bff5d2c7c045db80960e42274cff909d23fbc09b8f1c894f002408c41d78976130c09f41cf839e0c9406884a70d42075a2e1d06d28ba42fa2dfcbc104a22f222d9c2cf04ae5c14317963b0bea265a2c7c48711b11636b428caa8b1715a41b544f589ea1e02295c44708920e3c20880248a3745acba844cba5920b320ccc32b0aae50fc0cc44a78fbe14aa155c333055501be243806e88ff1f743ed93dd0bf6533c3b784cb292d10962a384b0827b041c09e4347868e0e8a0ffc25103fd108e12b829286f7440c89183cb1f050d8616f8b6d05b90d1e456834686a75c3448889ac868f17f48d48234854b102c2fb84028417432c7e0841d21bd0816193809283ef2e940b994170049075e9f281d70edd06c6420821a82eb1ce409184f30ab6452c05f88570a3a456203cc079114a008c6d48023003207dc2b6801f01fa13cc0d881750a860324450881911521fdc5f88ac705722f3a0bac4f30ab634846818bb7062222a43fb88f71916541c0ba41b182be082a03cc07903622d7c00c4079803e06c456684f30ab607dc00c8023040a01e46638ceb199e150c18889ae80f32b34279855b00f2048c152830d065e283c90588570a3a222caec84c8854b2b3427995b7158e032445088192a462f3a03ccd211a062aec2a183150ff6482c68e950700f108160af81b183ee0064011801f036221fcaec82048363082c00c856b0361082e01181f7003e15b407e8a5d2cea0324450881909e62da40919523163d08165ac8b6910962dd20c3c5c3030d07de2ed806d0bb600645af80192a921884011801f10fe07dc279855b040a36a42ad8543017d08166e19725176d07de6678d51098a354a0e7c64701a24f94350875d0b1a081439141b18eae00620d6c7532aca2c142ff8257068e1eac23f40bf89fe249200cc0bf0046007c6d981ad1aaa00646e084f30ff62bc20d6c023169a02fe00c8621017e008c00f887f09e604940bacd1d1a061fec55d412589e6157419b874503621474a8140bf803204943d485db0aae0cac05f8175039e0d4a0bac0190c42008c31b8175035a13cc3fd8ae6835b339cb5f885f10aa055ca8241758046352a05fc637024a008c00c86210bb60cac2ab87a9287651bc37b834502ea095caa2863f0b661cf43de80bf03ee24549718a33159e06b4833417589e605d410582a518061fec55642a58ff62bb2105cdbd1806339a0bac4f31aa22b1c39985bf285504960118019003e04942a18dbf1b6213cc0ba95b70ff62bba0bac12502be59d2092c0230032007c17280c9113a45449fd812502ea082c6948d2106c2340a105c023019222a43fb820b0046032427982a5114220641b0806d00462b1c2df84f30ada333c2628d5108f644a45e785152a46315cb3642a58aba353c6df833315d505d60af8125803e008c00c82e5019222a43fb84f3024a05d4105c3591aa505d60ba836116e905d66a789630f8d) (ReplayFast.packedGroup 6 0x34ca085cb3911022e6a07ec7fd2d0d028629b80a0814f048c39c84c88143153450e84b48057029c9f2810b0142003407e8319033a1624167834d04860eac3958079038a003427986790ada170c85c909f215e146423783832b0242a484c81890055028603c93e50ad603f43d580d1014205aca67864123ce5a82050d3e501a215ac07e8319069a1eac34e80a101a21eac0ef85a726c22fac10740a181421cbc0b88d1b0a9a479c2438727071a569413f84b4835b11bc3144171863203f49f280d10d3a02842fd856b02be0d942f58beb02e102862fd834d014105c63d591e70eb61cbc20886370e4e4f2c063416b8926190c0ef40fd80f203442b5866102d60abca6786410b2a0d343d5815f13c617aca7e944111c20b5449e856d01fa13cc38f96d1052a4df414884950fca2c820b5c0790ad61984068834d13c617ac123834d13c603442b586610e9e480c16a815f06322facb8b86372e764dcc468410b814e0144085856d02ce0c8c0b58171001a06761a680d127ca533c2fd81d1105505c62b6816702d60924191856b069a1eac06893e5299e17ec321882b20ba007c0b8855508fe42ba0b5c7ab0ad605ac2b68167033a13cc2ad8d5d1abe0c2c03c854318924f5444e889f1116454cba4806d27f2045437b8d052d961ce409195a8833b15b40b3816b01fa007c65f856b0f564fe40d691e701761c9c4f44171803e0c8c27681152d3e0dcc8f3410b814e01440b8810b1a0905c602880a70436092c0b883a50b7606742ad856d02ce244c03c84f3024615cc0c9845d114116ee2ad821b049605c4179819d833a0a5c470906c8a472b246ad8d5f1bfa31221d2c0a70ada014410d8171036603f2179ca6b176a2f546fe8bd88437552468281b30b321c742b6816702d603f406883a50436063433982f31565086e3478ac917a2312427982b9043620fc40b43a58b3215b40b38beb2b1a09142c9859700f2031431b42338e722b0a053c051014d07ee0a89334814f229405381fb16ee08ccb0782e5024a01b468242338e0e357c2a1855d0ae622748a8806d164907ee6b080a782be029c119880105aa0cfc0fd8b6b2c362c82119ca5f05ca13cc119833905aa0cfc0928523055e2ce45cd8b6b0a86540c064872b113e0e944a091532bb65d2437b90508a470b94279855d0aa6148a053c23302be029c2dd82e48b9f1ccc3a28abe814f2ba45cd8b990a862f9c84b80a716d516ee19c85bb0192150c5cd45bb913a4544a098b988a47148c2bb4553913a45444be8b9687eb298453283f514a5148e23189cb0ae5134e29d967288d314648574459810e117c0794369871e0e344ef420f8c8e4f920e7d335021e040c8ee4171864a0d3438c820f0f820344515892c82d71bd40e740bf861e59aa028c05102e23202028c05102e22a6a028c17102d6014405f8cae86b7118c65640bf89fe0da43fd8cac80a305c40b58caf00a20c2cbab405180a215acbab8cb1184e238c2a1834f0ada329405f83590ab6216443f915306b62fca028ccb10a860144659417182e22abc0b8845902d633c45ad834f08d221fc5af951319e911a60b8845902d611a467844c18ad20cac3d482e323ce19ec4f74469803e13fc4a587fb08be33bc0bc8cd888b305c4557817108b222a43fb920119e511660b58171066233c41a78cf30a864f5443f801f19e6293c0f186f72c6633620b8c8a502e110662ae8afc86d30c94392967100f10d5e01d925c82eb1574636417182d605c4bab830b151e2be457d83310a8601441a7856d06ae293c57e885f0dee15ac42a93d510fe06b400f417182d65d5c0b881c50ab6003419881750a860c448fc8371241611646f784f127fa1b046d34171866215b40b880fd0ab605d42a1831123f2526c527920b089e116432486f709da13c49fe8b891b4d05d60368de102ea34b20b8c331069e15b400f856902e2293c1adc6f7035b121cae493f92d3e00c4b654171835a0cc400f8cbf102615a41a7856d090e57249fc969f01760b9c018831d23ce5b2c20787130e4e017c1d0948d0ec205c47018c7f125106b60d6830baae201e20d6c56d035a03f403c833100da0c2c2a18311240247e44028859089e13b49fe915311cd0c2ea8982f1824a34fa0d6c01f0ad20cc41a7856d090e572403693f92d3e00c4b6586f7149e3784696835b18d505ee3a695ea82e30c445b3416b80f205c42a9817b02d64bbc549416b82f605c40b5807906d253ec198834f0ada173c1ab885722a225f43948ab482f705ec0b88369190105ee0b8807929f60cc40b5846302e20d3c1b4817b035a21fca8288a90fee543c2918b5f166106b60d98cf482f7118c2ae884d13d6192418591ec82e305ac0d6854302e21064549846914f2071432880c9152a227c0bd82f088d3150c2b6941f07ea209c47f880110aa032407e44198a860cc4900941f10be215406481c5150905c60b58171083205ac0d685430622118cb9582ef069e15b46158c230f560d342b595dd0646583c07e8651184a0b44b3d441982d606b423182ef069e15b419891f9038a30d443f960f02cd06b6679816b00f21adc2348aa309822c5420c81c5035a13cc560914b0246299442d819308bb20648ae441980f20cc42b68a8f06ae217c42a8a652c1e03f4a82845d083113062ae89eb151e55c4532446982d6118cbab9725069e)) (q (ReplayFast.packedGroup 6 0x145423e89da84f70c641a48257286a0a3c1468cbd0b41098e19294a8846f153c2c540118022059a088c34900123334993815d06060be4294816702225b8c149422d8776446a110c34904fa512c942421f9f1a3cac2618f7a824b2ae40928ae4843b2f140928be8835b156c489857311521fdc2ad835905e503f619180dd01be183c07e412bae0a56ea013c62527ea17e411d401f84ca00ac013801f035a01e411f856d0482059c191806d05ba5c5c25c95070eda59549fc8349197e168c05d812b0a32087a095c23f06465c5c65f85a3069211bc1c1821d1266057205dc0bb197e08fca6681770d9604aa10ec38308de08fc191971700da055497f9681027e1b3c20241ad80f20874036801f0972099401580272a0e1db40d6421f89e6439a10ec079003e099401580272a0e15b40b385a709721db4132802b035b15b4279965508d211bc51b8177035a1712106c59f264d06ae35181aa841301b40b3413f86920c8c65f968b06765c5c2d1809d020208ea095c14713260a9cb2587fc804f01e4132802b0256037c01393f903f60b9a013c56d027e059c013801f09e6083209fc56d02ce09940158349004e04ac10f8319279a08f4452822901a2089400f815106ca4cd416185a3150604fc1bf90de827f12e43b6856d0a32113c1fc83e1027e181c32482ce825704ac03c41fdacaa017a0e5cd33272216a2095c027003e12e4132802b069215b409580d127ca0884354882b06460c640b3412b804e04ac0af9571049904ae013801f04ca00ac1a4856d0256057429985350396059c12b8319043a0b0a0e5c265005615b40b3823d114a13cc0e580a903bf0dfc2bb889f060e27f440841cb8ada5b44324813f031f113c90482bc827f13cc2bb889d113e45448a9813f0a861eec1708317167e504c5a1413f89e615dc45187f3113a45445d993fb05e22f2c3628d3c8257063c0958257004e007c132802b069215b40b38319047a0d942d984f3039604fc93192ad050e077c14684a51dcd04fe12b85c30c06045c9b58003043a04fa0c7c01f004e15b40b3836509e6439c00f84b90ada059c18c802704ca00ac11e83652e2e04c40399681199a511406392ff114a14642f583f9027f34cc59040ed8ada0eb44f28c0e804f03b4013815104ca00ac06f93f9266a0b9c03c402781da057c132802b069215b401395c900da099401582dd06764c9cb248262804f007c25c856d04ca00ac076815f06460d24ae4806d05ba009c19d9251246208c4297823681db577400f84b904ca00ac1a48319027e056407691e927ca08b4354882a81db0c64132802b069204fc0a8836701da07343648989041209940158079018607f2076c8a5063209940158349027e054406f80d306ce169c99a85a3003e0dfc03c801f09e6045c99a84b90eda0994015856d0aee09ec44f88a3101a063c054830713fa03b20c7c519071e153408b818f07da1114295863b13b5063e08b8349050609cc0c78a2d24621a1209fc31904ca00ac1a483670b4e007c25c830b0f5615ac8f493e525d609dc354872b2afa046c666951f24e20654149810709e604fc2ad88171032222c45084c90a3a15ca185c07904ca00ac1a4831906ce0c2c0e686c90cfe4f34325430b914a099401583490b4e007c185815d0a660da41bfc49504be049452c436989e60994015856d0aee228440c836900f60254789814324125b4408385bd12c90da62798577113e454c1b4973b264e074c063811716dd0da67cf83f4861712e497f9445199a031c7cf8a5e860f454c1fa427ba28640248949035098611f40998c6284ef0c0c12b8540832332fc0b34027860628e200fc493004e0c2c24982650056009c1208319069215a400f854d202a169c0c880dd01be05442d79335012a168c08b85bb071e200c393871304ee0a0c2429231009e017c13d86e31052202ca46427b84820d242158439093a478c1839558832315342b483492cca06440968095264e0c1c0e991e710ea045c1c788030e4e1c4c1418485009e08d421592970dc5009e013801f04f5009e013827b914a0b92013c265005609ec01380dd01be16bc15e809504ca00ac7c38151266a40c42d18117170d014e243854d11b2103c1b4402784f615a420a84930632099401583490ada59940c88031012a18d415e91e71f0e44b47f3841100a621d401385bb071e2904268832d220e44cc88c85b706fe17b4946427b84ca00ac2b6827b01ba037c23e85af8a0e5a7c2dd862884f7124c18c8265005615b423e8191890e0d24b328127025a15a4283827b2c6616ec37e92310e26017c2d781908c83104443a452fa79a14ba314c10f004916f62de96988bd70e0c2e19209088e103c52396990d0a276c2c985c7022e043c32e86032b15179e40481a48b87074c98a449384ca00ac2b6887f003e124c0b345bb890e1c3224acddf08c62bf2249c349102632fc2d18be110e911fe2cb85930ee51176b4b8290874b407c1b2902a86170a541724023882a008a13dd69f04f658ca167d3ad00bd06de8ca81b685732a14a0f8afa855f13fc5d04295aeb601e20fac1f503e6111a028cb4705722c62015c02b13ce00ac0288c96848f15b4a9e421b8ad2479a0e8c7ab2ad6074450b419d89e642ba015c02b033a2d6a107c46319dd0676015805102be33420b8caaf08be33620b5c5a927da) (q (ReplayFast.packedGroup 6 0x357a0cec5670f56479c0298c07033a467a0e8c3311925067608386f705d1040602895dc812700446784051802201440af8b5a80a315ac02887a300f10146159856b04ca01440ce87ab00f2057c0e8893d2a92198490180d105ca16b4080831b047a07340498a1915c2591ca2387872d950406279855b0201074603c815f00a20acc2b58265033a0d043d581d1063607140e6809309e6097c2bb889f22a607842a183150f721eec37b864913b2030c05e81fd2c8e09c4b6541fd84ba0b1a0f0c07902be01440ce825f09e615dc45087f11032228c43c889d111608f40e695ef0486156c1a08baf04c22e0c2a6838304b22dcc0fe8b2b01521da20e8c2b3033a07446f084ff04be2d045d6857703c2228a13ec56d215242bc283847c83c30784590425997c6571c05386f7020e25c2121cbad098a2eaa0fec1cd06361bcc4ec405180a226fc03c4051833a00ac159815f04fa0144172893d03a307442318243173107465d584ff28b623fc12f959080a300ac159827d0a8615ac0af81fd033a13cc26280c9113a2284424881917325524330872b0506259c02883410ad6057caa486610e56480c12c81d116650a0e5a882591a5109f60af8b9a82472274128833502461fe20e8c31b03a101f603e80d712bd09860438ff50c220f5c27a42439462516a0e8c56b03a106760af819c8363113c23793fd0aed067614a827d2a0e5524068868f27ca1cac49e82e5036216241218a71033906c60158b4b04c2294c52c81b114a109f614a950700564f943958b9914362e6a13dcf37097e3c8c80881bd201909d6237827484ef18b423783890706145441e840100d60b9c9048d312ac108ce1198b1284eb18b428a8383120a248a137d6d128f214546034261964213cc5b58251024609820d8c1b1147d098613a828a84b7189c1728d5f0a86341412d8335192d096e09184f30ab622ac4278855103a15c40a0844f08ae271a123c84b1a5908ae1d593e4844f0cc4497419186620642110d75122b6516a053c4f9014d0876276862e841300ac64141fd84ca00aa0fdc5510cf9061e2a6836a806b00d40c341e78caa02cc0f341df99ba37f466f41d59f5e42b20e7c17d049a413a0e5c31302fa09ba0d5c4c72b7106462ad84f12415056e2ad8ad3158a150c277857282af00449368c391876150c1b8413f865650ec334861a822f045c5ce41318b560342095c54d096212cc245838f0139049623788e6822f300c5cc4115841e2aba088c01124da2912087c463150902fe449883b017d042e0ab95330579040612f810b172d03f636b943a8177118c6ed40738d9e08ea036c343034e105a013c46315f500862bc86aa803f07540bb84852759004603c82650056007c0088a3d048d004603c801f004e099401586990ada0644080856d04ca00ac00f8027004202ec2a686990e3e0d24008815d02ce572429893f92a1612d421f84370f1a1e541c686db2caa1212008c02704ca00ac00f856d06921c7c34c802101760b440c882830022073c098807300da4dfc1c695dd022a542cb018489090a08ea036d5c90965004600f80270ada099401583490e3e1a6401080bb05a2064414194450f1a5954036937f071a128cb018485047601cc008406d8ada0994015801f004e008405d879509da1c7c34c82d103220a0c984838927d6046c43f95070a9a059c19693f9022a049403680a9096a122c098807300660884227895281771a64104871f01fa1a640c882830b4602ea07ec54d0916043c0e781cb096902ee2a686990e3e0d2405d815d2b9214c422e40bb86921c7c34c8191288a02ec9bf81cb2b82073c01280732cc608ea05dc3490a9a059c19193f9022a0cec9e68155096a02ec09f85370da2110a010c01f01fa1534132802b004e1a6438f856d004206442d188b5266a122c08781cf0712056c25a879500620e34219842d0dc9008600f80fd05a21534132802b004e1a6438f83490ada0444010933502ba08340b395c90a6206ac9fc950b096a1e343ca838d086e36b40fe4021803e099401580270d321c7c07e82d10692561c01095dd022a573cb01402184ca00ac00f856d0e3e009c34c80fd05a20444141930907120d1c1a495870606541c3ca8167022a580c010937f0dba0cb4115837d00d904462a6838f022e200c08840fd804e0994015801f0ada1a64104854d0e3e0d240b38115197e0cec07e82912b0e4dfc09541cba6fe128c14841adae1a0d4c48888cd118104ae47d84b480db08745ef402780f20994015802702be32fc080824d00d904060fd85a280db007c2b6826500562294013953908fa583c018806d022a4fe40af83230a9a1c7c080856b01a209dcb6586a7052614dca97937f0885040604a82bd0ada11f443f82611f0e2b6c092808b0359009e2b68167050e007c132802b0ada0c6416a971704fa168c01392eb044e55fc0e58b20804f0994015801f0ada0b5413e82830e3e0a1c18c971704f62294095825b0202009c2ca838d08fe56c469c862b28f1009e18185a30692009cb6886852302167411d87730f321e6c28a94be8203077c17240278606168c1a48533081e027402f8101004e08ec9a08798825756ec095847f2b610a1e2b68167003e09944ea802a83bf02a427981de85071c7c1a485690a12263c0e780310b4619048f3427d8e3e0e3c44c81172796) (ReplayFast.packedGroup 6 0x15da050c15f0047014c080800f0032157401580a7004604540f180a109da13cc27f887f16ee2e6418696bf129a21648a98b9b01562df2050c00f0ae6150c5bb8b7d17365d7c0bc81171725008e0538053001e006419c855d0056008c27684f309fe13f45668569188e028418696bf10ae21648a891530fa21cac37680af04ee00c46c491e7149e104407bc6f70f9102be6f08d870157150c09240a18e0e09dc6a24023814e014c08083390aba00ac07b8023159a07142b480a12d7e089c088885710be31ac290915110aa07fc3e881e31a5a1cac6c4812f05fd02860118acd001e00642aa8d5f0126357413b85091a8a12bcbb54023801e00642ae80232d7e089c601885f1bc2215403ec27703c63622011c6b70046003c00c83390aba26f46af8543062a024c16585732832425c6ae889d1146028434b86950e7609dc40686591a8a271c2c8845900fa02bc05587eb04a6120c084811f01f103de0c880a780a6157401580a716ee29345cb40a78056014c2ae8101033a078c00786b10032029c2798acd038a09240d8852321760c34b5f96af01ee21646ee963322a6150c8ef40a78056014c2ae8101033a003c00c87a70ae615dc290854308c627146ee96bf0f520caca7d885918ce029c0ff83451a51067644e88a922a21fdc4be96bf1ab5040652f815f0201045645487f72d7e2dda080ca5f022a003c00c80530aba00ac080819d00a215cc27f84fd15f209dc56c419d83220452080c1011151045652f815f001e014c19c802b0d262b5c48681018fee5afc56440a1862a0ce444e889f22a2454c3e987d10f721eec34b86950e761bfc502405380a6057c098802b0142003c00c810102b60cc411081e910be378c42a827703c6362a080c0a1001e04040e28d611bbe0bbc636410182620454050802b0a86003c2ad81011ac10286050815f00a504560078c1c8143014c0ce8131001e02846f2800f003221fc015975f02f2367463f857711521fdc0f48d608143067400781311bca003c00c802b065619d4baf815b066207a408a885710b2217c28f852110922154a828c7f1bc61b04517840d18da0284697419d8ada059c098800f0032067443f81c5049237940d8c5690f52479c208946f2876208c2148a332d86129429c8172833b04c4279800f02b61fec6ef4191801e311c00c416f801e378a0adc00f1ac104c60078afc81435b941a280a0822b0c3400781911bc504061988b0a8127150c2ae861280a7003c5ce40518a862bea007c053001e541c015400f8022014c677810102b6014403c856b0126045443f91d90d4e1eac8f38411001d04560d8816f00a6067403c815b022a541445487f700a230bcadc855b012607443c48131185907460ce805302de01440d88c2f00f2056c08a950511521fdcadc80930262332a049c053033a04544a580928363056c193820500f203142b581cd06961eac9f280d1169e1bc42d6822915c105be080815b00f21d240ce805302de2ac467e820f129505be0288079033a06c40b784c110fd06c60298aae833b014c0288cd0831f33cc43e8cf082b7014c0154123a3ce142420792cb0bfa20ba029c10100a62d7c0918051036655249f2815b10fd04c6098856d0ea603449b2868f0b5a0e340e8864911a5009e013950482b71cac10c82468247048c0d98052824715ac028818f024651946ad412380a62d7c028887f00f215ac0ce8599288209dc9f2822b0e56096c54b8ab70246056a0cec0511ab6063e028887f0ab6014c5af82650d6e01e40c78131033a118c0d8852283a304c413781471a8e54cc29b847d2d5506c61a6856b0f560c9c0c981cd040a2e9408685a305d62d3cb238a132aca1924216868f15ba13b4703419d80a22b220c7c05116be21fc2ad86b70a4601440298b5f10fe156c03c86b70ada064c06281071592118c0f08543062a15d4a6f889f114219248a988192da21ee420786f704de0e34251842709f6559435785fd09e6449c0eb91148257037405fc0df16f5029e4f082bd0706113c1ad83312dca093c18484d3031e4db4b55405380a215b40b38b5f00a5028612784d280a7040405080a703624f94903807900a604ac2b585430f5615b424391e7082206742838a4125d6037c05f86f7181234aa029c12b00f21554006856b062a150c03c82650f56121c90391e703a210441aa852700a6067442c885f0c9213b48a988550aee1ee422786f7088e23e440141b1814e02842a1805110fe032445487f706b204ae0288d5c814f0284aec8a1a8143378403c810109fe02840f080a727ca481c3958d2d04a20cbc507885710b621243f882a30efe046c37b92eb01be037405fc48700a62322053c34d091a159c03c87ab23ce10444a58afb08be3624b4f850706de044c1b640a180a2040405f93e50e5621fc2b581e109fe1eac57d87fb1bba04ac4cf8d8906b213fc028807910fe156c3d5856b0ada4f94395812b0ae614740d8885710b6222c40c87f1014e07c43bf8d2d0dee1d743b180a102ee574a095c55b09fe01e42aa856d113a228444588190fe207c43bf86f7014214f4240848b0992046c095809d0a3211bc41a40bf83c20404028887f061a13fc03c8cb115f60cc40c888f70ff624a428f852110ae21646ee844f08be21246c4840d0d8234b463596e527ca1cac32388ef0152099c05f41e180a2))))) (q (q (q (ReplayFast.packedGroup 6 0x9c07b810b062a014c165802b0a8615742b9889f22a601f425c800f00320b4c3dc88a11032003445f80f9021e59b4135904c821f003458b8967164d00ae324802a821701640298101801a02aa015c00f003200ac01140f780b203260068b9a817f187c172402b9b3600aa05dd15127ee2e62053d3fb16d50166013829500fa009c029800d172e5bf40068b9908c615dc45087f11032228c3f98837101a0034011821500b22c8203ec00d14bd014e007800d173900ae1a181cd0636276418480c3017a09742d18a4b0049009eaee800d801a00440078019004600ac2928053004e01f405384fd017609dc0b88cdf08a230c205dc3330aba063a053c0270022003c00c802b001a029c13b81712e4d029e013801100fa014c199855d001a063a03ec00f0032311c0154053801e00340088cf48057008c007801900a20034008802700561574199807d014e13b427984ff09fa0714566856919e202ec0ab805303bd02ee1958186814f01f4013800d0022083cb93407d801a0044557402b8046003c00c8051001a004401584ed09e613f45668ce10ad2014eb4f883d06de044c04e402b801a00440078ab51a021fec013c15f00223344006c00f0032008c015805100a6157419996bf10ae216442f915122a62154a17872b001a150c4979601019213b437b8acd03b6121c096817323b9003601580532d7e217c42a800d001e006401380a700fa00ac02996bf10be215405381e30aba215c8a8942f0e56008c007801900a2009c05d8acd0126362205dcc031bc1029e0138afa80a7008c007801900a2003401580530a8608645668569014e02ec13b85090062479c1ac840f10b20bb48a986ed01ee580205dc543001e0064b9281e31b16378c423969e814f003400780190056014c10c8acd090e150c186841913fe2c4c13b850915ca526427e89af1585014e0078de5004f003c00c8c47001b00ac00780190046009c053855d2d7e215c42f915110aa50bc39580bb00a2003402981e301260af4a308d98812715a41b782fe80a75afc42f885510b2454c2ae8333001e006458685430126526cb00857515f2192437b844f03920af2006c023001e0064028802b0aba5afc42b9151285e1cac42f88550666003450f81e300a613b42a181db06de3622028c0dd17c1003600680510571029e013800f005602ec6ef8131014e0034243830d001e1fec27684ff06b2216442f884510aa05bca4c80bf0a860bbc0ba8574817f003c00c88f31a82094405040bb804e003c00c80230f520b8c1a4856923ce1044a1d8875086202fa013c02b159a156c279810106665afc497885f10aa02ec0138ddc817700ac56681010ab65afc42f88552a0a2164422883918060c34b4884f3069e0044007801929f6066415e810f0216278405d8515039e2ff2085d4fb06562be4545871723da042c324813d14e5043eb5f8859108a20e435d810f03ca4892080c02b0ade029e00784948057057c01540a1ad3e374cb19402b8202029c050802b0046003c00c85250126357413b80111892003c00c88bf022103b604280ec822302546a28bd1010e03b2080c02b0142008c0078019014e1494049801115a209dc5628a7f14d622fc04a808b01db05f479e40a780560c5405085430f62157400780191592029c27984fd05ca27142ba889f22a61ee415a8d44814f02842ae802b0f62024c564856d0046003c00c8011062a0b2c32485430ae6228440c889f22a61ee437b8523064e073406281930422041cb36916304de2f5a015cd5f001e00646238ac90056357c00780190aaa00442b687a9065627140538acd090e08dc2b4853d05b250ec56f90de814f02844758d0480572b240078019004600ac56689c5014e597406980df01ba05ccb4f8d4909fa19b2053c00f0032029c011402b9592357c279800f00321554011832b0cf627142bb88a1103200ac38b91ed0cd20fac9b2805f03522f44b369523020e046c45889a5059100ae2798023001e0064008802b033212e414b813f035204048fd85f50c0203b416f836281db0444076908124f64472088d43b28de1ea42b68519094a0eb451984390862326c0ac849c820304fc0d4802b06860b7c12682c9058a054415d40a7acba037c06e82e302e604a42d140a182be056a015c0c505121a044ec40238056008c5a5402b82be008c5a580a1014e0444080811500565afc42f8855001e006401181e3022e09dc65041178056008c6588093195d0456199802b0aba003c00c80231546024c4978aa109fa09dc54c411183220282080c023192d028605380a1001e0064011856d038a21fc1248a9b0ad20d6c24381b104fa3a7485484ed09fe479c64b847d2d3a1044a30963302e6424c66287870dd9029e011800f1965028605084f3004600ac54d835b0aee22a43fb96bf192d0286279800f0046330c64f87fb1549014e2ae833306e9008e0158265001e014c00c8023067e029c14a80a1020213b427984fd05ca1234055848716fa5a7496083888203028401180a7052a0cfc0298101001e006401580ab02220b942b484870a123b9ca4c91e7036e103c840830505da05440918feb042e44fa088c2950156003c00c84b911d62dac16980f984ea2df4057c0872a6902ae5cd80931731029e0118053020202842a980a709fe2e64b7e8b9b0a8625ec5cb40a784be) (ReplayFast.packedGroup 6 0x1c499c407d86220c5c0e2402383e20c340f0400d82de02ac146828b001a061c835802280573f6c0a8901a8047029c07c801b00560a2c5af822728e60b640ba802300fa0944ba8885d101a2164422811528de1bdc0a58107146602a407580ef010e45ec08b41158a0e04540548a33020e04a208ad75110ba20340758115025326c428d411580f6041c09c81331fc60544124402384a2089cba8885d101a2164422885710920cacb3886f70046041c51980a901d6021c099916f0022028408a400d81560a341458a89001903e600d813e80fb21fc008884a801b02ac1468167001a51cc145822f01fa006c0cc8b5f11ea0b6403e80110eda415c87590dd0b72039c7b483fb239241d402d81bb21e2068c97d83ad09d6434a03ec28b28de1ea42b480f900fa12744e98a3280fb28cc2b4828b01fa51bc47a81290c1626ec3d4817900f904a619587a913760dcc24b40f98ad2006c16c8b5f01fa0664a3788f50656155c06987a911f253e407c84ed048e12ac257870f038e37ec48196a92cae180407288530251091ea7c8b5f0656155c3d484ab28f65aa40e340f9a8de53e400d88f90ad20b645af819911ea0cac2ab87a901f21cac0e3c569090e1294376853d09ca05cc0a981b1814a0c2207cc0d30e1e129487290551f72240cb5496570c0214e496990e301f241c486783ad11e10036394800d02ce006c19581b1295200420d8d4730eda0b64848400d81a6059c2ab832b03620d24b32812d2b0e32d40e3801b0332006c16b8e851d0641347a68053010a089c0158351001a487a0d8c16702e2021400d819905ae06c47a682472b8605d215ac95927c906be10a81af2b850a360af81868517007c57b4287847e4682116c287051608b41468f7a8567165c29f42afa1621aec859419b8686132a0b5c19b02d50a9e96396308547055c4b64295a3761e5a0ffd08b0b363fda0abc3770096455a098d0c3219a0ed47b041299f6a3e9c7d98fb71f7e3d147dd41238246055c19c813082470ccc1988128822b0454091873503fd068618781a106a90a461488f171fb206e47ea429185223c440dd8f0e852306fc31f428d85160ee47c441dda0b641e40ee8f4285170a1c11683cf076e3df2116c3d307a208b2144d0df21da0f4c7b542878c3a555c1ea83bf222d0a0e1dd821084fb0c8421142798526095c16e42758776575a138c2f52bd909ae13589750f1e112a137d0c721b610747de426b92ea09ac1e383af1ef909ae7b983bb21f905265c5816102910446373850d0a96121c48e406f8a96141424387bf00de044446c40b5816a1e82133c5012e2909960fc92eb25c201d4988956484c342e45d390b484bf47c4945892a84bb0eec1e390d52562432a0b5c16b26f60d8a0edc1b702fa076a12dc01b02dd0966064853c849f40a480081331ecd0926794902702723fc2010d1ad0041086659b8653171d082659e8b5d171506c60d8821915020822123c3fb2391090e4dc80a6847b0bdcb06400d801a16fa11bc00d0b1908ce00688bc819f00340674229801a2fba113c00d1a750886006958881b7003406d421d801a260a10cc00d185108460068466841f00346d14205801a140a0ffc00d1a2107f60068d6c83e300346a641e5801a268a0f1c00d186d07860068ce483bf003466941db801a33da0ebc00d19f107560068cfa83a3003463a41cf801a31920e4c00d18b507160068c4c836f003463941b1801a2ef20d5c00d17a506a60068c14833b00346084191801a11920c7c00d1401061e0068b9482eb00346934171801a2fea0b7c00d15e9056e0068ca682b300346554157801a32620a4c00d1b6904fe0068cec827b00346ea4131801a35ba094c00d198104960068c76824700346ca4119801a360a08bc00d1af504560068d928223266431e8bc6821f1444259410baaf20e74200410180ea019c20240f9a1c206ec83840f780ca5662065c0dd0c0503263d687af00bd02d605a955d2c0102fe58b80b3163d02ee1a593e2816f0bd49c240ab801a375a053c00d1ab101f624b809f019501e62ff821d00f20dec1e3910880f30f4cb8840599e9a42240748faa80a70034626883319a500ae00696f680470c340d5401f801a02da00dc00d029100662e7823280230034381400f9bb20036008800f001a2d6a007c07900a61574007801b00320034064831500fa13cc0e282e50056007c27e8b7c803f13b4011846f070658cca3d871b0e16007c306402b801a00ac27e8b351bfa2dfa015c543001a58cc37b825f23321ee2013d3390801003e00d8019001a02ac007401b804e5bf400c801b001a003c27981c500f20abc57f831309fe13f45c08b7104a202ec42180a0801f003c1ae401b8036009c18f87a9003213b4006854f00f219ec1578487025e15a429e927d081e1d9c13c401b89e60066029855d00b2006400680270192150c18a82cb0ae6192444f88a122a620643dc86f7005607141728079090e153408085092cd22b7449381072486012c08c801b018e029cb368b1b066e25fca8140a7801a008c52983f504820752015c0590032014c06485430aba15cc44e9151001a029a00cc0590216006407c80be8033003c01380530aba03dc18a82cb021600ac2a18573113e454c03e801905a61ee437b88a11032008c120810f117e0214b36810704d654cc04a8f3481f3)) (q (ReplayFast.packedGroup 6 0xd7c5cd409b8a8e026a046c3ad01190aee1d6861884230eb410842b9875a4bd2102c3ad04090ade1d6839882330eb41cb408181020462157c3cb02310a2630a8118850f0f3408c428387920462044c0890231020e04181188503115408c42758a020462137c461023109ae1e3811884cf0f1408c407f80fe0462132c3d10231097627b811884b30f0408c4253877e0462127c3bd023109261dd811884830ee408c423b876e0462119c3b5023108c61d98118845b0ec408c4229875e0462106c3d5023107de1e9811883b70f3c08c41d38c220462015d1b1005500061dc800083230ee40c84111a8e604420dbc0e70505069e1f18264833b00244d9419b94ea59120c8c1bb0729062e064870882ef172c2ed4163802a129a030c87f00c20b920aac3c30231051693e8487191d04c643f945505c904b600f816e822f1d2c60040df8c8a14f2043c0870231031e36f8af7214a031c15740db89ae137421640c7a14a1af435f90b6815f181403b891881270a049f340798a6e4adc26b82cc80eb01e4205811880e7114c08c4071800646fc21391e68057465c9738230800306441198883000253aa00cc08502e100460cc8071003215942b58010803301c4015843f0cf2006408c846f069201cc03a81612e76031ca3f835702b901d6038801a80e701c40cc801902321444a83801080e300ac2188441003204642b480710c460e6c06f40718ce2036c0bb402b80320464237802b0126465c039815f048204b4038896b2e7501ce015809300320464237834900e61594057807502ba03bc4fb86da80eb0d24063807502a24ce414340af82c201ce015809300e600460b780af0021024e00c811900560e7423792c7022e04c40a2828d003204640b38051012505161cd85690a92142c4aa860b081602741c2842f09ae0962098c11700320464015839d07ce2554173813102c6061a098c5692a22059a08bc019023200ac4a284df022d04b699c964d233501ce2b583ab0d4900ae00c811908de00ac03992f72ad2568a039c02b04820b74039812d0032046423786b70262058400841318eda0b7443f83491e26031c0b3856502ba0adcb3395930262093c4e181450986403c1149020828b3d7c81181331ff904c68a490dd20ae08a4864402b80e604b41a481310aca058c0b082dd1e26031c0ae80d3056e00acb648ff6826301cc00dc16f00360b6ca838010825b14940c3801911aa0462093c34902a2561a039c0df0032046403980432d3d01ce08c8623069204c40a8812d024e0c74436820d03a601ca098c1190ad20274247850709c5037e00c811901be11bc0c5412bad06027206fc569069200ec9b440db81925baa063d445199a031a00cc01901b6058c16e40db82de006400d82da815f006c16c408b83b6067200cd093075a090404a82dd015e022c1d6801901be20a412082dd012a0a22045c24105ba0eb404a808b015f11c4b03816e8117022c7b5825d21bd022e0a282750476433200cc19901160eb443f8349015e05bc2b2815d199a036c048801881b7022c1a480af02de15940ae887f00ce006616e8018815f02bc1d6809505ba04aa057c08b10fe0eb41a4823f012a0b7400c83ad09ee021c78a8f630a321594238816102ba3d84a228ccd018e066a00cc08b075a0d240b78c0b0aca11c43b6801902ba43747b493eb0776434a045c15504820b740578a6f02de11c41a483ad012a15a4b32821501163c5457c808b1ec2046c35b841504ce185c098881b1e0e20dc04c81c300b6036a057c15504820b7405741319c260eb430b85011eca3d8c9da84cd087a04c20cdc0e701ca3c1a057c3ad015d05560aa9092826304c4a3a8f5d077643020aac15505b206660b1828c82ab096c2388a488257021c7a640dd81160462067c409045a0462008c011144102e675681f0813f059ca8387b10d6e00340a6825b188e011c519809f033203f416f80b92cba037c06e8172817305bc56680cf02aa02cc1378fb308363eda04fca3304b6011c6239507029a066c067809f01fa0b7c105409f8cde0cac2ab87b10d6e00341a2814d04b61ea40b7812b01722f6c04f83091a1e074c6fb83fb0c0504ae0a8812a8337198c2ab87b10d6e00343d4965d022623f20ccc1670f621adc0068199025e04aa0ccc16704b60664a83814d159a055416f908e82ab078c0db812518060712095c12b01731ec435b800d068a053412d815d02ce14a4195809f0336127c11a409f82de069c65a82df1b71011e3d886b7001a0924129809f008e02e40fb4047988e094c04f80470f621adc006834516be429cb328acd029a003c09e9513014d027e02387b10d6e00343d48603013e51bc0aa84968493311c1248253946612aca374249a0d628d2123c40504d604620d6c1ad023108ee1e983bb21a108beb6096c6838f121c97241a38cf229b208cc11902c22df20d0cf49097e3c920a6c7b10d6e0534006816303421ec435b814d001a1b9c16b41a183421ec435b814d001a1c5c28992ab0da61e820d0c7b10d6e0534006854b26921ec435b814d0a2600320a6c14d0341032e065823a83435bf4a39816682f350ecbb2933f02cd0536289814c82970ccc0d0412997720e4208fc08f012a01ac2004109823e094c08484830fcd045e2b4850705fe58cc2d88222822b0c7cb3c40f982e204fc0be81ce81df) (q (ReplayFast.packedGroup 6 0x34c16f82d7101a2064b2e80f3159a02a412e829b1f1e050c08d94c30f1a041c0ae9179153e136429882a912ed003e0b0847d001b0584034812c800f0b340b0820f001a001cb2e80d302c2057c0b7800f00f64c0c45a83fb0156007c19e807d01720d6442c885d22a62034075825501e1003e0b0812d02be05840068007001e021401182df02de006405680b1008e0172058c15f004605840558545027e029c4d3813c815b04bcb2e816102de007c95d88f5059207ec0a38c6e803300647a64085813e11ea01fc62d0259008e003861f0019003e0b0816f010e0a0423b8c4a800f05840b7815f159a008c042800705be00fc007809504ba14647b1403f82c2083a007c16102be008c00382df025a01a40b7808504d23dac00783f70082458c8e48362801f437c865820b083649ac10090ee800f0584566800d02be001c0ef81e1025a07943ba814d2a92075c0ea854506220ccc3d9873b0e82157cb8089310c72195c444400782c2083c0118acd001a07140b0814d0156057c0b0816f029a02b401f812106b2217441b880d10b204248a99549010a151447182550f7602d40758639039e0cf40078159042e03540e0817f000d02b6186831503f900feaa4814d0d6e021407e812106b20b0c42c80b322a602b410a833d03a208740928545007e580432b864d0f661bec3a0869a815b0534aa4835910b2042404282c3016202b4a8a800f0156151401f864d000f0d6442c91532c02195c37d87b30e82063c0ac889501ae001a090c15f014d03f60af80a7016b157c007403f82be15143dd89010fee0d64053402382c205c2006c16102e205840e286b7001a057c16b816f010a00fc05a817501fa008c09f80a706b20cbc42b885d109220dc09081270a8a281c11b813d04723d02093c15b065a584cae24121801a05bc9819577041e0cbc12880850a8a281c11b818f02b20a8414f81c103863f5c2f08121023a05fc0c082bb01aa0fba07ec2e902dd008e0af816101fa07c401f817503c20d6442c884504a2008c09381c902fa072c13686f7020e2672093c0fd0692058401f856902de02140e2815f05ae0c9c11f81cd065a3a1c7a681271eb2233a07ec16102be05bc16b81c5007e05d435b800d0a8a03f4173813f014e0cbc503813d0366143c007814b2e02073c37b8551090e26745d283271746051c58040fd8a8a02d40b780850f6242247b0823f012a01f405c926b26f60cbcadc8fb720b6217405981e3140e022c0d980fc807f05840e286b7001a1ec40af82d7159a00fc05382210356215c8a8817527f604fc15a800e807f1adc006815f02de089c01f823f0171089ea8386b7001a1ec411381ab10ae45440ba93fb001d07160b0812c8173071402980b8835304940d4817d03a90cb6285820e8123151c0488ccd0a0a12ba18cc5f30c6a18c49fa819f06310cae137828102910a5614a9106863f0b4c18f43258b02439a169c2d304a60abc87f431f90a21b0c119c23322390b162f782c4863b0c748808f6f04a643e218ec31d055e08cc88a431d9ef208b47c0431ba56e501a18cc9d101764b3218bc14905022bda189c26b1f350c3e2ed84990433164c10c801323650c2e07f814484f309e416f4307860e3dac86f824903ee435495890ec86130c2c184826b04ce3d92185d0c31ec20a1c86c43099eba07dc86243079ed6432c13590de8607501c98e93eb22f10bce8088f2d0372405a178c2f1045209247bb42f19efe09ac87f42ef85de442c106910e85df0a1c1579134836306c429e42198b2a0e34209420984122ce432a821885db0f6c251812907510a9e89b81f722510a6e12e8141810e05020c3c23d030e094c12c9136852b3e1c1199118835f109c24c41879efe446488f8581041a44720b5c3e907ce411205ac09f08ed01a60af8068813f01a40af8473030d01a623982ed04b601a405a809f067a0a6a04fc0b500d211cc12d846f02de05ac0a682df013e28d4153817082d711cc12d80b504d211cc23780a700d2541c1ac885d089e03f6316816a816b01a4a83847304b611bc17680a700d208fc36c86d701fa05bc22780b5130205ae12d816f101a20dc0b8808501e203cc069816b05ae597443f81af0166083a0d7c1c903a204942a287b32e021cac28a96e882d7073c04280b303c205f40b581c0816b113c16f817121de02141618f6b07e2432c210820e80d311cc23782ed014e01a407e8beb016906aeba883510622075a05ac12304b6083c09f80ab001e5d442a28a0710b25c0409e91530dee145414a80b50e5636ec3d9887e80d311cc12d846f05da05bc053844f041e04fc0ac817103d2021442e885b101a2064a8e80f101e6073c06980a9064e01a4b2e887f0aa2053c083966d027612fc27c811b027a4bac0a6800f0f6602aa034c17105ae05d40d78f4d00d2570a01fc349035605bc0428e871e9a0bbc193833d039a52bc184803f11690bbe0ef81ab038a4dec54042ed88e6059a174c0951ec20b9e140820e85c721fc170c25d1f1d0b6e78481db1e150b4e7bb822d1efd0b467ca82831eed08f67c78f95049e3dfa01fc03b007e08f2167cf7f1f3a12ec7c742cd82c2096a165c06b258d0b1e02083910b264c5a117c147045d0b1600e829d096d08469168210843f097410f411f823e01d20b4d337084a17ec0b442c38fea0d6215ecb85172e) (ReplayFast.packedGroup 6 0x3e1401a8f9909563c7c0b980c1084e03648a48081022614f426b81351e5d05ce2ea8391001600244b9841f02e500d60358f8b03b63e1470f80352292047626d80d90c02501c18791b3001204a206cc0c1084e0c6a01ac06b1f16076c7c28e1f0c121ba401a80c1084e46a47a380810972044c038853d121e135c03f8f2e810304c49f584bf1e5d00d60358f8b0efa387c30491bf1e7246a448780351e3e25cc089830e80d70434035407f8eee0472035d1ab1e8e04242508f99115a3c6466d87ff263a3cbc8a48f97053a1ddc10b8d2b060632ba020c04103ee0274897404180820834043807f010207dc892806b02263b848d4907f01b20c3c094900700160024099841f01aa470c81940d9822612e410681f7224a3b8406e80870182109c075853d256e2bdc26b914903a640cc16281330dd2401c255913a80d746ac83f85e527d625cc456931d206610dc7f491391f92085c04c80d8808307dc30482ef013a4412008c06b008200420e0c1db04ca3e4a0d8d11f03ee3dfa0d4c1a922523e3c124911c835306a41328253223106a67bf823b1f0d047637482c481b3036408e85e681b305b43f1880701b101a60d481b104a601a20d8cf51049e3d5a027c09d00a1011e023804f226e0a1c88641ada05a08a481841ab85be0c22008cd6b002106a68558f5504b2426a04dc9730062121c08980f30a7a08641c885db0012026a0b7c11301e612ba0aac15502dd069607680d683470304222853301ad00fe18e803f063a068c7b882291ef5068e18e824904d643ea0bfd0831fda085c8a241718c6a15640b88b1c82fb1f8c41681a482ab05540ed817c82ab05fc11d815521f905fe0bf9102831f0a0c88f4187846208b489b4181849e44420bfc22d222d05f60b7824f050643e204dc0f30136002c4854175822603cc0e341738226125a0b8c5c9033e1e6a0a4c421029105be0b7910121f60904884416f82de4454118912282df08a4133911a80230bb400841698632004200dc01b0021059e18f801082cb05a4008409b813600420b0c1870021057e4288010815f02bc008415b884a00420acc3f30021055e0d1801080c30184008415182ae0042094c1290021053e151801082230444008406f80de00420a6c25f0021043e0878010817702ec008414b8e0200420a1c517002104fe5148010827b2684008413b84260042097c377002104b68ab8010824f5da40084125aa220042091d267002104868c9801082271584008410d8a0a0042084c5130021041e288801081fb143400840f98a160042079c547002103c62b1801081db159400840eb88e2004206fc46d0021035e2c1801081ab15fc00840d38afa0042062c54b002103062a4801080a3014400840b98af6004205ad2e7232e08d2059ca49002102c62f48066815b00442a485f3254615e43574021802215242f9802081572f740548f211e6102a609c81371fe5029e0359338813b1604008405d865601745734091880e06b2045c325002102160b2801080fb01d49bf8f3280e742a47ad81f7049242d4baa909e80d3083484e40678422046202ec073062d016610681db1ea5014e7ab90a304ca42aa028c047009e1b0c1439136809f08341579110808f0b447c7403f84ca08ec0aa8f6c80570bc414a402393da2e1200dc06701210066929868880230a340038166801f0b4c88682331f1d00360d880de800f058412d815f000e0584023801b049a311c122800f028e003479f80190aaa0e0c13b948b05be2b34055807d00224164029808b288606a2008c0070022030497b82eb045624ecad1401b82be001c0e2801904ee09a2007c161025a006c0af816102de003400780070032008c13b82de80473eac84480e51fb5006e007815f02c200340b7801b05be1eda00dc007008e057c00c82770499003e0af80070aaa05840068019008e003c0a782f71e7e05440118387009e4c0c015824d044a09dc16f92552916006a015c15f04d2057c0b08007008e003479f8019004620d429b8555070e003c027930302a2053c17c82f50056145401f840080570fa401581ff29320b5a011c151000e1554007814f05ee011c00c800d02c2057c45a8023088a14dc08285a3048a014402c84111291016601f824680a301440b7400f800e00641c1815f000e003c2aa800d088a10442998447008e006413b8113021a05cc13482450daa040404e400f800e00340238f3f02be0584126800e80a30b7c02c4047801a058400380c50046111c33c812c8047001c1c18018803f1eac2b5853c803305840af80070032064c08380c502de021c0068555003e09bc14580a7027e149433c8159089207a4207885b1032050c09d827504ba046c09e830510fd007e0b0815f000e00640b78087012a00347b082df05ae04b41a28193018a05bc2aa815f188e149433c89372a92090c0919307088e06ac025885d0c062034ada4019800e05840b78095001a3cfc0b8813f01da073a007c0f920a500360b0816f001a021c04a8f5b02c2057c0b78007001a0254043800f188e113c5f58019024609140c98107014e06ac42e885b101a2064078814301a6097443f965d05ae3daa00cc16102be001c00785250032014c0b0816f000e003404a8087117e3cf200cc00700a20d2400786d70da205840af816f001a0254043844f06b254547b5885d10b6)))) (q (q (ReplayFast.packedGroup 6 0x16600a80df00b20184029800300be174c091820300f204241f480f923364b9c05b919700da07d44b5836080db174c09180df020203e40848f3f2e76021416e806d056604fc126837c816f005406f806100a6016402f85d3024601e407c919b07d24e8c05b973b010a09141be40b781be174c0918079021206340cc82de80f3042c0a5405981820162030c0df018217dc1ee85cd00be01662078579040e3352029c01500a60fa407c91971a65014e45d80df00ea00141c2838720ca4df4a66804da84a0562020c05f139e065200ac04d20fa0054020802b008d013600a91a9012a00ca00ac04123525d541d385f7022601342e68015009e18d4b22804f02d1013631980610c610056020882900120054baa804d29a2597c05f85c9025d01361d391a92c890106020975502260162020c991009a01042fe817300a602dc2ec937d0c6d014e226842704364c72020c04d132246a40608053086a010404e8f3700f2501c9f5813102a208340d081bb04f63cea03cd1a91322411421b8435084e013c060811325b609c41b2952505ee0bec29e8079208a0b5c19081992a4901060298427009a000c10d8199115a013c8d4824b06920102029c04d0182014c06385d926fa00aca1280d6818f264405bd1a90065014e0158991235253640ee92b91e6e076c1328e1d00a602cc4569407026a05b4579405381b64faa026c991009a10d40158052809b26448d480fb016e031c0448f531e6646a44c89065018201349e48d8d005604b40b3940727d605b409840b782f226448d490652782060402681952792363401580b702b604b429888ad27d605720c0c99123523cca0bcd1a91322176479940fb871a4c440048015263a044c8d4899101f602fc8f341738ba21cc202cd2b100c24842029c05900a5059e02c90aa82974b1c03a4141a0a656847a6412584ea0502030c109024900fe201803e803f03cc2fd87d5009e01843b7957d2d421bbc375801f095a052c1ec930f2076448425e913c803f1bbc079944523c2007a0a5c17902961a1a046c5e500aa0a640c2808c80b301647aa81f72141054679b82f3097e3e4c84281b920c1051601580ed009e03ae07980d6813f021c035409981da0562027c09f000e026404f8095013a027c02786d901d600c40c08046809f05140af809f009e051404e81730332027c12e887f028a013c04e816701d6027c44385cb027605442fa87850c65051604f8094809f027c027816f2645013e04f80eb009e3844040404f81aa027407680eb013e013c0d391b9276a07e4baa85f700260574b2e8301028a4adc20985a50ed61e2c7a6404f813e013a0c0c081047905be086816e813701d404d80ce82e35d540074169821202540b8818102d211d400792db06ca46ec8d481f9039a55020b8c10900a204243c88171030f4ed4007418182120254023413f81e204fa0bfc20511220ae20bec109013e05de07981a482e7113c0b0414f829e44740c790fe829f061c0a7416d84ca07040ed84bf1e5904d60ee81350521053e0c0910c826b039407382da8267001c52f4129800e2e5c094845b14bd04a60038b84822f40c4133903881eb17cc94f40cb835a40ba05fc40f0822017c1d0802481730434089830a8107044c07c80d680e70bf40934041849a1704125402b833201cc08681072eaa041c04e8041012a00aa039c09d0082041c04a8309020e02740848095008206ac12382dd068a032a035c0dd14dd01060cc809d017e128c25081090082064c9bf806b05be0c8c13c4041820e0254084804105be0c1a020c107012a042402082dd060d010605f838f0082043425184a1020e025412b80f50526020c05c91ab022e53340394117822e0df41308b26822f4dfc001952a81074dfc001808302ad03d6083809505ea032c05cc0f5036202e41248f9481eb44b488c82591f0d032e086810723561ffc9f58416817f010408684a30942041c04a8109237e01ac16f82dd04f209f419180cd013203d478680cb017d03d604c809514a2032e0198f951f0e46ac05cc2410361026606e808714a1010625184a1020e025408486350b9618cca7a859d0be617e402091bf060e0b7c16e8279114a4d14b01827d08d61a2c37096f50489010608481070b9618cc2f994f50bf2128c250838f008200c403582df05ba020c13c93452c0609f423580cb0489020e9bf81ed09c101ae0838109012a0c1a020c109020e025418381070212172c31985f30c6a1f3c9bf86e10942128c248827905f602e4216401d813a00747cd912104a644f201ac1af02ed007600e8f9b00820abc01a4041862644ba01ac09d22790076094803500d601048d49113022e420c0b68055003a020c48786212162005c6c681ef025a402c7e683a327d622b498e94070bba40dc7f6817f22920a7407a809902f9007600e8cdb206e128c099900a803b46a484180c1226a0994895842701b2452400e93eb026212fc81b401d8bde044c29e84d7206e0a7400e8831112e04cc3a3900b0956451a08bd113025200d403597550436109c05940fd81fa044c08b840f03d6067c02f4129806a01ac889808192e6044c1878129001600248d9841f0b26125c0a7406b9dd23adc2e586c6808300d47ba8f910b9617dc02094e9072101060608e1f2eaa044c086821b084e035a01ac0411eea387c0358f8b03b6) (q (ReplayFast.packedGroup 6 0x64000902d1cca4ccc0408f31049240ba00cc001205a009400c8027205e09241608f30804f0064012844f004302ccbaa4019804a0004816903903ee09047989331205d000600c800106f2113c13580cb074e3cc200cc0191e62000401383e7205e0424017903d00ae010c20a800106f2113c0a28021015a02ec01a901303062194434921b110a04640db85f11fa24064112901e806b00bc81e87d50fb20002017c0570086105400085e90162532c0748873203e3e848c782bf0306404a013c0191e62010c00a841500020de42278159007e049c152819d01e202bc4fb80f520323f4481e821701ce2a6c33b80b5299a404a00cc04300020ffc04c40018086113c08b903906f200640008fa1088e335407480e50a661044798901f1fa2056421d83e900ca0384809902f044a064480c40018032113c08b8015207216dc1bc80010d7e1af481d901f207a08040138ff3006e535480c93d9205e03bc0538fd101ce3cc2013c44f028e5cec0838026803300bc00c8000805f113c08b837919aa14cc0838158803340e480f86bd207a1afc81d86b7089e045c1008019082a0054003973b29aa4ce49b99019205e3f442f8805b00cd0006000814515ed0006227811720720de40218415002a00047988247005e039c7e880ef207a177c29691970069000622781170086026402184152072113c08b83e9000240ba021c1450251006600c80cc806b06f480c40299e6201a41f08f31206a04e47f98f31013a40d41068049208218041ec902d01be010c7d080291cca306406980d5006a013402a90190bca161481f86eb008a126c29e4045808a1f2c051903b1fa210840718ae680ab012482080772551010e021805f203201541f091a880ab010c02f9019232e3cc481a820d01be0f64024904109aa015406a84ac808701b430480751e6240c40fb8043009a01c480c8383206a3cc40fb9279095630647e8903f01ce1df42da808d005a36348094071815e03aa036cf312062041c0fb405f9e62017c034c20d00c3027481a405f9e6206f42f280df07c20f6481a902d005e161481f805598320a14117404987c640e41ec902d0b6e0f94798802f07c240d42f0877b015601247d08043009a0a64029c8b9231e0ae2026c1bf037a404c8159019203e01dc0da404987c20f941ec83e3207240d43bd80ab1e62013402981bf037a404c8159019203e01240da405387c20f8c81c80d307ca0f64816872b00a6406493e919680a73cc401785b70bc240d43bd8299116e1acc2c2903f01560154979829718320e9414282d6809b40e481685b7005e03dc03b8fd12032038c0de808c806b00d41f1903907b240b41f28f31005e037c81a80a91cca002c004804300923e8480981bf008a013429e90410bc2161424d903e809b4adc8ce4045809e4784a38903d20761ae40a44035a06a00d44c8902d05060e9c81c40359cca40d479882af041a40b481c8035015500ee26184bb206900ce56682e5114a058a00bc87f022a0b92001c02b013200cc0cc802b002e000c01d80ff008a0374564835910b6206405c887f04ba550c10f4045811200ac0cc801705c6000c0198017007603fc09d403b805600cc0cc80170006033c0488435086e109c01d804501120b8443f8113043601c417d9524808b00cc0158af7051206640188003002e033c048842701ba3e2410d804184ba21fa01dc24d00d100ce01580170006009402781a8804b00ac04c401581be005200bc02b0132025200ac0c10105001606f80948007005400183db0131000e00a8005002e009400181210a6614ec01981590c0a04241f4816b00820b7416f92a11e6500ce00a80050246005c012800305fa00cc01d83e902d60104022403b824214cc0ac403381be03040419196804b17dc1ee81210246103c3159358802f001400a80df002e0f741f381a2802f00541c18015000a000c09197070066048429983e902b1001616580150076009400b800501be0134122802b00ea0e1421f84850db50136015803b002e001400a80df00ea0e1421f86df090a4e8c03e403b802a000c0028017004a00ec126804d01f2465c799404d802a037c00b8003000a009401d8075085e0e14305824d0282030402280af232e18149d189f323aa04aa022c24d1e6500ee06f83df07d200ec08f40258596005400b8003004a03e48cb904500830d947994025800600540ac80af0335005e002801501be03041d383dd07ce005c042808310dd005e00a83e707ba17dc002800301be030400b805f0af219941268025015e0562012c3a72c89005e1f383dd01be171c0934005802a037c00280170bee0f9c03940178596001400a80df005601d2002c991000600541ee80c101be030c05e83db070a10bc0029197006500160898c05073a03245124003802a03040018045070e4dfc026842f017a0014089839d14490016022937f009a07cc0f7842f002a0184029801722c609cc6c68387070a0f6c4c880050006009402092e700da01e40be81432a3e1ac2036c157051e0b544b5814d0d61009605e80c1073e009403684e880f3138416e404d808a005403083db1322001406f804d29b20df2036c10300b303b429e4045802a018402980590b260e7c0228207144604f2022ca2301be048cb2f891f008a052c2088197032a0424012827303120414158833f05b9) (ReplayFast.packedGroup 5 0x42400780050022033c00b8154803306cc02040118212003c0028011029e005e39680008023113c002800f02120582002c00527d60002002c16f001e042400280110226030406b80310002014426b93c6802311e404d400f8f221e2c0848095001e004405c80172eaa021c1674011812a0012007c791001e005c04a825d021201ac7c740058212013c002400f82120254002804f017100260288187000302540158001000b06a40108005001244b41328f94801308340ed8f86800b06a401082a71f1d000600280470062000405584ab0096002412e8137002e08f4089811d24f90026023804f00623e3c8a0913704b20374043911d15ee52cc00e86b9227e363c23c931d2102036425c807f2285001602780050726003c0558c190956088c00b825d0076450c3c58634800b000400c8011000a00248dc4005800a006688e97550972013c31a87751f1e000460c80dd0f161e448a191410dd246a41629080800b013c002863502e2044c60c878b24f900160008005002304dc7bf4005910e109c018821b2ea9000673280012062013c00880df003240e4002902f0bee18d4baa811301fa479a002c0012062004406f80051e62094c0304005800240c40028010803300048188061000240c400880df0506093c106902d205e26447984011800240c40089039004e006481a80291e620fc41f2902d205e16dc2f1802d202600e4017903f0efa16140bf81bb097640ac80c8871208100be0009031004e00a479883f1205a00b48098039002240e41f2902f0bc616dc00c9035005e3fcc1c0918f205622e4019920f02fe06ec25c84bb203212a4820403380523cc40089039003240d40009031004e0fc4816902b0702219490d83e5205e178c27c877b056e41040318871203100be0169013004e000481880291e620f9481783f1205a006481a8011207200f404791c9203206ec01784f9044600ca017c0390bc616dc029920e805b00a4798802d207e025c815402d80523cc4013800120620fc437b810f0032000481880291e62009c1f886f701e612b48158007012500a600c807b0156004481c8001206201ec014902f0032024481a804f095640fc0179013005a06fc45988b9104222bc0ec901f074a0932017c019002240e4000903100f600a40488d8d2055009e000903100c2004481c8283049e0834816902f058e3cc2008c0012062013c00883fd08f10066000809d206100460009031009e399423c83e307f2407c60c83a5049a092c00881cd0f160b7c1908360802340bc82084e7007621fa000c44f0002041c0bb4001803200048168027207207dc12081db1e6240bc0089034804f))) (q (ReplayFast.packedGroup 4 0x37c4000402b8116437a009c09500250066857809d21510006000803a802b009c24380f301f203449f28015005a175c00691e102ca5a8c975400d820e121c01480270f560d3419080f3001a03449f293cf005a133c0b2401382be3e1a007c775000500263878721018a1ea424380590c7a218ca38802b006259740058013001e4f440a98c868007000c003819916ed001660b8b90800700fc0038199000600145b5832f0072098c5ad8009022221fa004c30d0556212caec8b9c800b2e14aa48b9d066600e41318b5b2ea2216441c8b2104c62d6c010803506522ce2001c005000e05ec0014005800e00245ce810903322dac8a5885710b2454442293fb10fe00645ad8251000a0c340504019aaea000e0018b20801355240d981090286002404f893500323e3a01fc007173100f60a2930c807704940994029828a00a2011c023026500e60a282bc801b03b40064037828a082201ac1e7026500ce4078132806303b459d402f828a533a016c0ed292d00ae0a286868037229416f400f81da121c08682ff2cb6138a004c0ed001d000608d8000800b001401880ed0182035c000801b0b0e06bc0044029821a05d200cc1990031009e079858e804305145cb401d818a25ba00bc14500b90046096812f021a0e2c1ec868d0445003e0ac8000800b) (q (ReplayFast.packedGroup 3 0x1bc24380270052005401685d723c200dc0b292eb00160294877827f0d19003600793e501a217ec0798107034a00941a6808b05b2229400696a12afa007c017818b006d00364528025020e003401480372279002600180050002041c903887f09f2439c0018005240e21fc27c800127ca0094021834d0f560ab4007803d003100160018031000a005c04f827500250016003803100122ddc010835910b2454c00880051765004619980388013000c0188043001221fc27c800f003600aa004c00f020e00c407981a5114a0044004801d16ee003c01880cd114a010c0118fc100665a5416c4031804a001c000cb770006) (ReplayFast.packedGroup 0 0x66400380030002041c002834d0f5603cc01293e501a2002400684f910fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36069 : (runProg 6 (evenMask 217) (s36069,get4 s36069 0) p36069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h39 h64 h72 h76 h79 h80 h84 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s36069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R Z7243 u28 28),(R u1 Z3 1)⟩,⟨Z1137,(R (R Z4629 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1865,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1865,Z1865⟩,⟨(R u113 Z2615 113),Z5869,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z156 12),Z3689,(R (R Z7617 u64 64) u128 128),(R u12 Z156 12)⟩,⟨Z1347,(R Z4803 u72 72),Z1347,Z1347⟩,⟨Z2083,(R (R Z5513 u39 39) u103 103),Z2083,Z2083⟩,⟨Z2780,(R (R Z6448 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z446 65),Z3879,Z7741,(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),(R Z4891 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2262 12),Z5649,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2967 u42 42),(R (R Z6708 u64 64) u128 128),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z898,Z4346,Z898,Z898⟩,⟨(R Z1736 u42 42),(R Z5154 u14 14),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u80 Z2479 80),(R (R Z5762 u39 39) u103 103),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6856,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R Z7343 u28 28),(R u65 Z31 65)⟩,⟨Z1178,Z4674,Z1178,Z1178⟩,⟨Z1943,(R Z5417 u84 84),Z1943,Z1943⟩,⟨Z2659,Z6016,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R Z7660 u24 24),(R u65 Z232 65)⟩,⟨(R Z1382 u28 28),(R Z4823 u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2176 106),(R (R Z5543 u39 39) u103 103),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2818,(R Z6500 u28 28),Z2818,Z2818⟩⟩,⟨⟨(R u12 Z520 12),(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R Z7790 u64 64) u128 128),(R u12 Z520 12)⟩,⟨(R u93 Z1531 93),(R (R (R (R Z5080 u14 14) u39 39) u84 84) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2301 45),Z5678,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u106 Z2989 106),(R (R Z6763 u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z959,Z4446,Z959,Z959⟩,⟨Z1811,(R Z5180 u14 14),Z1811,Z1811⟩,⟨(R u113 Z2513 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3104 u128 128),(R (R Z6931 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R (R Z7397 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1236,Z4716,Z1236,Z1236⟩,⟨Z1970,(R (R Z5446 u39 39) u103 103),Z1970,Z1970⟩,⟨(R u113 Z2719 113),Z6120,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z291,Z3810,(R Z7688 u28 28),Z291⟩,⟨Z1406,(R Z4847 u72 72),Z1406,Z1406⟩,⟨Z2205,Z5580,Z2205,Z2205⟩,⟨(R (R Z2864 u24 24) u64 64),Z6572,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4144 u14 14),(R (R Z7831 u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1583 93),(R Z5100 u14 14),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2331 45),Z5707,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3016,(R Z6807 u28 28),Z3016,Z3016⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R (R Z4523 u39 39) u103 103),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1828,(R Z5347 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2530 49),Z5813,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3206 u128 128),(R (R (R Z6991 u28 28) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,Z7555,(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),(R (R Z4764 u14 14) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2049,Z5479,Z2049,Z2049⟩,⟨Z2759,Z6280,Z2759,Z2759⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3854,(R Z7712 u28 28),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1468 29),(R Z4865 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2236,Z5616,Z2236,Z2236⟩,⟨(R Z2890 u128 128),Z6636,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R Z4254 u84 84),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u80 Z1644 80),(R Z5123 u14 14),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2409 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3042,(R Z6831 u28 28),Z3042,Z3042⟩⟩,⟨⟨Z1114,Z4573,Z1114,Z1114⟩,⟨Z1849,(R Z5377 u84 84),Z1849,Z1849⟩,⟨(R u49 Z2577 49),(R (R Z5835 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3318,(R Z7120 u28 28),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R (R Z7277 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1142,(R (R Z4633 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1869,(R Z5405 u84 84),Z1869,Z1869⟩,⟨Z2628,Z5960,Z2628,Z2628⟩⟩,⟨⟨Z160,Z3697,(R (R Z7635 u24 24) u28 28),Z160⟩,⟨Z1353,(R Z4808 u72 72),Z1353,Z1353⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5522,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2784,(R Z6456 u24 24),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z462 12),Z3883,Z7748,(R u12 Z462 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4896 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u106 Z2271 106),Z5660,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2973,Z6724,Z2973,Z2973⟩⟩,⟨⟨Z908,Z4374,Z908,Z908⟩,⟨(R u106 Z1752 106),(R Z5160 u14 14),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2496 49),(R (R Z5766 u39 39) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3086,Z6863,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R Z7348 u28 28),(R u1 Z36 1)⟩,⟨Z1184,Z4692,Z1184,Z1184⟩,⟨Z1953,Z5426,Z1953,Z1953⟩,⟨Z2666,Z6032,Z2666,Z2666⟩⟩,⟨⟨Z247,Z3764,(R (R (R Z7666 u24 24) u64 64) u128 128),Z247⟩,⟨Z1388,(R Z4827 u72 72),Z1388,Z1388⟩,⟨(R u106 Z2180 106),(R (R Z5560 u39 39) u103 103),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2831,(R Z6520 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z554,(R Z4031 u72 72),(R (R Z7802 u64 64) u128 128),Z554⟩,⟨(R u93 Z1535 93),(R (R Z5085 u14 14) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2313 109),(R (R Z5683 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2994,(R Z6768 u28 28),Z2994,Z2994⟩⟩,⟨⟨Z980,Z4459,Z980,Z980⟩,⟨Z1815,(R Z5185 u14 14),Z1815,Z1815⟩,⟨(R u113 Z2517 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6970 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,Z7496,(R u65 Z69 65)⟩,⟨(R Z1251 u72 72),Z4726,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1974,(R (R Z5456 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2734,Z6160,Z2734,Z2734⟩⟩,⟨⟨(R Z295 u72 72),Z3818,(R Z7695 u28 28),(R Z295 u72 72)⟩,⟨Z1410,(R (R (R Z4851 u39 39) u72 72) u103 103),Z1410,Z1410⟩,⟨Z2212,(R (R Z5590 u39 39) u103 103),Z2212,Z2212⟩,⟨Z2869,Z6592,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z710 80),(R Z4156 u14 14),(R (R Z7848 u64 64) u128 128),(R u80 Z710 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5106 u14 14),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2357 109),Z5715,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3026,Z6816,Z3026,Z3026⟩⟩,⟨⟨(R u29 Z1044 29),Z4543,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R Z5358 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2550 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3211,Z7017,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R Z7570 u24 24),(R u65 Z117 65)⟩,⟨Z1317,(R (R Z4786 u72 72) u84 84),Z1317,Z1317⟩,⟨(R Z2053 u39 39),(R (R Z5485 u39 39) u103 103),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2768,(R (R Z6400 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z366,Z3860,(R Z7718 u28 28),Z366⟩,⟨(R u29 Z1473 29),(R Z4871 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2240,Z5622,Z2240,Z2240⟩,⟨(R u49 Z2895 49),Z6656,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z830,(R Z4278 u84 84),Z830,Z830⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5129 u14 14),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5743,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3046,(R Z6837 u28 28),Z3046,Z3046⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4590 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1853,(R Z5381 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2587 49),Z5854,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3326,Z7153,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3399,Z7314,(R u65 Z23 65)⟩,⟨Z1146,(R (R Z4638 u39 39) u103 103),Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R Z5409 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2645,(R Z5984 u24 24),Z2645,Z2645⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3726,(R (R Z7641 u24 24) u28 28),(R (R Z189 u72 72) u76 76)⟩,⟨Z1357,(R Z4812 u72 72),Z1357,Z1357⟩,⟨(R u106 Z2164 106),Z5527,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2792,(R Z6472 u24 24),Z2792,Z2792⟩⟩,⟨⟨Z502,Z3958,(R (R Z7758 u64 64) u128 128),Z502⟩,⟨(R u29 Z1504 29),(R Z4901 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u106 Z2279 106),Z5667,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2979,Z6735,Z2979,Z2979⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4390 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1761,(R Z5164 u14 14),Z1761,Z1761⟩,⟨(R u49 Z2505 49),Z5778,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3093,Z6869,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R (R Z7376 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1195,Z4699,Z1195,Z1195⟩,⟨Z1960,Z5433,Z1960,Z1960⟩,⟨(R Z2677 u84 84),(R Z6060 u28 28),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z260,Z3771,(R Z7673 u24 24),Z260⟩,⟨Z1392,(R Z4834 u72 72),Z1392,Z1392⟩,⟨(R u106 Z2185 106),(R (R Z5564 u39 39) u103 103),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2837 u103 103),Z6536,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4044 u72 72),(R (R Z7814 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u29 Z1555 29),(R Z5089 u14 14),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),Z5693,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3003,(R (R Z6778 u64 64) u128 128),Z3003,Z3003⟩⟩,⟨⟨(R Z984 u84 84),Z4498,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1820,(R Z5191 u14 14),Z1820,Z1820⟩,⟨Z2522,Z5805,Z2522,Z2522⟩,⟨Z3158,(R (R (R Z6981 u24 24) u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7506 u24 24),Z88⟩,⟨(R u29 Z1255 29),(R (R (R Z4752 u14 14) u72 72) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,Z5461,Z2041,Z2041⟩,⟨Z2748,(R Z6192 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R Z299 u72 72),Z3827,(R Z7699 u28 28),(R Z299 u72 72)⟩,⟨Z1443,(R Z4856 u72 72),Z1443,Z1443⟩,⟨Z2224,(R (R Z5600 u39 39) u103 103),Z2224,Z2224⟩,⟨Z2876,Z6608,Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4168 u14 14),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5111 u14 14),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5722,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3031,(R Z6820 u24 24),Z3031,Z3031⟩⟩,⟨⟨(R u93 Z1077 93),Z4552,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1836,Z1836⟩,⟨(R u113 Z2554 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3234 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R Z7581 u28 28),(R u65 Z127 65)⟩,⟨(R Z1330 u28 28),(R (R Z4794 u72 72) u84 84),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2070,Z5499,Z2070,Z2070⟩,⟨Z2772,Z6416,Z2772,Z2772⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3866,(R Z7728 u28 28),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),(R Z4875 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2248,(R (R Z5629 u39 39) u103 103),Z2248,Z2248⟩,⟨(R u113 Z2934 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4290 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5135 u14 14),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2457 u16 16),Z5748,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3050,Z6841,Z3050,Z3050⟩⟩,⟨⟨Z1125,Z4604,Z1125,Z1125⟩,⟨Z1857,(R Z5386 u84 84),Z1857,Z1857⟩,⟨(R u49 Z2591 49),Z5858,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3333,(R Z7177 u28 28),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R (R Z7331 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1169 u24 24),(R (R Z4644 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1935,(R Z5413 u84 84),Z1935,Z1935⟩,⟨Z2649,Z6000,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1374,(R Z4816 u72 72),Z1374,Z1374⟩,⟨(R u106 Z2171 106),Z5537,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2809,(R Z6488 u24 24),Z2809,Z2809⟩⟩,⟨⟨(R Z506 u76 76),(R Z3990 u72 72),(R (R Z7775 u64 64) u128 128),(R Z506 u76 76)⟩,⟨(R u93 Z1527 93),(R (R Z5074 u14 14) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2293 u76 76),(R (R Z5672 u39 39) u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2985,Z6743,Z2985,Z2985⟩⟩,⟨⟨Z934,Z4431,Z934,Z934⟩,⟨Z1789,(R (R (R Z5169 u14 14) u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2509 113),Z5784,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3100 u128 128),Z6875,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R (R Z7387 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1199,Z4707,Z1199,Z1199⟩,⟨Z1966,Z5439,Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z6080,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z281,Z3794,(R (R (R Z7681 u24 24) u64 64) u128 128),Z281⟩,⟨Z1396,(R Z4839 u72 72),Z1396,Z1396⟩,⟨Z2189,Z5576,Z2189,Z2189⟩,⟨Z2841,Z6556,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z580 12),(R Z4130 u14 14),Z7823,(R u12 Z580 12)⟩,⟨(R u29 Z1568 29),(R (R (R Z5094 u14 14) u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2323 109),Z5700,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3009,Z6801,Z3009,Z3009⟩⟩,⟨⟨Z992,Z4515,Z992,Z992⟩,⟨Z1824,(R Z5321 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2526 49),Z5809,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3181 u64 64),(R Z6985 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),(R (R Z4756 u14 14) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2045,(R (R Z5473 u39 39) u103 103),Z2045,Z2045⟩,⟨Z2752,(R Z6248 u24 24),Z2752,Z2752⟩⟩,⟨⟨(R Z321 u15 15),Z3843,(R Z7706 u28 28),(R Z321 u15 15)⟩,⟨(R Z1462 u76 76),(R (R (R Z4860 u39 39) u72 72) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2231,(R (R Z5609 u39 39) u103 103),Z2231,Z2231⟩,⟨Z2885,Z6624,Z2885,Z2885⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4182 u14 14),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5118 u14 14),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2382,(R (R Z5727 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3035,(R Z6824 u24 24),Z3035,Z3035⟩⟩,⟨⟨Z1095,Z4565,Z1095,Z1095⟩,⟨Z1845,(R Z5371 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2558 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3259 u128 128),Z7101,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3656,Z7606,Z139⟩,⟨Z1341,(R Z4799 u72 72),Z1341,Z1341⟩,⟨(R (R Z2079 u72 72) u103 103),Z5506,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2776,Z6432,Z2776,Z2776⟩⟩,⟨⟨Z429,Z3875,Z7733,Z429⟩,⟨(R u93 Z1486 93),(R (R (R Z4880 u39 39) u72 72) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2252 12),Z5645,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2947,Z6692,Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4310 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R Z5145 u14 14),Z1712,Z1712⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5753 u39 39) u103 103),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3055,Z6848,Z3055,Z3055⟩⟩,⟨⟨Z1132,Z4616,Z1132,Z1132⟩,⟨Z1861,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1861,Z1861⟩,⟨(R u113 Z2605 113),Z5864,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3341,(R Z7231 u24 24),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z1138,(R (R Z4630 u39 39) u103 103),Z1138,Z1138⟩,⟨Z1866,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z5872,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z157,Z3690,Z7618,Z157⟩,⟨Z1348,(R Z4804 u72 72),Z1348,Z1348⟩,⟨(R u45 Z2096 45),Z5516,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2781,(R (R Z6449 u24 24) u28 28),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),Z3880,Z7742,(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),(R Z4892 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2263 u42 42),Z5654,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z2969 u42 42),(R (R Z6712 u64 64) u128 128),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨Z905,Z4349,Z905,Z905⟩,⟨(R u106 Z1749 106),(R Z5155 u14 14),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2482 u128 128),(R (R Z5763 u39 39) u103 103),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6857,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R Z7344 u28 28),(R u65 Z32 65)⟩,⟨Z1179,Z4680,Z1179,Z1179⟩,⟨Z1946,Z5418,Z1946,Z1946⟩,⟨Z2660,Z6020,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R Z7661 u24 24),(R u65 Z233 65)⟩,⟨(R Z1383 u28 28),(R Z4824 u72 72),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2177 106),Z5546,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2820,(R Z6504 u28 28),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4020 u39 39) u72 72) u103 103),Z7797,(R u12 Z522 12)⟩,⟨(R u93 Z1532 93),(R (R Z5082 u14 14) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2303 45),Z5679,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2990,Z6765,Z2990,Z2990⟩⟩,⟨⟨Z960,Z4449,Z960,Z960⟩,⟨(R Z1812 u103 103),(R Z5182 u14 14),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2514 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3105,(R Z6947 u24 24),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R Z7489 u24 24),(R u65 Z66 65)⟩,⟨Z1242,Z4719,Z1242,Z1242⟩,⟨Z1971,Z5451,Z1971,Z1971⟩,⟨(R u113 Z2720 113),(R Z6124 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,Z3811,(R Z7689 u28 28),Z292⟩,⟨Z1407,(R Z4848 u72 72),Z1407,Z1407⟩,⟨Z2209,Z5583,Z2209,Z2209⟩,⟨(R (R Z2865 u24 24) u64 64),Z6576,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4148 u14 14),(R (R Z7832 u64 64) u128 128),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1590 93),(R Z5101 u14 14),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2332 45),Z5708,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3017,Z6810,Z3017,Z3017⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z4524 u39 39) u103 103),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1829,(R Z5352 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2531 49),Z5814,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3207 u128 128),Z6994,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R (R Z7556 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1304,(R (R Z4765 u14 14) u72 72),Z1304,Z1304⟩,⟨Z2050,(R (R Z5482 u39 39) u103 103),Z2050,Z2050⟩,⟨Z2762,Z6284,Z2762,Z2762⟩⟩,⟨⟨Z354,Z3855,(R Z7714 u28 28),Z354⟩,⟨(R u29 Z1470 29),(R Z4866 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2237,(R (R Z5617 u39 39) u103 103),Z2237,Z2237⟩,⟨(R Z2891 u128 128),Z6640,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4270 u84 84),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u80 Z1646 80),(R Z5124 u14 14),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2411 109),Z5738,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3043,(R Z6832 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R Z1116 u24 24),Z4576,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1850,(R Z5378 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2578 49),(R (R Z5836 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3319,(R Z7121 u28 28),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3390,Z7278,(R u65 Z20 65)⟩,⟨Z1143,(R (R Z4634 u39 39) u103 103),Z1143,Z1143⟩,⟨Z1870,(R Z5406 u84 84),Z1870,Z1870⟩,⟨Z2640,Z5964,Z2640,Z2640⟩⟩,⟨⟨(R u12 Z161 12),Z3716,(R (R Z7636 u24 24) u28 28),(R u12 Z161 12)⟩,⟨Z1354,(R Z4809 u72 72),Z1354,Z1354⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5523,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2785,(R Z6460 u24 24),Z2785,Z2785⟩⟩,⟨⟨Z491,Z3885,Z7749,Z491⟩,⟨Z1500,(R Z4897 u72 72),Z1500,Z1500⟩,⟨Z2273,Z5661,Z2273,Z2273⟩,⟨(R u106 Z2975 106),Z6725,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z926,Z4378,Z926,Z926⟩,⟨(R u106 Z1753 106),(R Z5161 u14 14),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2499 49),(R (R Z5767 u39 39) u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3087,Z6864,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1187,Z4694,Z1187,Z1187⟩,⟨Z1954,Z5430,Z1954,Z1954⟩,⟨Z2668,Z6036,Z2668,Z2668⟩⟩,⟨⟨Z250,Z3765,(R Z7667 u24 24),Z250⟩,⟨Z1389,(R Z4828 u72 72),Z1389,Z1389⟩,⟨(R u106 Z2182 106),(R (R Z5561 u39 39) u103 103),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2834 u103 103),(R Z6524 u28 28),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4036 u72 72),Z7803,(R u79 Z555 79)⟩,⟨(R u93 Z1536 93),(R (R Z5086 u14 14) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2314 109),(R (R Z5684 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z6772,Z2999,Z2999⟩⟩,⟨⟨Z981,Z4460,Z981,Z981⟩,⟨(R Z1817 u103 103),(R Z5187 u14 14),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2518 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6971 u24 24) u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R (R Z7500 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4727,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1975,Z5458,Z1975,Z1975⟩,⟨Z2736,(R (R Z6168 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R Z296 u72 72),Z3821,(R (R (R Z7696 u28 28) u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1411,(R Z4853 u72 72),Z1411,Z1411⟩,⟨Z2218,Z5596,Z2218,Z2218⟩,⟨Z2870,Z6596,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z711 80),(R (R (R Z4158 u14 14) u39 39) u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1594 93),(R (R (R Z5107 u14 14) u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2358 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3028,(R (R Z6817 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u29 Z1057 29),Z4544,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,(R Z5361 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3228,(R (R Z7021 u64 64) u128 128),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R Z7572 u24 24),(R u65 Z118 65)⟩,⟨Z1327,(R (R Z4788 u72 72) u84 84),Z1327,Z1327⟩,⟨(R Z2054 u39 39),(R (R Z5486 u39 39) u103 103),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2769,(R Z6404 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3861,(R Z7721 u28 28),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),(R Z4872 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2241,Z5623,Z2241,Z2241⟩,⟨(R u113 Z2921 113),Z6660,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4280 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5130 u14 14) u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5744,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3047,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4591 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1854,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1854,Z1854⟩,⟨(R u49 Z2588 49),Z5855,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3327,(R (R Z7157 u64 64) u128 128),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3401,(R (R Z7319 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1147,(R (R Z4639 u39 39) u103 103),Z1147,Z1147⟩,⟨(R Z1920 u103 103),(R Z5410 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2646,(R Z5988 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3729,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨Z1358,(R Z4813 u72 72),Z1358,Z1358⟩,⟨(R u106 Z2165 106),Z5529,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2796,(R Z6476 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z3978 u14 14) u72 72),(R (R Z7762 u64 64) u128 128),(R u106 Z503 106)⟩,⟨(R u29 Z1505 29),(R Z4902 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u106 Z2280 106),Z5668,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u106 Z2982 106),(R Z6736 u24 24),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z931 u84 84),Z4406,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1765,(R (R (R Z5166 u14 14) u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2506 113),Z5780,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3094,Z6872,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z7378,(R u1 Z42 1)⟩,⟨Z1196,Z4702,Z1196,Z1196⟩,⟨Z1961,Z5434,Z1961,Z1961⟩,⟨(R Z2678 u84 84),Z6064,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z263,Z3773,(R Z7674 u24 24),Z263⟩,⟨Z1393,(R Z4836 u72 72),Z1393,Z1393⟩,⟨(R u106 Z2186 106),(R (R Z5565 u39 39) u103 103),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2838 u103 103),Z6544,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4047 u72 72),(R (R Z7817 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u29 Z1557 29),(R Z5090 u14 14),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2319 109),Z5695,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3005,(R Z6794 u24 24),Z3005,Z3005⟩⟩,⟨⟨(R Z985 u84 84),Z4507,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1821,(R Z5192 u14 14),Z1821,Z1821⟩,⟨(R u49 Z2523 49),Z5806,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3175,(R Z6982 u28 28),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u29 Z1260 29),(R (R Z4753 u14 14) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2042,Z5462,Z2042,Z2042⟩,⟨Z2749,Z6200,Z2749,Z2749⟩⟩,⟨⟨Z300,Z3829,(R Z7703 u28 28),Z300⟩,⟨Z1446,(R Z4857 u72 72),Z1446,Z1446⟩,⟨Z2225,Z5603,Z2225,Z2225⟩,⟨Z2878,Z6612,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4174 u14 14),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5112 u14 14),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2363 109),Z5723,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3032,(R Z6821 u24 24),Z3032,Z3032⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4558 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R Z5368 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R (R Z5828 u39 39) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3235 u64 64),Z7082,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R Z7583 u28 28),(R u65 Z128 65)⟩,⟨Z1335,(R (R Z4795 u72 72) u84 84),Z1335,Z1335⟩,⟨Z2073,Z5500,Z2073,Z2073⟩,⟨Z2773,Z6420,Z2773,Z2773⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3868,(R (R (R Z7729 u28 28) u64 64) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1483 29),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2249 12),(R (R Z5630 u39 39) u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2939 113),Z6676,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4294 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5136 u14 14),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5750,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3051,Z6842,Z3051,Z3051⟩⟩,⟨⟨Z1127,Z4606,Z1127,Z1127⟩,⟨Z1858,(R Z5387 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z5860,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3335,(R (R Z7187 u64 64) u128 128),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3436,(R (R Z7332 u24 24) u28 28),(R u65 Z28 65)⟩,⟨(R Z1170 u24 24),(R (R Z4646 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1936,(R Z5414 u84 84),Z1936,Z1936⟩,⟨Z2650,Z6004,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R Z7653 u24 24),(R u65 Z221 65)⟩,⟨Z1375,(R (R (R Z4818 u39 39) u72 72) u103 103),Z1375,Z1375⟩,⟨(R u106 Z2172 106),Z5539,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2810 u39 39),(R (R (R Z6489 u24 24) u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z512,(R Z4000 u72 72),Z7776,Z512⟩,⟨(R u93 Z1528 93),(R (R Z5076 u14 14) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2297 45),Z5675,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2986 106),(R (R Z6747 u64 64) u128 128),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z936,(R (R Z4437 u39 39) u103 103),Z936,Z936⟩,⟨Z1799,(R (R (R Z5170 u14 14) u39 39) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2510 113),Z5785,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3101 u128 128),(R (R Z6877 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R (R Z7391 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1200,Z4709,Z1200,Z1200⟩,⟨Z1967,Z5441,Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z6084,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z282,Z3795,(R (R (R Z7684 u24 24) u64 64) u128 128),Z282⟩,⟨Z1400,(R Z4840 u72 72),Z1400,Z1400⟩,⟨Z2197,Z5577,Z2197,Z2197⟩,⟨Z2843,Z6560,Z2843,Z2843⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4132 u14 14),Z7824,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1580 93),(R Z5096 u14 14),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2325 109),Z5701,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3011,Z6804,Z3011,Z3011⟩⟩,⟨⟨Z993,Z4520,Z993,Z993⟩,⟨Z1825,(R Z5322 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2527 49),Z5810,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3182 u64 64),(R Z6986 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R (R Z7545 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R (R Z4757 u14 14) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2046,Z5476,Z2046,Z2046⟩,⟨Z2754,Z6256,Z2754,Z2754⟩⟩,⟨⟨(R Z323 u39 39),Z3845,(R Z7707 u28 28),(R Z323 u39 39)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z4862 u72 72),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2232,Z5611,Z2232,Z2232⟩,⟨(R Z2887 u128 128),(R (R Z6625 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u79 Z768 79),(R Z4184 u14 14),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R Z5119 u14 14) u39 39) u103 103),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2383 45),(R (R Z5728 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3037,(R (R (R Z6828 u24 24) u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z1101,Z4567,Z1101,Z1101⟩,⟨Z1846,(R Z5373 u84 84),Z1846,Z1846⟩,⟨Z2574,(R (R Z5832 u39 39) u103 103),Z2574,Z2574⟩,⟨(R Z3260 u128 128),(R (R Z7107 u24 24) u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R (R Z7611 u64 64) u128 128),Z141⟩,⟨Z1343,(R Z4800 u72 72),Z1343,Z1343⟩,⟨(R (R Z2080 u72 72) u103 103),Z5507,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2777,Z6436,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),Z3876,Z7734,(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),(R (R (R Z4881 u39 39) u72 72) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2259,Z5646,Z2259,Z2259⟩,⟨Z2953,Z6696,Z2953,Z2953⟩⟩,⟨⟨Z883,(R Z4311 u84 84),Z883,Z883⟩,⟨(R Z1733 u42 42),(R Z5147 u14 14),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u80 Z2468 80),Z5756,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3060,Z6849,Z3060,Z3060⟩⟩,⟨⟨Z1133,Z4619,Z1133,Z1133⟩,⟨Z1862,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1862,Z1862⟩,⟨(R u113 Z2612 113),Z5866,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3351,(R (R (R Z7237 u24 24) u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R (R Z7271 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1139,(R (R Z4631 u39 39) u103 103),Z1139,Z1139⟩,⟨Z1867,(R Z5403 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R (R Z5950 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z158 12),Z3691,Z7621,(R u12 Z158 12)⟩,⟨Z1349,(R (R (R Z4805 u39 39) u72 72) u103 103),Z1349,Z1349⟩,⟨(R Z2107 u42 42),Z5519,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2782,(R (R Z6451 u24 24) u28 28),Z2782,Z2782⟩⟩,⟨⟨(R Z455 u77 77),Z3881,Z7743,(R Z455 u77 77)⟩,⟨(R u93 Z1495 93),(R Z4894 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u106 Z2269 106),(R (R Z5655 u39 39) u103 103),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z2970 u42 42),(R Z6719 u24 24),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z906,Z4364,Z906,Z906⟩,⟨Z1750,(R (R (R Z5157 u14 14) u39 39) u103 103),Z1750,Z1750⟩,⟨(R u49 Z2490 49),(R (R Z5764 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3080,Z6858,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R Z7345 u28 28),(R u65 Z34 65)⟩,⟨Z1180,Z4684,Z1180,Z1180⟩,⟨Z1948,Z5419,Z1948,Z1948⟩,⟨Z2662,Z6024,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z239 65),Z3762,(R Z7662 u24 24),(R u65 Z239 65)⟩,⟨(R Z1384 u28 28),(R Z4825 u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u106 Z2178 106),(R (R Z5551 u39 39) u103 103),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2822,(R Z6508 u28 28),Z2822,Z2822⟩⟩,⟨⟨(R u79 Z550 79),(R Z4028 u72 72),Z7798,(R u79 Z550 79)⟩,⟨(R u93 Z1533 93),(R (R Z5083 u14 14) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2305 45),(R (R Z5681 u39 39) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u106 Z2991 106),Z6766,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z962,Z4450,Z962,Z962⟩,⟨(R Z1813 u103 103),(R Z5183 u14 14),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2515 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6959 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R Z7490 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4720,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1972,Z5452,Z1972,Z1972⟩,⟨(R u113 Z2726 113),Z6132,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z293,Z3813,(R Z7691 u28 28),Z293⟩,⟨Z1408,(R Z4849 u72 72),Z1408,Z1408⟩,⟨Z2210,Z5584,Z2210,Z2210⟩,⟨(R (R Z2866 u24 24) u64 64),Z6580,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4152 u14 14),Z7833,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5102 u14 14),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2337 45),(R (R Z5709 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3018,Z6811,Z3018,Z3018⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4535,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1830,(R Z5353 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2532 49),Z5815,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3208 u128 128),Z7009,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R (R Z7567 u24 24) u28 28),(R u65 Z115 65)⟩,⟨Z1307,(R (R Z4766 u14 14) u72 72),Z1307,Z1307⟩,⟨(R Z2051 u39 39),(R (R Z5483 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2763,(R (R Z6292 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z357,Z3857,(R Z7716 u28 28),Z357⟩,⟨(R u29 Z1471 29),(R Z4867 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2238,Z5620,Z2238,Z2238⟩,⟨(R Z2892 u128 128),Z6644,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4274 u84 84),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1649 80),(R Z5125 u14 14),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5740,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3044,(R Z6833 u28 28),Z3044,Z3044⟩⟩,⟨⟨(R Z1117 u24 24),Z4584,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1851,(R Z5379 u84 84),Z1851,Z1851⟩,⟨(R u49 Z2579 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3320,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z7307,(R u65 Z21 65)⟩,⟨Z1144,(R (R Z4635 u39 39) u103 103),Z1144,Z1144⟩,⟨Z1871,(R Z5407 u84 84),Z1871,Z1871⟩,⟨Z2642,Z5968,Z2642,Z2642⟩⟩,⟨⟨Z164,Z3722,(R (R Z7637 u24 24) u28 28),Z164⟩,⟨Z1355,(R Z4810 u72 72),Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R (R Z5524 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2786,(R Z6464 u24 24),Z2786,Z2786⟩⟩,⟨⟨(R u106 Z492 106),Z3886,(R (R Z7753 u64 64) u128 128),(R u106 Z492 106)⟩,⟨(R u29 Z1501 29),(R Z4899 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2274,Z5662,Z2274,Z2274⟩,⟨Z2976,(R (R Z6730 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z927,Z4381,Z927,Z927⟩,⟨(R u106 Z1755 106),(R Z5162 u14 14),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2500 49),Z5775,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3088,Z6867,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R (R Z7361 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1190,Z4696,Z1190,Z1190⟩,⟨Z1956,Z5431,Z1956,Z1956⟩,⟨Z2671,Z6052,Z2671,Z2671⟩⟩,⟨⟨Z251,Z3767,(R Z7668 u24 24),Z251⟩,⟨Z1390,(R Z4829 u72 72),Z1390,Z1390⟩,⟨(R u106 Z2183 106),(R (R Z5562 u39 39) u103 103),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2835,(R (R (R Z6529 u28 28) u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u79 Z556 79),(R Z4039 u72 72),(R (R Z7807 u64 64) u128 128),(R u79 Z556 79)⟩,⟨Z1553,(R (R Z5087 u14 14) u84 84),Z1553,Z1553⟩,⟨(R u109 Z2315 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3000,Z6773,Z3000,Z3000⟩⟩,⟨⟨Z982,Z4464,Z982,Z982⟩,⟨Z1818,(R Z5188 u14 14),Z1818,Z1818⟩,⟨(R u113 Z2519 113),Z5802,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6974 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3577,(R (R Z7501 u24 24) u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4728,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1976,Z5459,Z1976,Z1976⟩,⟨Z2742,Z6184,Z2742,Z2742⟩⟩,⟨⟨(R Z297 u72 72),Z3823,(R Z7697 u28 28),(R Z297 u72 72)⟩,⟨Z1412,(R Z4854 u72 72),Z1412,Z1412⟩,⟨Z2219,Z5598,Z2219,Z2219⟩,⟨Z2872,(R (R Z6600 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4159 u14 14) u39 39) u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5109 u14 14),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5720,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3029,(R (R Z6818 u24 24) u28 28),Z3029,Z3029⟩⟩,⟨⟨(R u93 Z1070 93),Z4548,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R Z5363 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2552 113),(R (R Z5825 u39 39) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3232 u64 64),Z7022,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R (R (R Z7577 u24 24) u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R Z1328 u28 28),(R (R Z4790 u72 72) u84 84),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2067,(R (R Z5487 u39 39) u103 103),Z2067,Z2067⟩,⟨Z2770,(R Z6408 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R Z375 u16 16),Z3863,(R (R (R Z7722 u28 28) u64 64) u128 128),(R Z375 u16 16)⟩,⟨(R u29 Z1475 29),(R Z4873 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2242,(R (R Z5627 u39 39) u103 103),Z2242,Z2242⟩,⟨(R u113 Z2928 113),Z6664,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5132 u14 14),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z5745,Z2435,Z2435⟩,⟨Z3048,Z6839,Z3048,Z3048⟩⟩,⟨⟨Z1122,(R (R Z4592 u39 39) u103 103),Z1122,Z1122⟩,⟨Z1855,(R Z5384 u84 84),Z1855,Z1855⟩,⟨(R u49 Z2589 49),Z5856,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3328,Z7158,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3403,(R Z7320 u24 24),(R u65 Z25 65)⟩,⟨Z1148,(R (R Z4642 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1924,(R Z5411 u84 84),Z1924,Z1924⟩,⟨Z2647,Z5992,Z2647,Z2647⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3733,(R Z7643 u24 24),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1359,(R Z4814 u72 72),Z1359,Z1359⟩,⟨(R u106 Z2166 106),Z5531,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2802,(R Z6480 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z3980 u14 14) u72 72),Z7769,(R u106 Z504 106)⟩,⟨(R u29 Z1507 29),(R Z4903 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u106 Z2282 106),Z5670,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z2983,(R Z6737 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R Z932 u84 84),Z4418,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1786 u39 39),(R (R (R Z5167 u14 14) u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2507 113),Z5782,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3098,(R (R Z6873 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R (R Z7382 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1197,Z4704,Z1197,Z1197⟩,⟨Z1962,(R (R Z5435 u39 39) u103 103),Z1962,Z1962⟩,⟨(R Z2679 u84 84),Z6068,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z270,Z3774,(R (R (R Z7677 u24 24) u64 64) u128 128),Z270⟩,⟨Z1394,(R Z4837 u72 72),Z1394,Z1394⟩,⟨(R u106 Z2187 106),Z5572,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2839 u103 103),Z6548,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4048 u72 72),Z7818,(R u12 Z569 12)⟩,⟨(R u29 Z1564 29),(R Z5092 u14 14),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2320 109),Z5698,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3006,(R Z6795 u28 28),Z3006,Z3006⟩⟩,⟨⟨(R Z986 u84 84),Z4510,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1822,(R Z5316 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z5807,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3179 u64 64),(R Z6983 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R Z7515 u28 28),(R u1 Z91 1)⟩,⟨(R u29 Z1267 29),(R (R Z4754 u14 14) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2043,Z5463,Z2043,Z2043⟩,⟨Z2750,Z6216,Z2750,Z2750⟩⟩,⟨⟨Z303,Z3830,(R (R (R Z7704 u28 28) u64 64) u128 128),Z303⟩,⟨Z1452,(R Z4858 u72 72),Z1452,Z1452⟩,⟨Z2229,Z5606,Z2229,Z2229⟩,⟨Z2879,Z6616,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z4176 u14 14),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5113 u14 14),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2364 109),Z5724,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3033,(R Z6822 u24 24),Z3033,Z3033⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4559 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,(R Z5369 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2556 113),(R (R Z5829 u39 39) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3255,Z7089,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R Z7586 u28 28),(R u65 Z129 65)⟩,⟨Z1336,(R (R Z4796 u72 72) u84 84),Z1336,Z1336⟩,⟨(R Z2077 u103 103),Z5501,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2774,Z6424,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R (R (R Z7731 u28 28) u64 64) u128 128),(R u1 Z408 1)⟩,⟨(R u93 Z1484 93),(R (R (R Z4878 u39 39) u72 72) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2250,(R (R Z5631 u39 39) u103 103),Z2250,Z2250⟩,⟨Z2942,Z6680,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4296 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5139 u14 14),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5751,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3052,Z6843,Z3052,Z3052⟩⟩,⟨⟨Z1128,Z4611,Z1128,Z1128⟩,⟨Z1859,(R Z5388 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z5861,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3337,(R Z7215 u24 24),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3437,(R Z7336 u24 24),(R u65 Z29 65)⟩,⟨Z1175,(R (R Z4647 u39 39) u103 103),Z1175,Z1175⟩,⟨Z1937,(R Z5415 u84 84),Z1937,Z1937⟩,⟨Z2651,Z6008,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R Z7654 u24 24),(R u65 Z226 65)⟩,⟨Z1380,(R Z4820 u72 72),Z1380,Z1380⟩,⟨(R u106 Z2174 106),Z5540,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2815,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u12 Z515 12),(R Z4012 u72 72),(R (R Z7781 u64 64) u128 128),(R u12 Z515 12)⟩,⟨(R u93 Z1529 93),(R (R Z5078 u14 14) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2298 45),Z5676,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2987,(R Z6752 u24 24),Z2987,Z2987⟩⟩,⟨⟨Z941,(R (R Z4439 u39 39) u103 103),Z941,Z941⟩,⟨Z1800,(R (R (R Z5171 u14 14) u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2511 113),Z5787,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3102,(R (R Z6883 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,(R (R Z7394 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1229,Z4711,Z1229,Z1229⟩,⟨Z1968,Z5442,Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z6092,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,Z3799,(R (R (R Z7686 u24 24) u64 64) u128 128),Z283⟩,⟨Z1402,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1402,Z1402⟩,⟨Z2198,Z5578,Z2198,Z2198⟩,⟨Z2846,Z6564,Z2846,Z2846⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4134 u14 14),(R (R Z7826 u64 64) u128 128),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1581 93),(R Z5098 u14 14),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5703,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3012,(R (R Z6805 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z999,(R (R Z4521 u39 39) u103 103),Z999,Z999⟩,⟨Z1826,(R Z5335 u84 84),Z1826,Z1826⟩,⟨(R u49 Z2528 49),Z5811,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3202,(R Z6987 u28 28),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,Z7546,(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),(R (R Z4759 u14 14) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2047,Z5477,Z2047,Z2047⟩,⟨Z2755,Z6268,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z340 79),Z3847,(R Z7710 u28 28),(R u79 Z340 79)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z4863 u72 72),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2233,Z5613,Z2233,Z2233⟩,⟨(R Z2888 u128 128),(R (R Z6628 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4186 u14 14),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u80 Z1638 80),(R Z5121 u14 14),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2385 45),(R (R Z5729 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3038,(R Z6829 u28 28),Z3038,Z3038⟩⟩,⟨⟨Z1105,Z4568,Z1105,Z1105⟩,⟨Z1847,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1847,Z1847⟩,⟨Z2575,(R (R Z5833 u39 39) u103 103),Z2575,Z2575⟩,⟨(R Z3261 u128 128),(R Z7110 u24 24),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3675,Z7612,(R u12 Z146 12)⟩,⟨Z1344,(R Z4801 u72 72),Z1344,Z1344⟩,⟨(R (R Z2081 u72 72) u103 103),Z5508,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2778,Z6440,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z3877,Z7735,(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2260 12),Z5647,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2959,(R (R Z6700 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z894,Z4328,Z894,Z894⟩,⟨(R Z1734 u42 42),(R (R (R Z5149 u14 14) u39 39) u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u80 Z2470 80),Z5757,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3066,Z6850,Z3066,Z3066⟩⟩,⟨⟨Z1134,Z4620,Z1134,Z1134⟩,⟨Z1863,(R (R (R Z5393 u39 39) u84 84) u103 103),Z1863,Z1863⟩,⟨(R u113 Z2613 113),Z5867,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3352,(R Z7239 u28 28),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3384,Z7273,(R u1 Z18 1)⟩,⟨Z1140,(R (R Z4632 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1868,(R Z5404 u84 84),Z1868,Z1868⟩,⟨Z2626,Z5956,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z159 12),Z3696,(R (R Z7622 u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1350,(R Z4807 u72 72),Z1350,Z1350⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5521,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2783,(R (R Z6452 u24 24) u28 28),Z2783,Z2783⟩⟩,⟨⟨Z459,Z3882,(R (R Z7747 u64 64) u128 128),Z459⟩,⟨(R u93 Z1497 93),(R Z4895 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u106 Z2270 106),Z5659,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z2972 u42 42),(R Z6720 u28 28),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨Z907,Z4366,Z907,Z907⟩,⟨Z1751,(R Z5159 u14 14),Z1751,Z1751⟩,⟨(R u49 Z2492 49),(R (R Z5765 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3082,(R (R Z6862 u64 64) u128 128),Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R Z7346 u28 28),Z35⟩,⟨Z1181,Z4688,Z1181,Z1181⟩,⟨Z1951,(R (R Z5423 u39 39) u103 103),Z1951,Z1951⟩,⟨Z2665,(R (R Z6028 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R Z244 u77 77),Z3763,(R Z7663 u24 24),(R Z244 u77 77)⟩,⟨(R Z1385 u28 28),(R Z4826 u72 72),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u106 Z2179 106),Z5554,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2828,(R Z6516 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u79 Z551 79),(R Z4030 u72 72),Z7801,(R u79 Z551 79)⟩,⟨(R u93 Z1534 93),(R (R Z5084 u14 14) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2312 45),(R (R Z5682 u39 39) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u106 Z2992 106),(R Z6767 u24 24),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z979,Z4451,Z979,Z979⟩,⟨(R Z1814 u103 103),(R Z5184 u14 14),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2516 113),(R (R Z5793 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6960 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,Z7494,(R u65 Z68 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4724,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1973,Z5454,Z1973,Z1973⟩,⟨Z2731,Z6152,Z2731,Z2731⟩⟩,⟨⟨(R Z294 u72 72),Z3814,(R Z7692 u28 28),(R Z294 u72 72)⟩,⟨Z1409,(R Z4850 u72 72),Z1409,Z1409⟩,⟨Z2211,Z5589,Z2211,Z2211⟩,⟨Z2867,Z6584,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z708 80),(R Z4154 u14 14),Z7834,(R u80 Z708 80)⟩,⟨(R u93 Z1592 93),(R Z5103 u14 14),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5713,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3023,Z6813,Z3023,Z3023⟩⟩,⟨⟨Z1042,Z4538,Z1042,Z1042⟩,⟨Z1831,(R Z5357 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2549 113),Z5816,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3209,(R (R Z7015 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R Z7568 u24 24),(R u65 Z116 65)⟩,⟨Z1316,(R (R Z4767 u14 14) u72 72),Z1316,Z1316⟩,⟨(R Z2052 u39 39),(R (R Z5484 u39 39) u103 103),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2764,(R Z6356 u24 24),Z2764,Z2764⟩⟩,⟨⟨Z360,Z3859,(R (R (R Z7717 u28 28) u64 64) u128 128),Z360⟩,⟨(R u29 Z1472 29),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2239,Z5621,Z2239,Z2239⟩,⟨Z2893,(R (R Z6652 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4277 u84 84),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1654 u128 128),(R Z5127 u14 14),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2420 109),Z5742,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3045,(R Z6834 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R Z1118 u24 24),Z4588,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1852,(R Z5380 u84 84),Z1852,Z1852⟩,⟨(R u49 Z2586 49),Z5853,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3325,(R (R Z7151 u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,(R Z7309 u28 28),(R u65 Z22 65)⟩,⟨Z1145,(R (R Z4636 u39 39) u103 103),Z1145,Z1145⟩,⟨(R u109 Z1905 109),(R Z5408 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2644,Z5980,Z2644,Z2644⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3724,(R (R Z7638 u24 24) u28 28),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1356,(R Z4811 u72 72),Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z5526,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,(R Z6468 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u106 Z495 106),Z3939,Z7754,(R u106 Z495 106)⟩,⟨(R u29 Z1502 29),(R Z4900 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2276,Z5666,Z2276,Z2276⟩,⟨(R u106 Z2978 106),Z6734,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z929,Z4386,Z929,Z929⟩,⟨(R u106 Z1756 106),(R Z5163 u14 14),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2502 49),Z5776,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3092,(R (R Z6868 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R (R Z7369 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1193,Z4698,Z1193,Z1193⟩,⟨Z1957,Z5432,Z1957,Z1957⟩,⟨(R Z2676 u84 84),(R Z6056 u24 24),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z259,Z3769,(R (R (R Z7672 u24 24) u64 64) u128 128),Z259⟩,⟨Z1391,(R (R (R Z4830 u39 39) u72 72) u103 103),Z1391,Z1391⟩,⟨(R u106 Z2184 106),(R (R Z5563 u39 39) u103 103),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z2836 u103 103),(R (R (R Z6532 u28 28) u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4040 u72 72),(R (R Z7811 u64 64) u128 128),(R u79 Z557 79)⟩,⟨(R u29 Z1554 29),(R Z5088 u14 14),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2316 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3002,Z6774,Z3002,Z3002⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4483 u39 39) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1819,(R Z5190 u14 14),Z1819,Z1819⟩,⟨(R u113 Z2521 113),Z5804,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6975 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3578,(R Z7505 u24 24),Z87⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨Z2030,Z5460,Z2030,Z2030⟩,⟨Z2743,(R Z6188 u24 24),Z2743,Z2743⟩⟩,⟨⟨Z298,Z3826,(R Z7698 u28 28),Z298⟩,⟨Z1440,(R Z4855 u72 72),Z1440,Z1440⟩,⟨Z2223,Z5599,Z2223,Z2223⟩,⟨Z2873,Z6604,Z2873,Z2873⟩⟩,⟨⟨(R Z722 u77 77),(R (R (R Z4160 u14 14) u39 39) u103 103),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1606,(R Z5110 u14 14),Z1606,Z1606⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5721,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3030,(R Z6819 u24 24),Z3030,Z3030⟩⟩,⟨⟨(R u93 Z1076 93),Z4550,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,(R Z5364 u84 84),Z1835,Z1835⟩,⟨(R u113 Z2553 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3233 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R Z7580 u28 28),(R u65 Z126 65)⟩,⟨(R Z1329 u28 28),(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2068,Z5494,Z2068,Z2068⟩,⟨Z2771,Z6412,Z2771,Z2771⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3864,(R (R (R Z7726 u28 28) u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1476 29),(R Z4874 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2247,(R (R Z5628 u39 39) u103 103),Z2247,Z2247⟩,⟨(R u113 Z2933 113),Z6668,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4284 u39 39) u84 84) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5133 u14 14),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2456 u64 64),Z5746,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3049,Z6840,Z3049,Z3049⟩⟩,⟨⟨Z1124,Z4602,Z1124,Z1124⟩,⟨Z1856,(R Z5385 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2590 49),Z5857,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3331,(R Z7176 u24 24),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,Z7326,(R u65 Z26 65)⟩,⟨Z1167,(R (R Z4643 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1925,(R Z5412 u84 84),Z1925,Z1925⟩,⟨Z2648,Z5996,Z2648,Z2648⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3735,(R Z7646 u24 24),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1360,(R Z4815 u72 72),Z1360,Z1360⟩,⟨(R u106 Z2170 106),(R (R Z5534 u39 39) u103 103),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2805,(R Z6484 u24 24),Z2805,Z2805⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z3986 u72 72) u84 84),Z7770,(R u106 Z505 106)⟩,⟨(R u29 Z1509 29),(R (R Z5073 u14 14) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2285,Z5671,Z2285,Z2285⟩,⟨(R u106 Z2984 106),Z6742,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R Z933 u84 84),Z4428,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1788 u39 39),(R (R (R Z5168 u14 14) u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2508 113),Z5783,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3099 u128 128),Z6874,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,Z7383,(R u1 Z44 1)⟩,⟨Z1198,Z4706,Z1198,Z1198⟩,⟨Z1963,Z5438,Z1963,Z1963⟩,⟨(R Z2680 u84 84),Z6072,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z272 u14 14),Z3793,(R Z7678 u24 24),(R Z272 u14 14)⟩,⟨Z1395,(R Z4838 u72 72),Z1395,Z1395⟩,⟨(R u106 Z2188 106),Z5574,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2840,Z6552,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4126 u14 14) u84 84),(R (R Z7822 u64 64) u128 128),(R u12 Z574 12)⟩,⟨(R u29 Z1566 29),(R Z5093 u14 14),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2322 109),Z5699,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3008,Z6799,Z3008,Z3008⟩⟩,⟨⟨Z988,Z4512,Z988,Z988⟩,⟨Z1823,(R Z5317 u84 84),Z1823,Z1823⟩,⟨(R u49 Z2525 49),Z5808,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3180 u64 64),(R Z6984 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R Z7520 u28 28),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R (R Z4755 u14 14) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,Z5472,Z2044,Z2044⟩,⟨Z2751,(R (R Z6232 u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨Z306,Z3842,(R Z7705 u28 28),Z306⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4859 u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2230,Z5607,Z2230,Z2230⟩,⟨Z2882,Z6620,Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4180 u14 14),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5114 u14 14),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2365 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3034,(R Z6823 u24 24),Z3034,Z3034⟩⟩,⟨⟨Z1091,(R (R Z4560 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1843,(R Z5370 u84 84),Z1843,Z1843⟩,⟨(R u113 Z2557 113),(R (R Z5830 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3258 u128 128),(R Z7096 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R (R (R Z7587 u28 28) u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1337,(R (R Z4797 u72 72) u84 84),Z1337,Z1337⟩,⟨(R (R Z2078 u72 72) u103 103),Z5502,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2775,Z6428,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z421 1),Z3874,(R (R (R Z7732 u28 28) u64 64) u128 128),(R u1 Z421 1)⟩,⟨(R u93 Z1485 93),(R (R (R Z4879 u39 39) u72 72) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2251 12),Z5644,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2946,(R (R Z6688 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4298 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5140 u14 14) u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5752,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3054,(R (R Z6847 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z1131,Z4612,Z1131,Z1131⟩,⟨Z1860,(R Z5389 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z5863,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3339,(R (R Z7227 u24 24) u28 28),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,(R (R (R Z7342 u24 24) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1177,(R (R Z4648 u39 39) u103 103),Z1177,Z1177⟩,⟨Z1940,(R Z5416 u84 84),Z1940,Z1940⟩,⟨Z2652,Z6012,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R Z1381 u28 28),(R Z4821 u72 72),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u106 Z2175 106),Z5541,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2817,(R Z6496 u28 28),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z516 12),(R (R (R Z4018 u39 39) u72 72) u103 103),(R (R Z7786 u64 64) u128 128),(R u12 Z516 12)⟩,⟨(R u93 Z1530 93),(R (R Z5079 u14 14) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2300 45),Z5677,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2988 106),Z6759,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z945,(R (R Z4440 u39 39) u103 103),Z945,Z945⟩,⟨Z1801,(R Z5179 u14 14),Z1801,Z1801⟩,⟨(R u113 Z2512 113),Z5788,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3103 u128 128),(R Z6889 u24 24),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R (R Z7396 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1231,Z4712,Z1231,Z1231⟩,⟨Z1969,Z5443,Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z290,Z3800,(R (R (R Z7687 u24 24) u64 64) u128 128),Z290⟩,⟨Z1405,(R Z4846 u72 72),Z1405,Z1405⟩,⟨Z2199,Z5579,Z2199,Z2199⟩,⟨Z2852,(R (R Z6568 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4140 u14 14),(R (R Z7829 u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5099 u14 14),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2329,Z5705,Z2329,Z2329⟩,⟨Z3015,(R Z6806 u24 24),Z3015,Z3015⟩⟩,⟨⟨Z1005,(R (R Z4522 u39 39) u103 103),Z1005,Z1005⟩,⟨Z1827,(R Z5341 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2529 49),Z5812,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3205 u128 128),(R Z6988 u28 28),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,Z7552,(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),(R (R (R (R Z4760 u14 14) u39 39) u72 72) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2048,Z5478,Z2048,Z2048⟩,⟨Z2757,Z6276,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z343 79),Z3848,(R (R (R Z7711 u28 28) u64 64) u128 128),(R u79 Z343 79)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z4864 u72 72),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2235,Z5615,Z2235,Z2235⟩,⟨Z2889,Z6632,Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R Z4188 u14 14),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u80 Z1640 80),(R Z5122 u14 14),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2394 45),(R (R Z5730 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3041,(R Z6830 u28 28),Z3041,Z3041⟩⟩,⟨⟨Z1113,Z4570,Z1113,Z1113⟩,⟨Z1848,(R Z5376 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2576 49),(R (R Z5834 u39 39) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3263,(R (R (R Z7117 u24 24) u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3679,Z7613,(R u12 Z150 12)⟩,⟨Z1345,(R Z4802 u72 72),Z1345,Z1345⟩,⟨(R Z2082 u72 72),Z5510,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2779,Z6444,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z441 65),Z3878,(R (R Z7740 u64 64) u128 128),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),(R Z4889 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2261 12),Z5648,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2964,Z6704,Z2964,Z2964⟩⟩,⟨⟨Z897,(R (R Z4338 u39 39) u103 103),Z897,Z897⟩,⟨Z1735,(R Z5153 u14 14),Z1735,Z1735⟩,⟨(R u80 Z2476 80),Z5760,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6855 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z1135,(R (R Z4627 u39 39) u103 103),Z1135,Z1135⟩,⟨Z1864,(R (R (R Z5394 u39 39) u84 84) u103 103),Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z5868,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3357,(R Z7240 u28 28),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36069 ok36069)
