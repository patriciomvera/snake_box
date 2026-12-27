import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s22415 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918828892922937388) (lf 57349) (lf 57349)) (node (lf 61026184060943) (lf 954863182198341686) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 8707529812508821061644) (lf 61028331806735) (lf 61028331806735)) (lf 1085497268139327664)) (node (node (lf 11476787339) (lf 1080976068271767619) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 9150666036628746534988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135254360342678) (lf 130851414065166) (lf 135254360342678) (lf 135254360342678)) (lf 8121131113)) (node (node (lf 5838659603) (lf 963880277192015900) (lf 5838659603) (lf 5838659603)) (node (lf 4094009373) (lf 1130504671606538262) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 8781541983078813581350) (lf 16443613413) (lf 16443613413)) (lf 3440925)) (node (node (lf 11879637157) (lf 9298122878036193493036) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874311) (lf 1130537662727225452) (lf 57729796874311) (lf 57729796874311)) (lf 68726792233005) (lf 3408215))) (node (node (node (lf 7158066364012550996100) (lf 954862087988478004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781442908838841073806) (lf 9298239977124063477814) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965257) (lf 8707610877302113878028) (lf 7583965257) (lf 7583965257)) (lf 112434676557187077582389300)) (node (node (lf 918828891447050372) (lf 1117024657037197347) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968320663) (lf 9298276023513268551766) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 9002839851673342902292) (lf 6241820749) (lf 6241820749)) (lf 2072701)) (node (node (lf 153935386165268) (lf 1080981565829988380) (lf 153935386165268) (lf 153935386165268)) (node (lf 1564855) (lf 1130533259983028262) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 8707746009480191049784) (lf 7986798631) (lf 7986798631)) (lf 3506477)) (node (node (lf 15637881009) (lf 1135002771931004974) (lf 15637881009) (lf 15637881009)) (node (lf 114912455598217) (lf 6493920521460625080328) (lf 114912455598217) (lf 114912455598217)) (lf 130307497500845) (lf 3211625))) (node (node (node (lf 13221666949) (lf 109955995164736) (lf 13221666949) (lf 13221666949)) (node (lf 132503030849709) (lf 117653516173376) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 108861046964236) (lf 1744981) (lf 1744981)) (lf 134705544077493)) (node (node (lf 3288440841) (lf 963864884028997660) (lf 3288440841) (lf 3288440841)) (node (lf 8120639541) (lf 1130534357481406472) (lf 8120639541) (lf 8120639541)) (node (lf 1802448) (lf 135249863294996) (lf 1802448) (lf 1802448)) (lf 925761)) (node (node (lf 319523) (lf 9297969755648862617644) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 16845832248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757368004680) (lf 8707800059272789360708) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506491)) (node (node (lf 15771984011) (lf 8855256909476329340980) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 96766150443016) (lf 1679437) (lf 1679437)) (lf 131957436268774) (lf 3219847))) (node (node (node (lf 11208351879) (lf 138546787147840) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 954873077803106376) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 8781713105571002810380) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905775440055)) (node (node (lf 1220629) (lf 100059853537308) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 1130511268139532302) (lf 2056381) (lf 2056381)) (node (lf 1990819) (lf 127553416003606) (lf 1990819) (lf 1990819)) (lf 3391755)) (node (node (lf 99517413499013) (lf 9150485875051465343020) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 1130537660177088582) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150666052579048063176) (lf 127557308317776) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375433)) (node (node (lf 130304007577765) (lf 7896125296833490157620) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 5460875833932270125068) (lf 130305886871693) (lf 130305886871693)) (lf 7584161841) (lf 109955995164700)))) (node (node (node (node (lf 1204357) (lf 1080971124496269356) (lf 1204357) (lf 1204357)) (node (lf 91276186993368266130636814) (lf 1135007169977516086) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929465414) (lf 6124994649384040972300) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662515)) (node (node (lf 1946263563) (lf 1135019264605519939) (lf 1946263563) (lf 1946263563)) (node (lf 9002857885867424645268) (lf 1117009263874179150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 8781713106670514438158) (lf 761931) (lf 761931)) (lf 136905775554793)) (node (node (lf 14429642899) (lf 112155421147164) (lf 14429642899) (lf 14429642899)) (node (lf 12685058221) (lf 16845553686) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 7674674293757002055728) (lf 16443547813) (lf 16443547813)) (lf 3178789)) (node (node (lf 12416589991) (lf 8855247898978539700270) (lf 12416589991) (lf 12416589991)) (node (lf 44535120437257) (lf 5239505895649074839560) (lf 44535120437257) (lf 44535120437257)) (lf 132507057873069) (lf 3359067))) (node (node (node (lf 4630618117) (lf 1116991674574110772) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 954873077803057216) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 9076590794773249785868) (lf 16174948553) (lf 16174948553)) (lf 139104664576213)) (node (node (lf 5301723143) (lf 1135039058432458864) (lf 5301723143) (lf 5301723143)) (node (lf 9076626847213796245654) (lf 137998775836694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 8560172037099036901396) (lf 6241755165) (lf 6241755165)) (lf 1139548161054703836)) (node (node (lf 221203) (lf 1135043453861691420) (lf 221203) (lf 221203)) (node (lf 565315) (lf 1130504673351368752) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 114361557975096) (lf 15638257863) (lf 15638257863)) (lf 3211569)) (node (node (lf 1044936280432230564) (lf 8855355985369596788782) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8560226109437932765320) (lf 7674512142180183867400) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8855504637150434525356) (lf 3506539))) (node (node (node (lf 2617319431) (lf 10939383872) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 963886874261880896) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879364) (lf 114358605185036) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9150688575524852891828)) (node (node (lf 1225005487863463944) (lf 95661806960668) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16711622839) (lf 1130504670935449612) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 9076897043945958047764) (lf 1892581) (lf 1892581)) (lf 3187075)) (node (node (lf 1400995) (lf 8855256905078282829868) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 1130538758749208632) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404873) (lf 130855037943876) (lf 132506789404873) (lf 132506789404873)) (lf 3408193)) (node (node (lf 26941055082509) (lf 98961281515572) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 108860778528776) (lf 59928820162573) (lf 59928820162573)) (lf 131407344877742) (lf 3539325))) (node (node (node (lf 13356032135) (lf 1080973869248479299) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 9150666034429723279432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 82472901722126) (lf 1761367) (lf 1761367)) (lf 1117028513516142806)) (node (node (lf 5704687637) (lf 1116992771199516700) (lf 5704687637) (lf 5704687637)) (node (lf 1466539) (lf 1130537656418992142) (lf 1466539) (lf 1466539)) (node (lf 7852597349) (lf 96768029491236) (lf 7852597349) (lf 7852597349)) (lf 3457297)) (node (node (lf 10846928735012479320070) (lf 7896125292435443646508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 1130534362313244752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 129757942218856) (lf 15906726091) (lf 15906726091)) (lf 3391821)) (node (node (lf 130303739076749) (lf 1116991671688085556) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 7674485122781442850828) (lf 130306155323533) (lf 130306155323533)) (lf 132507192107217) (lf 116553870237724)))) (node (node (node (node (lf 1204359) (lf 900827139535339566) (lf 1204359) (lf 1204359)) (node (lf 105015240155279) (lf 9150485880549023481910) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929432590) (lf 6125057699778824273932) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9224480056519836713138)) (node (node (lf 5167751181) (lf 138549404860494) (lf 5167751181) (lf 5167751181)) (node (lf 65424767508503) (lf 1117024657037197390) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 7674593213570546450452) (lf 1810643) (lf 1810643)) (lf 136905708437736)) (node (node (lf 14429905047) (lf 1117004865827602460) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 1130537656955863062) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 108863462883376) (lf 7449944167) (lf 7449944167)) (lf 3326245)) (node (node (lf 15637733513) (lf 9150404811357684154414) (lf 15637733513) (lf 15637733513)) (node (lf 12101532530700077023240) (lf 7305541231908302716936) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 139104396091621) (lf 3539291))) (node (node (node (lf 9463472261) (lf 963877534855512118) (lf 9463472261) (lf 9463472261)) (node (lf 4362477615) (lf 1135017065582231616) (lf 4362477615) (lf 4362477615)) (node (lf 7718215763) (lf 8560117989505461846028) (lf 7718215763) (lf 7718215763)) (lf 139104933028053)) (node (node (lf 11745222791) (lf 1135043458626453624) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558581) (lf 1130485978969063432) (lf 35737953558581) (lf 35737953558581)) (node (lf 2072797) (lf 114359142055956) (lf 2072797) (lf 2072797)) (lf 9335178535360133824700)) (node (node (lf 10478164998020038606868) (lf 7895990184446622285868) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1614019) (lf 16845766704) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 127555697705016) (lf 16577781959) (lf 16577781959)) (lf 3522869)) (node (node (lf 1044936280432214152) (lf 1135002771931119662) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1663051) (lf 6124994647185017716744) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 3457393))) (node (node (node (lf 2617434119) (lf 117658683621440) (lf 2617434119) (lf 2617434119)) (node (lf 7717969971) (lf 1080981565829988416) (lf 7717969971) (lf 7717969971)) (node (lf 12544308438262509764628) (lf 127552744914956) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8121147479)) (node (node (lf 1225023082331209736) (lf 98960341893148) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 499755) (lf 16845471756) (lf 499755) (lf 499755)) (node (lf 1876131) (lf 96767089967126) (lf 1876131) (lf 1876131)) (lf 3326211)) (node (node (lf 10773348923200854310916) (lf 954857684640202796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 1130534361507938372) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803301) (lf 114362497499206) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)) (node (node (lf 90671650296583557193433100) (lf 1116991671687970868) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827885064449117683724) (lf 127552476479496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 62129856946225) (lf 3211649))) (node (node (node (lf 13490004103) (lf 1117002671837872200) (lf 13490004103) (lf 13490004103)) (node (lf 99517816152213) (lf 1135019264605536332) (lf 99517816152213) (lf 99517816152213)) (node (lf 12617996332616565440534) (lf 96766553096206) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1112522164304265398)) (node (node (lf 98966046916740) (lf 5235015708) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548349) (lf 828743699054944276) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 114360215797796) (lf 7315693605) (lf 7315693605)) (lf 3375385)) (node (node (lf 12282355879) (lf 963864884029276204) (lf 12282355879) (lf 12282355879)) (node (lf 963880284776317062) (lf 16846258284) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023324234301610) (lf 130857722298476) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359055)) (node (node (lf 8707655931444491223180) (lf 8855401024664405458996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 6051198665889813790732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057856721) (lf 136350381572124)))) (node (node (node (node (lf 1335435) (lf 98966985769012) (lf 1335435) (lf 1335435)) (node (lf 105015105872015) (lf 9150539923744552026166) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465225) (lf 9002749775282748817420) (lf 5436465225) (lf 5436465225)) (lf 68727597867093)) (node (node (lf 94567463469188) (lf 1135023665269669972) (lf 94567463469188) (lf 94567463469188)) (node (lf 93696104730989123407757334) (lf 9298239993616737894484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 8707655917696434176020) (lf 2056403) (lf 2056403)) (lf 136905574121656)) (node (node (lf 3825393673) (lf 138546787237916) (lf 3825393673) (lf 3825393673)) (node (lf 4228309039) (lf 1130512369261789222) (lf 4228309039) (lf 4228309039)) (node (lf 7986864231) (lf 130853695766576) (lf 7986864231) (lf 7986864231)) (lf 3309863)) (node (node (lf 12416491657) (lf 954858784151830574) (lf 12416491657) (lf 12416491657)) (node (lf 128107132035271) (lf 6493893499862860808200) (lf 128107132035271) (lf 128107132035271)) (lf 139104396091565) (lf 3195235))) (node (node (node (lf 10000375941) (lf 1116999922186387510) (lf 10000375941) (lf 10000375941)) (node (lf 7583703085) (lf 1080976068271767616) (lf 7583703085) (lf 7583703085)) (node (lf 16309215443) (lf 7674728317161321299980) (lf 16309215443) (lf 16309215443)) (lf 136905641074869)) (node (node (lf 5435940877) (lf 94562295316508) (lf 5435940877) (lf 5435940877)) (node (lf 66524816023607) (lf 1130512367248523272) (lf 66524816023607) (lf 66524816023607)) (node (lf 6376054863) (lf 127553281785876) (lf 6376054863) (lf 6376054863)) (lf 1024113)) (node (node (lf 1564823) (lf 7527082324569524437036) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 1130537658700693552) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 108864805060676) (lf 1908841) (lf 1908841)) (lf 3506487)) (node (node (lf 11611234443) (lf 819754092523339828) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 90169080578056) (lf 15772262603) (lf 15772262603)) (lf 7449927759) (lf 3252619))) (node (node (node (lf 10134560903) (lf 131948912074816) (lf 10134560903) (lf 10134560903)) (node (lf 16308953267) (lf 1135039055815114816) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 135249326424076) (lf 134705007206597) (lf 134705007206597)) (lf 113038991888536552793096246)) (node (node (lf 12013723795) (lf 963869282075574300) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455200006170) (lf 1130534357749841932) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892515) (lf 107762206408726) (lf 1892515) (lf 1892515)) (lf 3514795)) (node (node (lf 15369347237) (lf 1135001672419377196) (lf 15369347237) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 16845946950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803273) (lf 130855172161606) (lf 136905372803273) (lf 136905372803273)) (lf 3342661)) (node (node (lf 130304007577771) (lf 8855337974269622157364) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 135249057988616) (lf 130306155323595) (lf 130306155323595)) (lf 7584210993) (lf 98960543219740))) (node (node (node (lf 80396297311661228071944203) (lf 112155421147203) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 134702591025317) (lf 9298113888429124780108) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 107761669537806) (lf 135804116164759) (lf 135804116164759)) (lf 66528440393785)) (node (node (lf 954862087049461892) (lf 136347495432220) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389140541) (lf 9932333076) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 7674638259462424887334) (lf 15906709733) (lf 15906709733)) (lf 3490073)) (node (node (lf 15503515783) (lf 8855392013067104190508) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 1130533264412213352) (lf 1646665) (lf 1646665)) (lf 68727060930605) (lf 3391829)) (node (node (lf 1433647) (lf 9298276004821570879540) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 7305577262904345001996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1085498367919587504) (lf 810742501865848876))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918841537910636588) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 963870381587300406) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 8781316788803793485836) (lf 43435743043599) (lf 43435743043599)) (lf 7986913395)) (node (node (lf 13624270987) (lf 1080976073842098252) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 9298239989218691383372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135254360244374) (lf 135249460641806) (lf 135254360244374) (lf 135254360244374)) (lf 8121131065)) (node (node (lf 5838921751) (lf 1080973869248479260) (lf 5838921751) (lf 5838921751)) (node (lf 8389107757) (lf 1130511268676403222) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 127554489745446) (lf 15906676933) (lf 15906676933)) (lf 3473693)) (node (node (lf 12416508069) (lf 9150666019036560490540) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 1130537662861443182) (lf 44535120453641) (lf 44535120453641)) (lf 110016824881924623630630956) (lf 3424599))) (node (node (node (lf 4630585349) (lf 963869287243235380) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715651726) (lf 9298276005921082507318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 6789194529629104635916) (lf 14027432137) (lf 14027432137)) (lf 139104933028083)) (node (node (lf 112161729912964) (lf 1117024659922944112) (lf 112161729912964) (lf 112161729912964)) (node (lf 7010591510958326464662) (lf 9298276037806919712880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 7305793440084505690132) (lf 8389369941) (lf 8389369941)) (lf 8389566573)) (node (node (lf 153935386165256) (lf 1135024762163740700) (lf 153935386165256) (lf 153935386165256)) (node (lf 1564847) (lf 1130534359494672422) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 7674737348549831868472) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 15637815433) (lf 8855337970971087274030) (lf 15637815433) (lf 15637815433)) (node (lf 128106595131529) (lf 6789068426640514777096) (lf 128106595131529) (lf 128106595131529)) (lf 139104127393965) (lf 3260777))) (node (node (node (lf 13221798021) (lf 109964249595968) (lf 13221798021) (lf 13221798021)) (node (lf 16174686383) (lf 131948912164928) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158341) (lf 8560181039900245147660) (lf 64327135158341) (lf 64327135158341)) (lf 9298276040563618513108)) (node (node (lf 5435924489) (lf 1080958476085461020) (lf 5435924489) (lf 5435924489)) (node (lf 8120705081) (lf 1130538755527983112) (lf 8120705081) (lf 8120705081)) (node (lf 843877) (lf 8781695095570539806740) (lf 843877) (lf 843877)) (lf 8389599297)) (node (node (lf 352291) (lf 7379517379178834346028) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 1130531062167699512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196226605860044872) (lf 9002947964452679057476) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3277117)) (node (node (lf 8633859947400709554314) (lf 9150404814656219037748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 7674674271766769500168) (lf 44535388921925) (lf 44535388921925)) (lf 1080995317913796782) (lf 3416479))) (node (node (node (lf 13355835527) (lf 918844280247222339) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 1135017065582280776) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 9003074034455920082956) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905775308983)) (node (node (lf 1946329107) (lf 900819985864507420) (lf 1946329107) (lf 1946329107)) (node (lf 1564851) (lf 1130512367651176462) (lf 1564851) (lf 1564851)) (node (lf 8929278100447367282850) (lf 129752439291926) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490059)) (node (node (lf 125906229502117) (lf 9298059827641410191404) (lf 125906229502117) (lf 125906229502117)) (node (lf 47833655336967) (lf 1130538759688732742) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449976939) (lf 129756331606096) (lf 7449976939) (lf 7449976939)) (lf 3408201)) (node (node (lf 130304007577741) (lf 8855355988668131672116) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 6493893502061884063756) (lf 121510062301381) (lf 121510062301381)) (lf 62129454063665) (lf 112161125400604)))) (node (node (node (node (lf 1335429) (lf 1116987276527599660) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 7822320307239519846454) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100948774286038799349235726) (lf 7231799293808627335180) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880275)) (node (node (lf 5167489029) (lf 1135019269370642508) (lf 5167489029) (lf 5167489029)) (node (lf 1499191) (lf 1135023662652096590) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 7674521155976508391444) (lf 778315) (lf 778315)) (lf 136905775554745)) (node (node (lf 118209782145171) (lf 954875276826345500) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091061) (lf 1130531059885998102) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 101166881374256) (lf 15369543845) (lf 15369543845)) (lf 3195173)) (node (node (lf 11879637129) (lf 819750793988456494) (lf 11879637129) (lf 11879637129)) (node (lf 57729259970569) (lf 5460866824533992112136) (lf 57729259970569) (lf 57729259970569)) (lf 139104127639757) (lf 3391835))) (node (node (node (lf 2483200005) (lf 1135006073083625524) (lf 2483200005) (lf 2483200005)) (node (lf 35737416622125) (lf 963880277192015936) (lf 35737416622125) (lf 35737416622125)) (node (lf 131955422757064) (lf 7231952416195958210572) (lf 131955422757064) (lf 131955422757064)) (lf 139104664576181)) (node (node (lf 5301985295) (lf 1135039055815114819) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 137999849668635) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 7674737328758622568468) (lf 8389369885) (lf 8389369885)) (lf 1139548161054703804)) (node (node (lf 221195) (lf 6641611587432091074604) (lf 221195) (lf 221195)) (node (lf 581699) (lf 1130511270421233712) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 8560226100085774745656) (lf 16577847527) (lf 16577847527)) (lf 3391797)) (node (node (lf 1044931881714614408) (lf 9298077843139431333934) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1044945627757707400) (lf 81372987424776) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9298240007368015970476) (lf 3195245))) (node (node (node (lf 4764803079) (lf 5235040320) (lf 4764803079) (lf 4764803079)) (node (lf 3691421747) (lf 1080980466318344256) (lf 3691421747) (lf 3691421747)) (node (lf 12544200348022960848916) (lf 8560226075896518934540) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 9298262528114529304756)) (node (node (lf 1225023080049508360) (lf 900815587817930780) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16711622837) (lf 1130511268005314572) (lf 16711622837) (lf 16711622837)) (node (lf 1925349) (lf 90170020102166) (lf 1925349) (lf 1925349)) (lf 3195139)) (node (node (lf 1466531) (lf 900814488306450476) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 1130512371275055172) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175145191) (lf 134153572876356) (lf 16175145191) (lf 16175145191)) (lf 3440961)) (node (node (lf 59926672416805) (lf 954862082686713908) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 9002902895471056437256) (lf 59928551661581) (lf 59928551661581)) (lf 1974385) (lf 3359103))) (node (node (node (lf 1122313) (lf 1080973874818842696) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593222676) (lf 9298239987019668127816) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 47834326425623) (lf 91268994875406) (lf 47834326425623) (lf 47834326425623)) (lf 1117028513516142774)) (node (node (lf 46732801187861) (lf 1135007169977434140) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056371) (lf 1130538755930636302) (lf 2056371) (lf 2056371)) (node (lf 7047258181) (lf 107763145932836) (lf 7047258181) (lf 7047258181)) (lf 3358995)) (node (node (lf 10847144912193109418018) (lf 8855355984270085161004) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023060679) (lf 1130537660848177232) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 130857453863016) (lf 15906726059) (lf 15906726059)) (lf 3457357)) (node (node (lf 130304812884109) (lf 1135006070466002996) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 78074720927756) (lf 130306960629957) (lf 130306960629957)) (lf 132507192107185) (lf 131952334995484)))) (node (node (node (node (lf 1335431) (lf 1080971124630487086) (lf 1335431) (lf 1335431)) (node (lf 131403519221903) (lf 9298059833138968330294) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 6789140486433576091660) (lf 1712209) (lf 1712209)) (lf 2007157)) (node (node (lf 42334217805837) (lf 138546787237955) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 1135039055815114830) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 7674638249566820237332) (lf 1810635) (lf 1810635)) (lf 1121531563521933496)) (node (node (lf 963870385950048390) (lf 1135019264605519900) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 1130538756467507222) (lf 4362592311) (lf 4362592311)) (node (lf 7986815079) (lf 114361021104176) (lf 7986815079) (lf 7986815079)) (lf 3162407)) (node (node (lf 12416589989) (lf 9297978763947629002798) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614661) (lf 7674476113383164837896) (lf 114912455614661) (lf 114912455614661)) (lf 132507057823949) (lf 3318163))) (node (node (node (lf 10000343173) (lf 1080963973643788342) (lf 10000343173) (lf 10000343173)) (node (lf 7583703087) (lf 112155421147200) (lf 7583703087) (lf 7583703087)) (node (lf 14430150867) (lf 8707691942095406694412) (lf 14430150867) (lf 14430150867)) (lf 139104933028021)) (node (node (lf 95667109314694) (lf 783720896249823260) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825655861) (lf 1130494775062216712) (lf 3825655861) (lf 3825655861)) (node (lf 14832804045) (lf 8560226080294565445652) (lf 14832804045) (lf 14832804045)) (lf 974959)) (node (node (lf 10478164998020038606860) (lf 8855220876281263800364) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630403) (lf 1130531061630828592) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 130854232637496) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 3154485291) (lf 9150539919346505515054) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 7305586267904576503816) (lf 5302231115) (lf 5302231115)) (lf 7584211023) (lf 3482023))) (node (node (node (lf 4764917767) (lf 117653516083264) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 1117010363385823296) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 129751768203276) (lf 134704470319301) (lf 134704470319301)) (lf 8121147447)) (node (node (lf 82814444134824463330082835) (lf 900818886352863260) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 516147) (lf 1130531059214909452) (lf 516147) (lf 516147)) (node (lf 1925351) (lf 7674674279463350894614) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 10773348927598900822020) (lf 963864884029161516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 1130537660042870852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175145189) (lf 8707800060372300988486) (lf 16175145189) (lf 16175145189)) (lf 3178821)) (node (node (lf 90673421184014633310388236) (lf 1135006070465888308) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947084) (lf 129751499767816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584211049) (lf 94568939094044))) (node (node (node (lf 13490004101) (lf 1135017068199903304) (lf 13490004101) (lf 13490004101)) (node (lf 103916265447573) (lf 7896161338824648720460) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672278) (lf 7305739393590442262542) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2039929)) (node (node (lf 116558232961156) (lf 116553870213148) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362575925) (lf 1130504671472320532) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 127554355527716) (lf 7852564549) (lf 7852564549)) (lf 3408153)) (node (node (lf 15503581351) (lf 1080958476085739564) (lf 15503581351) (lf 15503581351)) (node (lf 1035937878814244998) (lf 16846274670) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 135255768875116) (lf 1941613) (lf 1941613)) (lf 3408207)) (node (node (lf 8707709976289488486540) (lf 9298122882434240004148) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 6124985642184786214924) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057660081) (lf 136347495456796)))) (node (node (node (node (lf 1597579) (lf 98960543318068) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 8855401025763917086774) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965263) (lf 6789149493632830849036) (lf 7583965263) (lf 7583965263)) (lf 68727597867061)) (node (node (lf 112159649513604) (lf 1135023662652096579) (lf 112159649513604) (lf 112159649513604)) (node (lf 101717107859607) (lf 9298276022413756923988) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 8781442893991406600212) (lf 2056395) (lf 2056395)) (lf 2072827)) (node (node (lf 3825377289) (lf 1080980466318344220) (lf 3825377289) (lf 3825377289)) (node (lf 516151) (lf 1130517866820010022) (lf 516151) (lf 516151)) (node (lf 7449927751) (lf 135251742343216) (lf 7449927751) (lf 7449927751)) (lf 3326247)) (node (node (lf 15637880997) (lf 963865983540789294) (lf 15637880997) (lf 15637880997)) (node (lf 114912455614601) (lf 7674485120582419595272) (lf 114912455614601) (lf 114912455614601)) (lf 132507057627309) (lf 3309923))) (node (node (node (lf 11074117765) (lf 1135007172595253302) (lf 11074117765) (lf 11074117765)) (node (lf 7583834161) (lf 1117004865827602496) (lf 7583834161) (lf 7583834161)) (node (lf 14430134419) (lf 107761535320076) (lf 14430134419) (lf 14430134419)) (lf 139104664461525)) (node (node (lf 3288457225) (lf 900814488306286620) (lf 3288457225) (lf 3288457225)) (node (lf 8120639543) (lf 16845438984) (lf 8120639543) (lf 8120639543)) (node (lf 778327) (lf 129752305074196) (lf 778327) (lf 778327)) (lf 1024065)) (node (node (lf 1564815) (lf 7822230229749414133804) (lf 1564815) (lf 1564815)) (node (lf 46734412161093) (lf 1130538758212337712) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751488355205487820872) (lf 8707755023276515573828) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522871)) (node (node (lf 15772000427) (lf 7379517383576880857140) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 7305658325498614562824) (lf 13758980235) (lf 13758980235)) (lf 7449731119) (lf 3342711))) (node (node (node (lf 11208302727) (lf 136350381572160) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 1135043453861691456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 8707908114877520871436) (lf 121510330671253) (lf 121510330671253)) (lf 136905775538391)) (node (node (lf 14161207443) (lf 1080962874132037660) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 1130537656284774412) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 108861718052886) (lf 1990891) (lf 1990891)) (lf 3547567)) (node (node (lf 12148056197) (lf 7527172396562072010796) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 1130531063107223622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081641) (lf 134153707094086) (lf 16712081641) (lf 16712081641)) (lf 3162439)) (node (node (lf 130303739125925) (lf 9150485879449511854132) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 8707908112678497615880) (lf 114912724082829) (lf 114912724082829)) (lf 7584194665) (lf 10939269148))) (node (node (node (lf 9597722763) (lf 954875282128011340) (lf 9597722763) (lf 9597722763)) (node (lf 103915996881045) (lf 8855401037858544992332) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 108861181181966) (lf 135804116066455) (lf 135804116066455)) (lf 8121147497)) (node (node (lf 116560313360516) (lf 138546787123228) (lf 116560313360516) (lf 116560313360516)) (node (lf 4094074925) (lf 16845537300) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 96768163708966) (lf 16443580645) (lf 16443580645)) (lf 3522841)) (node (node (lf 100617059360903) (lf 9150539918246993887276) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 1130534363923857512) (lf 44535120453701) (lf 44535120453701)) (lf 62129722466349) (lf 3424597)) (node (node (lf 26941189349415) (lf 900819985864589366) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 7674512144379207122956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8892402629997261095088) (lf 94568939257900))))) (node (node (node (node (node (lf 1106053) (lf 954857689941966892) (lf 1106053) (lf 1106053)) (node (lf 61027123585063) (lf 1080963973643763766) (lf 61027123585063) (lf 61027123585063)) (node (lf 52232104501263) (lf 9002677717688710758412) (lf 52232104501263) (lf 52232104501263)) (lf 16577896691)) (node (node (lf 909820592747806859) (lf 1117004865827602499) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9002839869819446395028) (lf 9298276018015710412876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 8707908115977032499214) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 66528306077753)) (node (node (lf 10256777044238822162438) (lf 1117002666804314140) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107741) (lf 1130512368188047382) (lf 8389107741) (lf 8389107741)) (node (lf 15906676901) (lf 130853024677926) (lf 15906676901) (lf 15906676901)) (lf 3490077)) (node (node (lf 11208532105) (lf 9298239971626505338924) (lf 11208532105) (lf 11208532105)) (node (lf 57729259986953) (lf 1130538762373087342) (lf 57729259986953) (lf 57729259986953)) (lf 110016382146554406048989228) (lf 3473751))) (node (node (node (lf 1409392645) (lf 1080962877555081268) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959783715618958) (lf 918844280247222336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579145) (lf 7674638245168773726220) (lf 132505178579145) (lf 132505178579145)) (lf 136905641320661)) (node (node (lf 1171471) (lf 1117024657037197379) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 137998104748044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 7674728321559367811092) (lf 6241820701) (lf 6241820701)) (lf 14020088509751603462204)) (node (node (lf 153935386148872) (lf 1117024657037197340) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362543153) (lf 1130537658029604902) (lf 4362543153) (lf 4362543153)) (node (lf 16040927463) (lf 108863999754296) (lf 16040927463) (lf 16040927463)) (lf 3457327)) (node (node (lf 15637880969) (lf 9150485876150976970798) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035209) (lf 7231790284410349322248) (lf 128107132035209) (lf 128107132035209)) (lf 9298240007368016167116) (lf 3309929))) (node (node (node (lf 1105927) (lf 112161125400640) (lf 1105927) (lf 1105927)) (node (lf 16174686381) (lf 136347495546944) (lf 16174686381) (lf 16174686381)) (node (lf 64327672045637) (lf 8707754992490189996044) (lf 64327672045637) (lf 64327672045637)) (lf 9298276040563618513076)) (node (node (lf 5436219405) (lf 1116987273641295900) (lf 5436219405) (lf 5436219405)) (node (lf 12416639157) (lf 1130484879725854732) (lf 12416639157) (lf 12416639157)) (node (lf 942187) (lf 9003056024455457079316) (lf 942187) (lf 942187)) (lf 8389533761)) (node (node (lf 1351843) (lf 7527091331768779194412) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 1130534360702631992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605860028488) (lf 127556503011396) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3350935)) (node (node (lf 1417261) (lf 900818886352961588) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 101164197019656) (lf 59928820162629) (lf 59928820162629)) (lf 131957436268718) (lf 3441021))) (node (node (node (lf 11208417415) (lf 954873077803057219) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 8855392028460266979400) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 6493920524759159963662) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 135805995245751)) (node (node (lf 3557007381) (lf 918834384642424860) (lf 3557007381) (lf 3557007381)) (node (lf 1564843) (lf 16845488142) (lf 1564843) (lf 1564843)) (node (lf 1876069) (lf 130851950936086) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 8412526040113556504708) (lf 918828887218683948) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 16846028880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355938164705535279146) (lf 135253889826896) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3457353)) (node (node (lf 103915460010125) (lf 9298077846437966217268) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 6789041407241773760524) (lf 130306155323589) (lf 130306155323589)) (lf 111225344864161882050265136) (lf 112155286855708)))) (node (node (node (node (lf 1597573) (lf 1135001675037114412) (lf 1597573) (lf 1597573)) (node (lf 97318524510351) (lf 7896107283534492270646) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364581849158054887438) (lf 82472767504396) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16577880243)) (node (node (lf 3020136461) (lf 131948912164931) (lf 3020136461) (lf 3020136461)) (node (lf 31339772698647) (lf 1080981565829988430) (lf 31339772698647) (lf 31339772698647)) (node (lf 680011) (lf 82473304375316) (lf 680011) (lf 680011)) (lf 136905775456441)) (node (node (lf 12282159239) (lf 963882476215304220) (lf 12282159239) (lf 12282159239)) (node (lf 16980091053) (lf 1130533258909286422) (lf 16980091053) (lf 16980091053)) (node (lf 9003074085041038983332) (lf 107763951239216) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227941)) (node (node (lf 12416508041) (lf 7896026214343152943150) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874249) (lf 6051162634893771505672) (lf 57729796874249) (lf 57729796874249)) (lf 139104127639725) (lf 3440987))) (node (node (node (lf 4630683653) (lf 100066497396790) (lf 4630683653) (lf 4630683653)) (node (lf 3288719405) (lf 1080973869248479296) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 7674674273965792755724) (lf 1728595) (lf 1728595)) (lf 134706483601589)) (node (node (lf 9961593105863866925062) (lf 1135039060579942512) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653868811560468630) (lf 138001057775643) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810645) (lf 108861583835156) (lf 1810645) (lf 1810645)) (lf 1139548161054572732)) (node (node (lf 10478020865789331144716) (lf 783720897457799212) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 614467) (lf 1130512369932877872) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 8707800052675719594040) (lf 16040911047) (lf 16040911047)) (lf 3424565)) (node (node (lf 1044936279761125512) (lf 1080959575597367342) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044949476249747592) (lf 8559955857719852957704) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 9298226494919463764140) (lf 3244397))) (node (node (node (lf 2617368583) (lf 116559171977280) (lf 2617368583) (lf 2617368583)) (node (lf 3557187603) (lf 1117009263874179136) (lf 3557187603) (lf 3557187603)) (node (lf 12544308438262509879316) (lf 9002947933666353479692) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9298276040562678857908)) (node (node (lf 1225023082331226124) (lf 918829986595848220) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 136351858475188) (lf 1130512367516958732) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990885) (lf 7305658333195195957270) (lf 1990885) (lf 1990885)) (lf 3219847)) (node (node (lf 1351717) (lf 918828887084367916) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 16845930564) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835915977) (lf 135253084520516) (lf 136904835915977) (lf 136904835915977)) (lf 3473729)) (node (node (lf 59926672416781) (lf 963869282075672628) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 114358336749576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856946281) (lf 3383707))) (node (node (node (lf 73735) (lf 1117002666804314147) (lf 73735) (lf 73735)) (node (lf 101716973740181) (lf 9298276015816687157320) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 6789194530728616263694) (lf 65426780905495) (lf 65426780905495)) (lf 1117028513516011702)) (node (node (lf 117110136283283) (lf 109955995140124) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056363) (lf 1130485979774369812) (lf 2056363) (lf 2056363)) (node (lf 7047258149) (lf 108862657576996) (lf 7047258149) (lf 7047258149)) (lf 3391763)) (node (node (lf 10847144907794593103878) (lf 9150503889449974857772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023044231) (lf 1130538760359821392) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 134155988795496) (lf 16040943819) (lf 16040943819)) (lf 3490125)) (node (node (lf 6936768500368374268044) (lf 8855392017465150701620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 8707502790911056789516) (lf 121509793800333) (lf 121509793800333)) (lf 132507192074449) (lf 131948912074780)))) (node (node (node (node (lf 1597575) (lf 1135002774548742190) (lf 1597575) (lf 1597575)) (node (lf 96218744414351) (lf 1080963973643878454) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434573) (lf 90169349013516) (lf 62127843434573) (lf 62127843434573)) (lf 68727329415253)) (node (node (lf 112711552835723) (lf 1080980466318344259) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855638) (lf 1135043453861691470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 96766955749396) (lf 2056413) (lf 2056413)) (lf 136905708437688)) (node (node (lf 1543675913) (lf 131948912164892) (lf 1543675913) (lf 1543675913)) (node (lf 4362592303) (lf 1130504672680280102) (lf 4362592303) (lf 4362592303)) (node (lf 7047274567) (lf 127555160834096) (lf 7047274567) (lf 7047274567)) (lf 3211559)) (node (node (lf 11879620745) (lf 900815587818078254) (lf 11879620745) (lf 11879620745)) (node (lf 128106595147973) (lf 76974940848136) (lf 128106595147973) (lf 128106595147973)) (lf 132507057823917) (lf 3514795))) (node (node (node (lf 11074084997) (lf 1080971125167358006) (lf 11074084997) (lf 11074084997)) (node (lf 4362477613) (lf 954875276826345536) (lf 4362477613) (lf 4362477613)) (node (lf 16309199059) (lf 8781478918390379118604) (lf 16309199059) (lf 16309199059)) (lf 136905641205973)) (node (node (lf 1006739465) (lf 810742494416699420) (lf 1006739465) (lf 1006739465)) (node (lf 66524279136309) (lf 1130500272620437512) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353237) (lf 9002947938064399990804) (lf 16980353237) (lf 16980353237)) (lf 1720439936224313406)) (node (node (lf 85837127663780156267462668) (lf 9150368781461153497132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 1130533260654116912) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 134152767569976) (lf 15503777959) (lf 15503777959)) (lf 3408183)) (node (node (lf 90068884478223274941366282) (lf 9298122879135705120814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7181279307) (lf 7674521149379438624776) (lf 7181279307) (lf 7181279307)) (lf 7584210991) (lf 3195253))) (node (node (node (lf 4765048839) (lf 131948912050211) (lf 4765048839) (lf 4765048839)) (node (lf 16308936883) (lf 1135024762163740736) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 130851279847436) (lf 117112149942421) (lf 117112149942421)) (lf 66528440148023)) (node (node (lf 10134659219) (lf 918833285130780700) (lf 10134659219) (lf 10134659219)) (node (lf 516139) (lf 1062926485121359884) (lf 516139) (lf 516139)) (node (lf 1990887) (lf 101165136543766) (lf 1990887) (lf 1990887)) (lf 3449251)) (node (node (lf 12148121765) (lf 1080958476085624876) (lf 12148121765) (lf 12148121765)) (node (lf 7822338331541218279556) (lf 1130538759554515012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835899593) (lf 127556637229126) (lf 136904835899593) (lf 136904835899593)) (lf 3195205)) (node (node (lf 90673421238059478307651596) (lf 7822320306140008218676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114897932) (lf 130851011411976) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129856913489) (lf 94562496643100))) (node (node (node (lf 109960357789828) (lf 1135017065582231619) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702859493557) (lf 8855392030659290234956) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164807) (lf 7674674275065304383502) (lf 135804116164807) (lf 135804116164807)) (lf 8121147509)) (node (node (lf 116560313360530) (lf 117653516058652) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362575917) (lf 1130511268542185492) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 129753378816036) (lf 7852564517) (lf 7852564517)) (lf 3424537)) (node (node (lf 12282290311) (lf 1116987273641574444) (lf 12282290311) (lf 12282290311)) (node (lf 8486466154191170060422) (lf 16846323828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478797) (lf 135255903092846) (lf 68726792478797) (lf 68726792478797)) (lf 3457359)) (node (node (lf 8707709974640019669132) (lf 9150666023434607001652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 6493920523659648335884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132506789224625) (lf 138549404860444)))) (node (node (node (node (lf 1335443) (lf 900818892459933748) (lf 1335443) (lf 1335443)) (node (lf 7010555477762724118670) (lf 9298122883533751631926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448841) (lf 7305658327697637818380) (lf 5436448841) (lf 5436448841)) (lf 66528305913909)) (node (node (lf 918828891447050372) (lf 1080981565829988419) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669463) (lf 9150666042126304673878) (lf 135802102669463) (lf 135802102669463)) (node (lf 137453719142602) (lf 7674674278363839266836) (lf 137453719142602) (lf 137453719142602)) (lf 2056435)) (node (node (lf 1261038683465875464) (lf 1117009263874179100) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 516143) (lf 16845684774) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 7674728341350577111096) (lf 7449927719) (lf 7449927719)) (lf 3326251)) (node (node (lf 15637717129) (lf 1080959575597252654) (lf 15637717129) (lf 15637717129)) (node (lf 128106595147913) (lf 78074452492296) (lf 128106595147913) (lf 128106595147913)) (lf 139104127590605) (lf 3342691))) (node (node (node (lf 13221601413) (lf 1135014320695902262) (lf 13221601413) (lf 13221601413)) (node (lf 11216124835161333678124) (lf 1135019264605519936) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16309182611) (lf 8707745985290935238668) (lf 16309182611) (lf 16309182611)) (lf 139104664461493)) (node (node (lf 5435940873) (lf 918828887084204060) (lf 5435940873) (lf 5435940873)) (node (lf 4362543157) (lf 1130531058946473992) (lf 4362543157) (lf 4362543157)) (node (lf 778319) (lf 130851816718356) (lf 778319) (lf 778319)) (lf 991345)) (node (node (lf 12751913102) (lf 7896017206044386557996) (lf 12751913102) (lf 12751913102)) (node (lf 55531042086981) (lf 1130511270958104632) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605860044900) (lf 114362363281476) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359035)) (node (node (lf 11745452171) (lf 7527091336166825705524) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 91268592222216) (lf 15772246155) (lf 15772246155)) (lf 132507192090799) (lf 3449251))) (node (node (node (lf 13355786375) (lf 136347495456832) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 9150503904843137646664) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 8781695091172493295628) (lf 134704470204565) (lf 134704470204565)) (lf 136905775538359)) (node (node (lf 14161436819) (lf 1116991671687872540) (lf 14161436819) (lf 14161436819)) (node (lf 1548467) (lf 1130538755796418572) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 114359276273686) (lf 1925315) (lf 1925315)) (lf 3383707)) (node (node (lf 15369412773) (lf 900814488709169196) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1130533262130511942) (lf 1630279) (lf 1630279)) (node (lf 16175145161) (lf 135253218738246) (lf 16175145161) (lf 16175145161)) (lf 3293511)) (node (node (lf 130303739125901) (lf 9298059832039456702516) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 8781695088973470040072) (lf 130305886871749) (lf 130305886871749)) (lf 62129722695729) (lf 4496818204))) (node (node (node (lf 11476770955) (lf 954875276826345539) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 9150548943038434689100) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254360342726) (lf 114358739402766) (lf 135254360342726) (lf 135254360342726)) (lf 8121147449)) (node (node (lf 1237015) (lf 918844280247222300) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 1130494776001740822) (lf 4094074909) (lf 4094074909)) (node (lf 15638241477) (lf 107763280150566) (lf 15638241477) (lf 15638241477)) (lf 3375389)) (node (node (lf 127005875364007) (lf 8855401020266358947884) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 1130538761970434152) (lf 57729259987013) (lf 57729259987013)) (lf 68726792429645) (lf 3539285)) (node (node (lf 26941189316623) (lf 918834384642506806) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806791) (lf 81373255860236) (lf 61028331806791) (lf 61028331806791)) (lf 1085498367919390896) (lf 94562496806956))))) (node (node (node (node (node (lf 1138821) (lf 1080958479508570156) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 1116992771199598646) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 6051207673089068548108) (lf 61028197523471) (lf 61028197523471)) (lf 16443662547)) (node (node (lf 1155085) (lf 1135019267223158860) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 1080980466318344270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 8781695092272004923406) (lf 761939) (lf 761939)) (lf 8121032761)) (node (node (lf 12282159251) (lf 1135017065582231580) (lf 12282159251) (lf 12282159251)) (node (lf 95509714830349899516968988) (lf 1130517865746268182) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16443547845) (lf 135251071254566) (lf 16443547845) (lf 16443547845)) (lf 3522845)) (node (node (lf 15637733541) (lf 9298276000423524368428) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874309) (lf 1130538762775740532) (lf 57729796874309) (lf 57729796874309)) (lf 139104396091627) (lf 3539287))) (node (node (node (lf 2483134469) (lf 1080962874132160564) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 109956397858880) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948557) (lf 96766418878476) (lf 16174948557) (lf 16174948557)) (lf 136905641320629)) (node (node (lf 5301723147) (lf 1117024662070427760) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925142) (lf 137998641618964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 107762072190996) (lf 8389369933) (lf 8389369933)) (lf 139104664527037)) (node (node (lf 237595) (lf 1135039055815114780) (lf 237595) (lf 237595)) (node (lf 11806208975238779568176) (lf 1130538757541249062) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577798375) (lf 8781541992974418231352) (lf 16577798375) (lf 16577798375)) (lf 3178801)) (node (node (lf 828759099600830600) (lf 9298059828740921819182) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1044949476249747652) (lf 7305577260705321746440) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9298240007368016167084) (lf 3342697))) (node (node (node (lf 1543577607) (lf 112155286855744) (lf 1543577607) (lf 1543577607)) (node (lf 131953275027628) (lf 138546787237952) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327135043605) (lf 9076689873965052117004) (lf 64327135043605) (lf 64327135043605)) (lf 9298276040563618382004)) (node (node (lf 5436219401) (lf 1135001672419213340) (lf 5436219401) (lf 5436219401)) (node (lf 136901614297269) (lf 1130494775330652172) (lf 136901614297269) (lf 136901614297269)) (node (lf 106994141370981130044981282) (lf 9076843000750429503508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1729450434685173824)) (node (node (lf 1368227) (lf 7896026213243641315372) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 1130537659237564472) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803303) (lf 129755526299716) (lf 136905372803303) (lf 136905372803303)) (lf 3375425)) (node (node (lf 59926403964965) (lf 918833285130879028) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 107761266884616) (lf 44535388872717) (lf 44535388872717)) (lf 131957436235950) (lf 3506557))) (node (node (node (lf 13355901063) (lf 963880284506996808) (lf 13355901063) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 9298122893429356281928) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653250196) (lf 7674512145478718750734) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 135805189939383)) (node (node (lf 5704491029) (lf 1080963973643681820) (lf 5704491029) (lf 5704491029)) (node (lf 2056383) (lf 1130531059349127182) (lf 2056383) (lf 2056383)) (node (lf 7315726437) (lf 135249997512726) (lf 7315726437) (lf 7315726437)) (lf 3408145)) (node (node (lf 1368103) (lf 7822338316140471222316) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1130533262801600592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 8707908152260916215888) (lf 16040960235) (lf 16040960235)) (lf 3375437)) (node (node (lf 130304812884133) (lf 1080962874132250676) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 7305550241306580729868) (lf 114912724033677) (lf 114912724033677)) (lf 132507192107241) (lf 116559171977244)))) (node (node (node (node (lf 1138823) (lf 95668450885678) (lf 1138823) (lf 1138823)) (node (lf 97318524477583) (lf 8855337975369133785142) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 8559964867118130970636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16309182643)) (node (node (lf 5167620109) (lf 136350381572174) (lf 5167620109) (lf 5167620109)) (node (lf 65424767508519) (lf 1135024762163740750) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765570287955020955674) (lf 7231862348601457147924) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 136905641238713)) (node (node (lf 14429642887) (lf 1080976068271767580) (lf 14429642887) (lf 14429642887)) (node (lf 138551150149804) (lf 1130534358420930582) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892455) (lf 7674737344151785357360) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 15637880999) (lf 8855256906177794457646) (lf 15637880999) (lf 15637880999)) (node (lf 12101424440460528091144) (lf 6493884492663606050824) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 130307900154029) (lf 3473755))) (node (node (node (lf 4630814725) (lf 900827140072210486) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688749) (lf 1117002666804314176) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 101164465455116) (lf 5839167571) (lf 5839167571)) (lf 139104933028069)) (node (node (lf 11745222795) (lf 1135043456478969976) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 2056219) (lf 1515577) (lf 1515577)) (node (lf 1810637) (lf 8560181044298291658772) (lf 1810637) (lf 1810637)) (lf 1139548160517701820)) (node (node (lf 10478164980977407000588) (lf 7822203208151649861676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 680003) (lf 1130517867491098672) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 8781587028970692018232) (lf 16040911015) (lf 16040911015)) (lf 3506485)) (node (node (lf 1044936280432230536) (lf 1116988373153202222) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1044949476249731208) (lf 9076464691784659927048) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 9298240007367613317292) (lf 3285391))) (node (node (node (lf 4764852231) (lf 116553870237760) (lf 4764852231) (lf 4764852231)) (node (lf 3691405331) (lf 1135023662652096576) (lf 3691405331) (lf 3691405331)) (node (lf 12544308434414017740820) (lf 9076734909961325903884) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023543)) (node (node (lf 1225023082331226120) (lf 819754091852234780) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 499763) (lf 1130517865075179532) (lf 499763) (lf 499763)) (node (lf 1876163) (lf 91269531746326) (lf 1876163) (lf 1876163)) (lf 3293443)) (node (node (lf 10773348927599370608674) (lf 94563235004460) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377247941) (lf 1130533261996294212) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016103) (lf 8707908145663846449220) (lf 16712016103) (lf 16712016103)) (lf 3522881)) (node (node (lf 59926403915789) (lf 1080962874132135988) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 9076734907762302648328) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7584211053) (lf 3473791))) (node (node (node (lf 598025) (lf 1117002669690388552) (lf 598025) (lf 598025)) (node (lf 134702591025331) (lf 1117004865827618892) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856248672326) (lf 7674638246268285353998) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1117028512710705334)) (node (node (lf 117110136283269) (lf 112155286831132) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004373065187498) (lf 1130500273425743892) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7315693637) (lf 8560181053094384680996) (lf 7315693637) (lf 7315693637)) (lf 3162391)) (node (node (lf 10847144912192639614982) (lf 9298077842039919706156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575462789314) (lf 16846225512) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15772246187) (lf 135255500439656) (lf 15772246187) (lf 15772246187)) (lf 3539277)) (node (node (lf 8707709976289488486564) (lf 9298113875234985246772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 9076437672385918910476) (lf 130305886822541) (lf 130305886822541)) (lf 132507191877809) (lf 131954482479132)))) (node (node (node (node (lf 1204363) (lf 819754099167117364) (lf 1204363) (lf 1204363)) (node (lf 131403384971407) (lf 1135007169977630774) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465229) (lf 8707601870102859120652) (lf 5436465229) (lf 5436465229)) (lf 64329148440629)) (node (node (lf 112711552835717) (lf 1117009266760155220) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104703966975552176150) (lf 9150666041026793046100) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728715) (lf 8560081965106489327636) (lf 1728715) (lf 1728715)) (lf 136905708339384)) (node (node (lf 3825393685) (lf 136347495546908) (lf 3825393685) (lf 3825393685)) (node (lf 532543) (lf 1130511269750145062) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 129754184122416) (lf 7047274535) (lf 7047274535)) (lf 3227943)) (node (node (lf 15637815461) (lf 95662746632238) (lf 15637815461) (lf 15637815461)) (node (lf 110514274869385) (lf 5460875831733246869512) (lf 110514274869385) (lf 110514274869385)) (lf 139104396091597) (lf 3162467))) (node (node (node (lf 13221568645) (lf 1116992774085738550) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446957) (lf 963882476215304256) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 7305793435686459179020) (lf 14295916691) (lf 14295916691)) (lf 136905641205941)) (node (node (lf 3288457229) (lf 819749693805658140) (lf 3288457229) (lf 3288457229)) (node (lf 4362543159) (lf 1130511267736879112) (lf 4362543159) (lf 4362543159)) (node (lf 16980353229) (lf 9076734914359372414996) (lf 16980353229) (lf 16980353229)) (lf 1024121)) (node (node (lf 1237135) (lf 810742495222071340) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 1130534360165761072) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 135252279214136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567)) (node (node (lf 11745468587) (lf 9298239972726016966702) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 82472499068936) (lf 5167996939) (lf 5167996939)) (lf 7449960527) (lf 3162487))) (node (node (node (lf 9597689991) (lf 131952334995520) (lf 9597689991) (lf 9597689991)) (node (lf 12282388627) (lf 1117024657037197376) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319253) (lf 134149814779916) (lf 134704470319253) (lf 134704470319253)) (lf 7986667575)) (node (node (lf 14161191059) (lf 954862082686615580) (lf 14161191059) (lf 14161191059)) (node (lf 417835) (lf 1130533258238197772) (lf 417835) (lf 417835)) (node (lf 1892547) (lf 9076626829067826954262) (lf 1892547) (lf 1892547)) (lf 3482023)) (node (node (lf 11611185285) (lf 1116987273641459756) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 1130517868967493702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016101) (lf 129755660517446) (lf 16712016101) (lf 16712016101)) (lf 3293509)) (node (node (lf 90673421238059478307602444) (lf 7896107282434980642868) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082885) (lf 134149546344456) (lf 114912724082885) (lf 114912724082885)) (lf 62129856913457) (lf 98966985670684))) (node (node (node (lf 1006739467) (lf 1135017070347386952) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 9150539935839179931724) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 8781478919489890746382) (lf 118211661586583) (lf 118211661586583)) (lf 66528440393833)) (node (node (lf 954862087049461892) (lf 131948912050204) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575901) (lf 1130512368053829652) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 135250937036836) (lf 6778560549) (lf 6778560549)) (lf 3473689)) (node (node (lf 15503646887) (lf 1135001672419491884) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575395639430) (lf 16846340214) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 135256305746036) (lf 68727060930637) (lf 68727060930637)) (lf 3375445)) (node (node (lf 8707709976289488437388) (lf 9298239976024551850036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 7231790286609372577804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1085498367919587536) (lf 138546787147804)))) (node (node (node (node (lf 1597587) (lf 98966985883700) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651750) (lf 9150666024534118629430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965261) (lf 91268860657676) (lf 7583965261) (lf 7583965261)) (lf 68727329169461)) (node (node (lf 112161729912970) (lf 1135024764781297750) (lf 112161729912970) (lf 112161729912970)) (node (lf 135801968418967) (lf 9298239994716249522262) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 101165002326036) (lf 1810525) (lf 1810525)) (lf 2056427)) (node (node (lf 153933104447496) (lf 1135023662652096540) (lf 153933104447496) (lf 153933104447496)) (node (lf 12819292335) (lf 1130531060959739942) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 107764488110136) (lf 7986798663) (lf 7986798663)) (lf 3457325)) (node (node (lf 12416589961) (lf 1116988373153087534) (lf 12416589961) (lf 12416589961)) (node (lf 128107132035269) (lf 6124985639985762959368) (lf 128107132035269) (lf 128107132035269)) (lf 139104127590573) (lf 3178857))) (node (node (node (lf 11074183301) (lf 109962102112320) (lf 11074183301) (lf 11074183301)) (node (lf 11879702701) (lf 116553870327872) (lf 11879702701) (lf 11879702701)) (node (lf 8929188018558074372242) (lf 7674737324360576057356) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139104664330421)) (node (node (lf 5436219407) (lf 954857684640038940) (lf 5436219407) (lf 5436219407)) (node (lf 66524816023605) (lf 1130533257969762312) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810641) (lf 134150351650836) (lf 1810641) (lf 1810641)) (lf 991297)) (node (node (lf 303139) (lf 8855247897879028072492) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 1130512370469748792) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282160193960349040712) (lf 8560226106682844512324) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391803)) (node (node (lf 15772016811) (lf 7822239241346715402292) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 7674638242969750470664) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 132507192058031) (lf 3187075))) (node (node (node (lf 10134610055) (lf 138549404860480) (lf 10134610055) (lf 10134610055)) (node (lf 31339638579237) (lf 9298077857433082495048) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364932) (lf 9076842996352382992396) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775440087)) (node (node (lf 945853788350218387) (lf 1135006070465789980) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1548459) (lf 1130504671069667342) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 8560226081394077073430) (lf 1925283) (lf 1925283)) (lf 3358987)) (node (node (lf 15369281669) (lf 8855337969871575646252) (lf 15369281669) (lf 15369281669)) (node (lf 47834058006599) (lf 1130534361642156102) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016073) (lf 8707908146763358076998) (lf 16712016073) (lf 16712016073)) (lf 3342663)) (node (node (lf 97318390243469) (lf 7822338320538517733428) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 8781713103371979554824) (lf 112713566560397) (lf 112713566560397)) (lf 7584194609) (lf 13086752796))) (node (node (node (lf 13624254603) (lf 963882476215304259) (lf 13624254603) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 9298122895628379537484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211594469526) (lf 127552879132686) (lf 118211594469526) (lf 118211594469526)) (lf 66528440295481)) (node (node (lf 3691175955) (lf 954873077803057180) (lf 3691175955) (lf 3691175955)) (node (lf 8389107765) (lf 1130500273559961622) (lf 8389107765) (lf 8389107765)) (node (lf 15638241445) (lf 108862791794726) (lf 15638241445) (lf 15638241445)) (lf 3391773)) (node (node (lf 8486322024707295297670) (lf 9150548925446248644652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1130534364192292972) (lf 40136939708425) (lf 40136939708425)) (lf 59930162339885) (lf 3359063)) (node (node (lf 61026184060967) (lf 100060793143350) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523106831) (lf 8559955859918876213260) (lf 44535523106831) (lf 44535523106831)) (lf 1085498367650955440) (lf 900814494413422636))))))
set_option maxRecDepth 524288 in
private def p22415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd56198835486b70cc41ad45718d3e15c2356c69b0d591aae34d86aa8d531a6c354437586660dd212dc14b04b510fe19b843e8d631a6c358435786620d5a1a9c33106a51f0629887c09b6b01a46da4dcd866237326cbc4b71b2d3a561f383569d270ba417282a49d2310cc23e4e778b9617020fbc0591cbd05be28b81411cee05ba0f8c1f105be07da747c5311b913a3602e80749d1701746e44e8983d60bba743c05d1c8f14b46e44d798ace1692389c5150e2635e471042738a0609ca382c70505b21e543a0475b81aa3a1a38dc7450e351c4e0a0832b0e261d6c0b78e4706cd3a1e15081129d0b00cc6f5421187760fda106c21104193a0e02b80749d03001c0594df9828207fc2eb8df89cff37dc29f4e7d8c0a19c273dc64f0d2539e633f8e091cef37dc2a04e75875e37223bcc7c30ef136566ca83269ce7379c24e80db087d116e06b849c88ab116c22a4e718282081c0b6434386520d0a72dc14102dd0fb60a0851707d938f60a08e5b040e38f2709c065028e0a847094e6f807203c2715c1411c551e0e237848f0f061ef43c64e6d8a2e38fa735c4eb0a22175c29f4e698bc2150a733c4e90d0238826dbc0691b6d39963518aa29cc7139c2ee853e8f830ccc033847b06e91eae3e087aa9cc30de403a4e5f806e01d239ec7cd0e7a0b6271fc1411c7d397630286689cb7146c203836488cf0a347204373866614a41ce837288cb119424884669cb300cc03a4e578cc6120a1acc33106b1395624b847c8e4f1c9c3894e5385be08723dfc03100e91bbe3df86ee87db0a340b74273866200f41f6420d841a0bba136c27304da0bba704c1411c1138de71b875c87db0fbc1ab43df87da0f7c24e447588ea1272728c1f901651e663e08799098d1ede3df87b69c9f01ec0594e4d82820124704c5211c11392e2b385a89c930ca401183429c8f11a414581129c8b06fc1774e4382821484149816e9c830504291816e8dc31b8403c4e3f83fa05b271ec75d1c6e05b271dc039014538e62ed853c8f4f1e9c38d4e378f261c6271ac4e70a8138ce29586711c63136c2e44e2f8a820d94716cdef0f3d38ae0ff816c9c53136c3214dc180d23702713c4330901361e1988d869c4b00e47074941852625023d3c7450f4e14f228fc51f08da0d9a155c53100ba0dd2154c2a905c60aaa6f2c13f1bc925060a089408f730504147816f1bee150a372c7b90dc9250628b805102dd0dbe199836e8513018c1b9428585120b74142464d8c9a274c18189368c9b0be417982f51281191e06a80f08c37187c30d891c8b5f193426686468b5716bc26585aa8e3f1ecc38f4e238c3618745274e218a2a150270fc50b02c90a76150829d0351115622a849c9c3b01ec04c4e1b8c0a19120bfc321064605fa70cc31f0545054609f8027039e054270bc0d501ed38562b385ac8cdf01ec04e466d8cda13543374e138a6605fa708c331095a12bc1ad47378f7a1cda707c07b0135383621a86108f6b1f043da4e0b829206e40104e09851e05ba703c52306cb0cac1b24e059aee1a1469b4e03865601541b34e0184a60bba6ffc6791a6137f602080f29bf7051c29784e29bf314fc0b68df78b8e1e7a393c7bf0e4d1dee3de877a9beb138c34e860b093937ce15d82c313f50d0619483409be3009c0178bf69bdf1efc3ad4ded827e05426f5c05900e9379e34e8de69bd30ca427583870681379e303849c9bcb0984276802b02a5378e31f86ac81470354079409f813e001c05143d58c7618a427143d187a212241ea46af896e1aba07dc69b0d5a1abc302850109c503d607a800901f51b360208354803f10ec00f8011090211fc29883728d97000c36686ca9bc315b41df437780ce0dda37ac7bd0de90dde199847b0a620dda6efc4fd06a537762eb85110a851166276815088a7114c22c849c9bb714cc34b4dd98a22174c2a14dd784b20bba6eac2530549374e02080f69af31efc3cf49119af2244404888c49ba310cc24e4dcf8a060fac1ad4dcd8a16010c1ab470b8f821c2a6e5c3990e2314a46e446d38da61c421b8c33306e1372619983729b8f14b429a821e9b830ccc6e04dc582ae00826e1c5670b81370629a83729b7f051c0bf4dbd836e08fc1114dbb896611826dcc33306ed36de199853506ed36d60a3853502fd0fce257842307e51dc63e687708f5b1ee43d64db38c0a190a398c4af07e51b6e36d87309b6312c43bfc30b0eeb1a6c35747558f821d523abc7cd0efd1b5e36b87748dab1b543c1470f8eae1e4c3874daf8e5a1ef43804dad8eaa1f043d047c58e5a1ef43e24dab87b212726d4c1b7043d369e29385609b4b135426d85c09b47132426585c08f8f1b643e34da18a5619aa3d8c6d70f61367e0a4814b05dd36760db81f29b3708ec11a895e9b330eec24e4d978d360c342d186b09b130c4c6c44d958e921bfe3e186fe9b270c240db823f02aa36441f481ee9b23055418481ec8e571f0c3954d8f866a0cdc24e4473885e11ca6c6c1b706120bba6c5c127095604c236ec6dd0efe11ca6c4c24b0529361e28383588f2f1c242e3c7bf0e2517162e284d30b8d1d3e36d874e8d931b243cb84c68e4b082c3e787b30e491c8e3e687229b0b10cc2314d8382b606b23e5c7cd0f95360618481ee8db31b643824d7f824e02340998d7d819a35ee37f87c30dcd35e6046808f12d9) (q (ReplayFast.packedGroup 6 0x3e361ae83aa9f1700c404d4f8983be0262703c51d0baa0e1c7034f8789ce14fa4d8c6bb13613e1619288429ee3140c01b83a11ee13e0e04788829f03188c3084f7f8c461ab27bec52d0b813dde2818f769ef7136c2d64f798082191a7bbc3e51c953dd602583669ee7140c7b8c3e506ad3dbe31886ac9edb134c2d64f6b8d7627e27b4c8bb011e256a7b3c5ed08553d964c286bb12a93d8e04788008ed712d4185876a9ec3024c0994f5f866e0ccc23f4f5d8cc6044424047378e6e1d2a7adc69f0ada12727acc109021e00827abc5910b0e138a31ec62b0c7a138a7aac4d509921922168c54906d60e9a0ebc4970901074e0eb82d103a53d4e180808d0265392e2f48e4a9ea3072c1354f4f8ad20efa7a6c42f089908ae17a822b1e99123628481648787156c34b4225891a0f0c2254221844a0b941104f4d836607527a5c42f0dd93d260b882a89e8f1944239420b8b76082a392c5bb0e4a1ad27a2c61f04d1037e21d80de9e871244240422f845e06cc2bd809303a93d063e0879d05493cf61808f090c3e1c1c3e48f3c826b3cf43e381348e431c8436c81349e7f06cc11781d49e7b160425386a49e771d3c3b74f3985a609a279bc55b03613cd61d983d29e6718cc3564f318b2a16242714f17861a3c5a797c35d08f93cb619c845e9e57055413f4f2984a60a0a793c6311e453c960ba82a29e470c34790c4b10d593c5e2588f169e3f141c1ab4f1d8e0e1df278dc15505013c66219847e941b194c5064f178b321dd2757c52b1d5d3c5629586689e2714c41b74f1181ca04c23e2c7c504d13c3e14382e903dd3c3617281ee9e173c0c1e74f0985f612840498f0781d604d2782c1351e071da43814f018a623a2a77fc3bf09393bee37f86f2999b118c22f80410f5d2eee01f8efa976705c410e4bb180ce0dc2023c047176601540298bb09767011c5dd80511765011e02380490096333276bc4f71dad1e6e1ce879a9dfb148c0b64ebf8ce6130a030c0611d7d3bee06b80f09df3018c7234e9d888e3a7274dc46905163a6a776c50b1dd91826304825a9def00f41aa4ef58bc235fa779c4ed1dad3bc6285804306b53a7e2e58e9e9ddf035c21f4eed80860d62775cdad06810e7e27e839f0f1139ce0208e728f1300f43c44ee9894210bc773c3d30e3b1da438e439589fa0e52715c51d1c5513d613184f49dcb019c3884ee389ee0d0276ec5291db913d627a81529dc30ee42b84edf80be394276ec39905110e561ca83569d033a0403a4edb8bc60e0429f46ef8dde1c2276cc3411b5a14fa76bc027039237b276ac02d04c2054a769c051051a396a768c5e10a793b3e3bd873e9d9b3b143d04ecb8e161e8429f4ec9806a01d2763c03503e10dce02e83729d8b1c2c0a94ec3873601d21fdc73505290fd61fa849307f53b06291805503fe0ff43af4e518a4601542e38e5102d93afe10d852f1b7d381e70387bc9d7b0c841534ebb887a183406f4de98a2a1e843cf87551bde37a420b836483bb188c271407d83ba15ac03e4eb984a609fa75bc25909e106fe0df84e29d6b11741ad4e2f8a2a13ac717407d80fa070a29dcdad0a753ace31c845e9d6312bc2604eaf9b4a19c2756c4b10d513aae2968db887db01441f64ea98dda1bf2753c4ad08c13a96256849c9d4712bc1f84ea189d21a142a047bd80521ef274fc68709853a7627983429d37396c71b83669d33040c1b34e958b8e396a746c2db055939e601b84fd06ad33be28b852319dd151601b8e8c8a87149c3448e5c8987151426185429ce711746c34e6d80ba0dc23c9c67f0f251e6e02e879a9cd30eec0424e3d80061c62703cdad1afd37fe6bf84eb005a1e843aa83429bf314541b24de3809a39b26c4c51702d935fe275853e8f9b381c3e1ce371c3d1ef61e38de88f731a6430286968ebf1d7c70347b389d21a142a247af8a060d5a3d4c5251b851d7e3af871b02d91e7629a83748f3714a41ba47959b1e39ca3c9c5170f711e461808d7e8f1f145c6fc478d8a2e39a23c5c5171cf1146e28d8e3c8f130cc474a475b80ca1d6a28fc32b0a3d119e02a84668edb19dc6ff4459827e11623b5c69b1bc504c60938130829f04fc0a74153827e054a099c127026504d60938134825b049c096412f824e04ba1a2c32906891d461588d8882d305040b4436786560d9a0b6c14102d905ae0a0816a86d30cac1b4473b8ea21cea383c7510e0d1bee3a886fa8d9f1e5436747458f2a1db237cc7950df106d63a281b48da31d1436840038f26000a3aec7930eb91da63d9876a8ecb1ecc3b246e98f661ba2396c7bd0e591bae3e186ea8dc71f0c37146df8f861b7a370c7c30dc11d0e3e187688ddb1f3437640d38f9a034a03cc7cd00f11cce3e68732860f1ebc18345658f521592263c79d098d1d063cd84c6891f1e44247473f8f1a123a38ec78f091d1bb63c4848e8dd71e2c24743078e860c1a16cc74105b11b8e39f82d8836b1c740da40d38dd6034a36fc6ed01a501e636f80788d9f1b8c03c40038d9e000a368c6d100053a5e26d85a69c8314b41b74e1f80aa3902155c33305550a26199828882ff051c0bf4e0d828a387a278c69d1c19054627881509c0f01547034df1805637c26f0c3351bc11abe34d86ae8d9b0cc43664dcf8662373a6efc3311bbd184634e8610838705240e143bf866a0efa0b2c14502c9) (ReplayFast.packedGroup 6 0x42da3e2c7c50d4943267b881aaa18f196c21c847ca18b196c32f8f30a0cb41943df4df58a6237d2861c65117b1430601a8deaa17f107406850bd81d23d32371c1b305f61b8a85dc5bb081d1a9617f86a4a173135471850b785923f2285ac2b304d142ce6d18d789eff0c347bf50b1861a0bba857c2c9054942b60ac81f08e6f0ac439b509383da159c28285a4a0b70bf4849907285af020c1df420985ae092482d8208a157005c00880b2a1530acc14a50a78c3a3d32852c35f00de2f226d7cdaf1e21428e0ac85a103e13d1617e90731b5e3d12850c2590549427e11f8171063e36a273ec6971cfa1a6282cd059034d427600b80090135426e00b809aa133055c0d542678566099a7d6c2331f59407625d901c8b470c342d15097828a051c0d450958cc61a5a7b7c4b51edd103e1d98417081d424e0759070a123055c04b81f0a11f165c3544e3d865638f2846c41b0811421625b9084a11710947f7425f8352097c0d7508989523f8a843cdaf025942162ce862f0d51077625b86af0d5a162c2ce81dca10714a427150818c621aa283fc0050165411619090448f2302ac3c84e3d80aa38f474e507d97660ba47e45057a0ae1c02246c3131f85097e01a848c83a30b5c12f81d09d2705c47498f49026e2eca83dc6f90e5d2e461af8b90a0f313fc0f8475181ca04b239bc7370ea13d160758f44a0ef12ac78847378e6e0c9a83ac6350d3141ce17e84a501d604c2838cdaf04d141be31a84e28f9312ac18287c91dc541b600c800b01353e8e7d18286a0d713b40a95069800a03ca63ecc7d189202d45e64283850600fc14050678066069a832c00f000a0272831c30b0c7e12d435840ef86a203bc6dd50618292051c10f505f8a0a169a82ec1730441407632b86b48c4f094c31b86271fa9391634f8e449ba3134c2d3410d821a041c0104bbf896637425cccbbf173202d405e8c248e7b029480e424f8252093c39e505b82ce0a8a82cc55f00e9415e37a8120a0ab184c0708f4ca0370c8480d505388022f92828c32105491a4e2ad86929e4b0c847924fdb84a63f6a7f0c4171fc11c9625e87248e8b1d141e9504f82222f8a826c2b7064d412e2ac869884170c74055820aa093108406850478e021bd408f5045822204f2821c5310cd51e4620b8790a083156c30047c98e0e1f2281fc50109f617da81ec4170156033281dcd7b01a13bee77d8124a06f129481b5039894a0bdc81bc0e7026140d602b805b043940ce0738f4ca063135c26e85c0a05f043c09e502d811e04ba6c5c3051f5531be1828d8a84ab10e432d862704a92f8e12982a28f931f243524b9997322f8c0618c6e977f2e645c780b9177d40ae17481eca0330554184803300624062138c27105dd40a639986fca04f01640895025984e2f0405a8c70a047346468a85cd1a2d40860198284a03f05dc1524f25821a3c926c6c3231b193eee2ca8fbaa03b03f409e501b8cc6044415350199b220ba413f501785d20a1a80ac30b201d404e6ca812ca023023c6be500f8b2e1aba806c2f71f55402e2af8698a0131ba43a68326a00f124424b83f8a00b156c2fc4d1d879634720ddc69f03760bba0b1c30902c618dc14050038ab609140aa81a8a00314e42f24611816218427ffc22b1ffb1c7c381416182c2383a7f2c4a70b023f927fdc42f1f693fe608181209fef00e407941bf85d20b7c0df4ff585d20b7c1404611815e008212ac2550c213fce7f38005006e36e41d64ff1837a089a6cfc03d075d06fe6cf81bf05dd3fbe2ae86009fdb15642ff4feb802e044a7f4c60b09c53f9e1d783a700ba36e21f8c34707e13f960488fe3882e3cd27e8c5811fa13f8604880cc9fbf06ec7704fdd8f2e396a7edc32105dd3c3e1848155048a3c3a7ecc4ab1ea53f5e1a384649fab138c7e9817d05493f4e32e866109c53f4604881d49f673ec47d94ebd84a63af27e7c15503613eee184824102c606dc0f74fb3848617e27d8c5bd0b7e138a6f4c37b1bd13e1e25b8fce8913145c7c342258912089276dc5151db538be1be8e2e9f4f09047dd4f1b89d23e9a788c2fd1e2138fe1848f1a8dc3013471f40d38252034a36fc1290dbd1b3e09586ce80f304ac03c41b582561b820a1c14303693d861808f609dfb0c2c7d94ee3860a3ec275ac02f1dc53a7602a8efc9c0b00b474e451f80a6147a69ace050cee19fc69a43eb8a0a0faa73cc5071d690e8e1d18e788f3b01a43ce4e0d808638327e7c69b07ae12727b0c4a91ec13f362548d951ec105d60ba805703553f2e25180e7060a04c27e4c1711c313f1e2578fc5884e13027e1c2f5046a0c9a7e0c4a51ea53eae2548faa9f7f18e42314fbd9f76138c34e82551b193eee0b985bf1b513ee6568849c9f6f08e43c84bb3863e2eca7dac3b30942123a7d9c6330d553ec625581329f5f23b40478a249f5b107c06645a38b461aba7d5c08f02650fae01d81e902c90a661ee83eb09390a5e14c82d3052d36260248d889d6b010475a4fa98ace3df27d3c5130cee15027d2c0051b913e8e0c982829cff39fc0b64fa1851a05ba7cfc3e50b493e7629585c88ebf01543af451b80aa146a7cdc02f09ee37b27ccc5e70f511d7e291875e9dab13dc76a4e998b8e37bc74c8e1e868313ac1a04f9783f217227b9c3931ee53e561c98f9387ca37327c8ca430d7e2a427c7c03301e5))) (q (ReplayFast.packedGroup 6 0x6140ca85c31662171c58e8de3026e2b925a7c52d0b91170e0ca85c316612c962ea8b2d0a5a2cda2e1c18503321e7c2e187b295a31a7c34e81450662142c27147b3833a2dba2e1c0350d3e126c34e8495028a170c19987b30a1637d4271850f0a5a2d047318ad115ab19fc5bb4ad1898637742f18b7f1ee62da23d9c69f0f662c5459e85171cd635fc5a285cb1ef91ece199869f09361a7424a81450f6637d4271850f0a5a2b445a88b550cfe3772568c4eb1cd6150433f8b8492bb2dfc7358b4e8f671414284895d0a2e2c8459285dd0f6525767318ea11701170e34f895d15a22f9c2e181f916a62fb458b8ad51afe14ac73b4bed97da3bd45a54bed8d3a015474e87190eba380c2348ef50bc2130c3c986731e2a2d525a9cbe71dea2cf22e1cbe70b862cf45a98d7e97cf145428b8b188b871a7c5f3852b1d3e170a5f3cbe71dea2d525f3c67f09862d4e2e585c495ab2c6458b8b270cfe4492568c69f0d3a0514198850b09c6143c2958ad1162a2c9c731867f1642130c7b885e316352b465ac80551682398c4ad8b770bc61e4a4aecb5916e614546ee85d71cd614fc273895d0d0e2cf24aecb1d1d82256e5b88f7116c91d7e0ff875e880713ac2748b5284373bb42118ef0809f17b40278427220d053e02a8e7e809f2b448938427013e17a421485cb1d0e086c02780571cbe053c4ad8c45184230f428a84eb0a7e100c3cf495b89ce027c0a78c1f0a2e14fc3cf8c410807015c728800700e9053e02b8e5f0809013e10d84291d0e109c04f8de10bda17a42e5804f17d6101401b83570a0e053c2728c63188a308434085150f4e378a0a7ce87080a00dc1ab85071b9a139c2018c1119de378c0a78c18880b31041be8c3a8807139c74381cb080a307428b8de30e2a1c2c7cd8403186d101628a837d1876100e01b83570a0e307c62b8de3029f1a043d3404f884e027c21484130b96013c27684050a2e100c29f8bed0f42072c385814e880b13b46108c1d03961454765814e809f109c21485cb009e30845f68c17080637342758c3c809f172c273804f183a2f9c201c04d0805013e5f584e70b96013c60f840383fa39fa10dc4291d0e109c04f8de10bda17a42e5821b030a44ac6208c150a2a027c20984ed0a7e1e843cf87550e1637bc0a781cb15aa2fb40278df906ce100c202895b005e0d0c7748eb492b7016c72f8c3c829f256c45d895d029e37b47cd83b309520bf40158f05079d44ae0c28c4106fa314c61d803706ae0d54283818d095a1aa434c8c570d461a044c39129839630526f0c5ef184d086e02d821b1d012b46213809f0bde309c8958427013e17b42f48429082616c42e58ad11bc244b404f80bb0a2a012c6298c1f09ce122473f879f045a37bc4ae91291c0544b621385ed220f027c6284de1870a3142568c427013e17b42149107188214b4723836f001e00146f08c51071630ec568835506ae11542839100a20f44ac213809f0bda17a421485cb0176441c6228ef917d9441e035912d1df2441a896cc1d188601242738e7f045a08c44a5512b884e027c2148dc11882109c2f7809f184e10a421385e90bda027c2e58c51070a1454025806b082616c405d8c5309ce14fc3cf8def1bf23dd48948235045a441c214821b132944a625c895b11760ecc254840f024e1dcc37f87430dd640b41e7842f1bfd449e213809f17294496275837d1c41448e28b854080a7014c23683689cff145c73f512181ce415c81b4f33861612c4799511f897e1272393c05503fe38ac393823c9c07148c701511d84ca327288dc2db05ba1f043ce82a2a23312b422f51178966117a834c01120d144565e986a317ad44062568d84a1f314a41b750d18b163b82816c4a92059400e16590029f9b0bdc8804f41861a4342389c0550e2534661808fcc9a0b019c7a0498b8636262a67dd0f921d231c65e3838717a131ae67d8c6b190207fc6384cfb9a0a346467d511385b60a9a880c30122014446283835a97272e6405d80b7017e2e4a5c4c0c7018a2e22887c00f000a0262886c53509c5442e01e8356a04b4094883d107173a03045f55109838215c287dd0f9178e43ec5e85107816e02ec5ca510586161ac2881c0d701e543f60a290fc82c30c240f7816103e544061828958824701bc09150ff871634f287cd0f91a8a0dfc6aa50fd829207ba87dc37d179143e61c2838b1a71232628285ac9167232445c82311165232611a822d119143de56880c1157538a62808e290b5943d627e8358a1e7194c32b8a529ef713347bd50f18b22165c1ad50ef828a051c0d650eb828a43aa876c4d109be16b27b6c4c91ed9347668e8d2ca1d7051c0d350e99aa235841c28bcca1cf140c1a950e585c60b6c14342f985ee0bd417c88c6a1c7141c32150e1811e22e286fc22d1335341610081fd1a0934661038d18a1bb13542648642a1b7309c0e78ce8a1b3342c5e0811b1929435e6688bc1022a32527f5c00f1fd541be312906ea10312d484040d981b204f286ac61d20b51c3e3878ed4a19f142432240d981b20bba642c5d30b9e321214fd0ab219d036614f80d88e6f0c4c39b50d38062383a83fc00720fd3fa66c78fe9093943462cf862f0d55036606c90cf8c1a096a85dc4bd015642ea783c2fd094a3c1a866c5010c95407618d901ca1970924309905a84d30bcc13450b784ae) (q (ReplayFast.packedGroup 6 0xd9e095837f0d360d9c22ec55b0abe21ac1b4c6b910ed0d9e095837f0d3a19a4335846905162c74148c7c31c0504ae34e8b170a4604ac5aa82910cd219ac234828b03fa387c71b8f7485232cac2af81fd1f0904ae0958b1683bf010c5a08169028a2af40cb84ff02522ae41488ad103bd0a46559852300aa2ad417682e705d6153c2a585270a4a0a94561821f1582382414781ff0e32263c433875d08d216cc1b441df82522ae4559869f0d3a138c0ef8ac303fa148c02a869d052219a474d866a85232ad42af8f8483bf2acc095c2e705d6193c14782a5025605be33e883882571a6c41e855b0d7220d2094c69f0d3a0ccc84140438086080a023c12902562aac0a080028087010c5a6816f1682011c275838b03be0a443aa87a10a82448c5f38377164d0a465a081e109d60e2c7248441008e00fc05141df871613ac28985410f3e171c7268b1c82df1a1c5a040439682080c0ef80430d0a2dd2021cb4102de080c0ef804703c2035458e804305220a4e2748b7485230e1438980b500be2b920efc1e108ba0a42021cb4102d214e40d7816f0406078458e804701aa0e14021849b092a12640ef87131f72003c7c441df95a21a6c27384e915b62e040ef83ef1ed90a46285869d0d36192c13ec27d03c3046c57d416f82d205bc55c8ad10a5a2b0428581450662125434f849b1bea1acc561416f95a205a429c81af0d360d9c1488b5d03c205bc7b685f307de2d5c0618acc85230d9c5a081690a7206bc1498ad10a160ce4198869f0936125434d81451bea2dc40f08f6d07de0a442428b7685230a440618ac6890b0124037879286cf2d040b48539035e0a4c5ac8ad10a16051419884950d3e126c6fa84e70a1e2ddc58e867f0f4e3932149c5cb02de0ce414685cd16e1081643b86b710e1011e0238b4080a7145c0248e990f3d011e02981970406061402386b304090a4658d8b1716323e545904205808e014c101820505260a440248793071a046458785ef160d0a4e148816f0526139c08c8b0c852719fc289853d0f3e171c1498e4d06ce2c8a149c20500921e2a148c67f0a26172c0b7829316422bf459184e706ce15043cf8def0a3e0a421b3c38505230a4458c42938b9605bc33f8513009238242e3879f02322c3c5868e35070a0a44582416f8d3e1a6c0b742918d3e3df2146cb59169a2dcc2968ad0840705a455d416f83c2417a023c053032e0bac17382a302d2011c55d820502de14c4101416f80920ccc34f869d028a2b4427184e50a1205bc0c28291051a19c2148cb13170e1a147d0428d80921a7424c84810cd619cc7d08b08830b0464585416f96de0e2c5a6404780a6065c17582e7054605a40c28ad103fa011c34e829105262af45598ac3156e0a3433584eb0ce605ba149c11905231a745858b13160a2c0c5f386710cd611a433983671c5a44920c2c169030a2acc102c11915f906160b481850a562b0c101c119162506160b4804700a6065c17582e7054614dc0c2828d1611061624c847f0a1e396c2e3879f0992065c0b4869f0d3619b43398203040a061411f82430b4e046455e8ac1157e139c2e6853c840705a458281191571061633686730a1e396c2e3879f032e08a40b482050406172c0c2816909861212102c67315622c2c58783851bb1080e148820302322b02101c20704060814149448582322af2149c5b50e4a2852148c69b131e1ae44c9418596de0e1455d405385d60b9c151816905da1a6c24c8145035e13fc0c287b30a1e153c2a585250a52087c242805316922c9c59d8b13170a0a340ff89910d6e264a029c04705ce0bac151829300a60bb4173821f165a2c645af828f03fe219a029c2ed05ce087c0298afd16460a4423688670b6a286a029ce09051e1c643ae8053161e219c0ff8afe90cf2644328898c80a70a3c2368053143616cc5b9429385da0b9c10f82eb05462ca458a8b01167e2d14149846d16a520c6147869b0cfa281c35d8a228f67051417582e7054605a40d784ff030a1a7c34e8ad109c60ccc17582e7054607f43d9855f16822c741998499090a2c241468831107219445bb47b389320ccc24282eb05ce0a8c41788670cae2d24593828d162507f655d8b5906fe2d320c2c69f0d3a149c3388f5f09c505a60c28195033205a41bc87b303fa2b9c78082eb05ce0a8c34e849917ce11fc575866d0ce219cc2958b4116b20e0458e8b3116e6256c5bd85d709ce1e9a5bdc05508ce2bfc7158b0e963f19cc7684ae78f6605a40cc8195030a2b9c5f38aeb163e2d625a9c1ff13192d3e15b8a56963f0e0458e8b3116822ddc4ad80550cfe382427385dd0f4d2bae5ac837d16992b9e0b4805d06f23b222e1c69f169d07f60b48379218105a60ce8b5303fa05a45ad41fd96a606742e185c703322d0c0c28b1f032a2ccc5f68b0b1bde01542918e9d1c3e380c71586e103f20a2c57584691c662dea0b4cb53033a170c2e381991686061458f819516662fb4585869d182e2b9c0fe804d0dc205a4704850f051630445be4c17833a06140ca819916a62ccc2e185c716862c7c5f6813716152fb634f80511da60a34715850f02d23e5c5bd4b538b86171c0cc81950d3e2cc45a98bed0a2e2c240288ed3128205b47158b45169207e47ce4c1188f619c2575c19915d604dc56f4aeb8b86171c704813715d52fb60c28b1c96a7) (ReplayFast.packedGroup 6 0x17c56a869f0d3638d426185cb00f203fc6ee8b691f3e2dfa07fc69f0d362cd47cf8b2e80f3178c2ea8b3680bf014c021804b15a214cc0bc8177070a14543cf8def1eea11a402f811301aa078202fcb090a3e2dda029c04303062d02025c3850a2a010c0c181810096017c5948b3d168e014c0ad81551dea008c3d0875506820f0406080bb159219bc56f405f80962d345ba827d00a7142434e869b219e192c3398441224a36b4069404b870a14540258043030606040298b3d1d421e7c6f78f7506ca11a459e869f0236046457a8b030eb6019406a8113026e3a4c0bb8ae10b92101c5a840538086060c02983850a2a012c0c081870046034c1a08e0508860f04733879f1bde3dd41b28de900be01e45948af3018202ec5648e2515bd01e602181830302061c59881190882030403c8aa7155238ec5524079876612e425086130e7e1b5473d847280bf0e1428a804b1bde0d941d98f75097211a425084e90656017c03c868502322abc39f86d5166211cc30180c101760ecc37686eb0ece1dcc1e9840f0ae617742d885630d92228443684290bf501e65568b491f6a147c37d812080bf1a74024405389d20e1428a869d0ea61d546f787a11eea3c6c7108ea108d22d2433980498a6619a2021c0431639011e3598ac08087080c0958043008e1c543aa807901fe04ac02385c70f3e017c1c28043032601e402982770182145c34f869b080614fc2e580491e362b6c0cb8b80809304ac02385c70f3e017c1c285170a7e172c71086730092010c0c9807900a61e3c13b871901821d747018469025206d4336852b058a25741f58ad8836b1a7c34d8d7315ba065e0f4905e82531a7c2e081291709014e1c28b2b00a606d203cc12b00be0e1402385c70f3e010c0c98079032e06d67338b38832f010c0c9812b008e1c642e3879f00be0e1403c875d1c0611a406082770936125424c8197036a2dc41f58fb8836b19cc568835d0256010c0cd82c502aa0a4433684e90cee14dc76d8d731eee2db20cbc12b0526388203cc69d0d3609e48678b310ce61e3202fc0470b8e1e7c09585170086064c34e869b00f2065c19c805f04f2433c598867316ca0a341c68ddc80bf2b442858331028a0a4c02f407980f2065e5988517169a0e2c6bf8e6b04ee172c5b98b591f522dc207fc69d0d3609e4284864b08822d34069c4eb0716392203cc4130d3a1a6c06984e700f209e48678b310ce6178426183791f262dc2069c5170d3a1a6c0698279219e2c7c59840d3832e034c07f83931659065e7ca8b5881ff034c1bc839304ee2d72069c50b05da0b8424a84991dda1e2423181f303bd017e02f838d0a7e178c592405f8d3e126c24a8b2f16ae2dac6fa852d16da2da433b85d70a79011e024812b0086064c023838b070a017a03cc4e709d22e045b58f9516c1017e5988e2b0519011e095804303261a7434d8b31008e09e4867867300a6017c3c6405380460812023c0490086064c0958197166238ac6f18d8903f20d0c02f804717062ba42e18b61026e014c588405f8092010c0c9812b032e2cc4060879f1c56378c6c481f916a22b84565807b00f22504581805f0b8639445a5407996a21a7c7ce8b54808f012402181930256065c59883430f4a03043d087550f561e8c2018d8903f6378c28b8e5b06320504157832900460d047248e05088a110c02380c7046608c411680790f32094430186150c2e160c06983b70d9603fc36f83fa81a711741e982d90ede0c1c383812e80f3010c0c9812b032e2cc41a18023018e1e843aa80490806392422184451c0a0d04194868101821ed46c481fb1c56378c28b8e5b02820abc26283b506ce11742ba87390c42092c0da894102421bc403c80d30d9506d60958d890086064c59881fb055e145c0248e5b0632008c1258231018e0ca406087a11c56378c0a0869b052a03fc02986cb036a1dcc2068a4688bb1be4367812101fe1b2a1b3c3b50e8a15921a1c4030a2e14fc35e8540840b13ac34e869b04f2142432590cf088219cc1a18dad2245065e0218193166201247158205032e031c5b44197840a04ac56880430d3a1a6c29580c106ce065c13b8f1b052212141f58acf08ba2b6a242c69d0d362d9c5c0845d8bc63afc86742918a161a7c34d827902aa2e0456d83ef0b59065e09585170092396c1028ad10a560a441b3879f1bde065a1b3c0c716d90a46568852d018e2d5a102c0491c5604ac6f18ad116e614b4295820515c62d8c4a0813716090816568812b009238ac102879f16e614ac0b48de316ee43dc572894100f63b7c5844205809238ac568812b0086066c102852b16e5081613b80491c562b44285869f0d360a4429682051ae617a47cf429195a214dc7ca8b7e84ef1774244420595a236240fc85370b8a172c33d84c283bf09dc70641978cae380a095c04303362dba094c69d0cd219ac234828b0521010e0218b6f168204a42a78527025505be50882b7145d04ae17582e7054a2ddc4188b1c8253051427f8129032e077c5a081690d3e1a7456884e316b21a6c095837f06ce081422e82eb05ce0a940b7855d10e2194c417416f82de1a6c32988b10d72229a0b7c2eb05ce0a940b7420585da0b9c59d8b27090a08142ae9031043e2e140ff875f0b66204a102c69b040912165938b3b05da0b9c2ad855f2062087c5c281ff1021)))) (q (q (ReplayFast.packedGroup 6 0x23c2e146c98c2e007400580f10d911b3e18886770b461b3c258800b002613042118075057a039441f806f17151b3e04682bd0ff51a1621184c086231a14188866f8962134400586310cde11941ab86cb88521302188c6850cee0bf434d814902960514365808d011e200443d830d20e60bbc0f686ff062208a43a4832710891b2e072867717f91a1633b82fd0962168c26084230cfe1a14364c0e517f91a1604687ff100a01bc146467fa10218c41f284648cef002c00c80990b4641b2337c4df09a23dbc840830d0b51189e3ed90731099185e3138617055e052c80d85fb102d189e258800b003a185c0788627104218f63188d848c4f20643eb90390dfe1d2418b8fc30d821fe478b88248c2f185c40f462185920a8a30bc8230962206426084d90016004c6dc8617103a01d4852461788521b0441246158d7620aa308c6bb0fe917ee15982b71031178e005801d02960514140827f0c7203ca2eac06f0249173641582bd10bd170e15e88448b4f0b6c15145858fe202344054583849642a22bcc1711ba915965cc8b9317122e6c0608be88ac7158c5da8cd30236322a2b1c5631752046464e4563822e04545e145418682133c29283a68a7f088c830841487e7003c002809a868f12b41a383f3092e11820c2c1851f5514ee1d984170dd21da436b80cb079e102c03583391f19147e27d8db28a331874226450f88760424240450ba04e00246f5450988c63de422f44ff89621304840863122020c6478c80411ee513d618586ac84071294075820283b7076c0f382ee89d313d430187090f6e1962271c30d1efe3d043ba858d068113760db8da905b607ba015c02b0a7e37fc3d080e91d89135e0318370899f159c2968340898b379c229864a893703246bd81328913156434844858ab617fa094c5190251117628386b0801b0034837410d801a0432222c00d2189077600681dc888700343134415801a18420dfc00d037d100e0068fbc87f7003479843eb801a3f521eac00d1f610ede0068fb2876b00347e94395801a3d621b4c00d1ead0d9e006863c86cb00347054343801a0f5207dc00d01f50d0600684e28043003401043379b9600141ca4335806e0d52199c207009a39fa198c4c90cd10c66219845e860f039c09741f3801a07cc0f7807b1b8904d6182809302690ba617482df04fd0b6616c830718920f1461d430787920f2c69e42d99ac6314c1e38d468523198c148415d89d60572112c42f01ce0894376429581ce40b2149c11b19190a461648f48851b40dc0738efa84fb0c343ba42778156103a128c1032241081625290a6840741cc78e844c83ff105479a41fd896a11820efc5590c01061620787710df9003610181850019006e3838fb4801b0034258869b1b1d003600681df06d2077c00d86b90d7a157c45841df801a006c43588ad0d6e157c453401b840607fc00d87df0d821fba00dc3310666080c1d3801b0d36077a00dc3310666080c1d384230756006c7c581ff09ba135c26785a5040a077c17082ed004617040fa81fd16f22dfc56b85d31f05081626e84cf0b4a22b4445808f03be2b5c2ed8ad284070034421800d0406077c34d86bb10ed080e00686bb03f621da0ffc333066210a41d341fd83fa220c2c0880883fb15dc2bc880282d305a468841fb896213020f4c46d181906d63cb8de4801b06d41bc800c83c70df468641c98392314a0f0cbd50d121acc5ec409d87d2078c04e41b586620ccc0fe81b503bf0cd419b911e836b0ccc19881b5178e2f241bd8bcc836b0ccc19881b507060e2469c41b586660cc469e837f1aa1065e1848155202e364200ac25306123caa006c015001a01d20c2c333066210a42ae83a68303023c78541798e021dec225416b8062367a0b4cd1b08da33420afc02d09ee1c3c1a2415d8f7a0e1c29d412b8992134c2d44129851e07fc0b540ff806e361a069c4611e3e118a03cca990d76292a034c65f08f9017e34085db1cc9014e2178ecf1e99012e0a08e3c8087158c2e685848047010c01183791b8201e2011c0690096014c5ab804303022cb40c38b5b04061a7c34d80c1159a008c2e585dd16ba14141f485a48047014c025804303022cb410180c1159a061c5ad8183167e03fc0b4869d0d36008c02f8fcf0252130c3d0875501a604642208b050c9638ec5b0844715ed04a634e869b0ce61a148678b6080bf014c02582030086060459680c1159a00ec05d8e1d15c5008e029804b0406010c0c08b2d01822b3401d80bb15c603fc0c38b5b09d6060c59f80230a1205645b0866f0d0a0f0477584c280a70514021805302ba057c28485050a6a03fc02f8203030606040c38495093204ac5998b2916722cd40bc8129032d05e634f85cb0b9a170459b412b828a010c029815d02be1424282853501fe017c10181830d3e05e40c2812b0369061602181870306080c0a280530a12017c0af815d02f206145a141b59682065c08c8b10832f1a1426187a10eaa034c7028119088203d45764179892a1264094c45f025104ae2e585dd0bae17045bf41299682385c0f040ff969a017e0258043028a017a034c043030e05a403c853515a2104c29a80691ce901e60258b5880bf142c5ac80538d3e1a74199910c809705a455d804b0086061c5b7404b8086060434f869d0a2a0e1402583310a162b446fd853300a6) (q (ReplayFast.packedGroup 6 0x217a134c6110e2609a2009c0931ffe3d82005c0130486002a009c0130017002c1344013848a002c15c801310bd0ae61238229057118f62fd86b710b50ae631e86bb0ff606cc3ed8fd90e063f1c38f82b9108918f635d880e8c4f12b4365461586460ac22eac5ff0ace18022e6c0b1015e008408690b68b33156c1218585835e00d40d440df84ae037a278c4b50c6242042c885870d5a1a4416e854709e20d02270c55720e9137e25383b3091d13662198f5c89a309046ce44b3801200140894443993e04545e243a5858e0e921f8c4b307e1076e01181da860f12941834135895204d2102c0eb0409010e2738042884b12d431e4319895a0c620dfc2e5037d100e2c78fde87370e6c74342d39f76100a104c2d304110fae18f83ea874b0c7c221430385e61cda167c2bb1ff1074616781d085730c0c7e841bf85da06fa0a2c30d02890ac634d90b0830b12f40c242698c4e18520a3c2b1049609a20a2c59921f903e617e8faa80330e9442d400b828e1c4c42d83a51e2e19dc2c28fc70572051c38984d10016007427087db10b6206400c864901f22134075861d180900660a387db0cee3f1c4228f170ff63d8438187690dd212a4389885b057212c434d84df09b2138400c842510920efc0a285cd085220fc24e84330cd2214432885d4828b105c0a28cf10396309481e8243101d161678b814709620c2c3ba900f0ae60ae43fd87db108a12a47b087030ed210967f1884885731c3c33f41478e2610941858585055e051c15c8837056220a22c2c7130e7e3c5c2c282350d7e202a2c2c42506160bc439f8f170e260c5c19387490dfe1afc3f8882901ca1612151c08d0ea1051e16d871309b2051c270814b054a0a8c0888668884b1cfc78b8713084a12c439f87750be6130239fc7130c211c96808900c8e273ccc15646118d7e1b0445145e382960514184827e81430c8482740138bf61c4c00986110016051400c82ad0bc60b6c18486bb062e203436088a91f8e221c05090ed01261c9441d82b7186634640e58c128e4b051c0a5866305491c4e24685fa857f3d0c26042b9857e0ae440b41f583ea17cc0f6470f811a3d8a2bcc42f0405081e1628578802713440058013003217ec1568207055e178c18486bb0d8222a42ad90ef013201d42148fc70982221c8768e1105b119be2e485f6840f17ec15684d9028e13840a5866f0c9e19c416385e305b60a8c15685e306121aec44f84bb101a184415686bb062e178c18482db028e002c0a48019011a026460d8fc3026e1d1c5f287cb0d6a16c41038227102919be2fd82ad0596007400985fb055a19bc089870f0d76227a387c6bb1076195c0818cd68cdf051c163866f055117ee35f86bb115d17561af8c46896f12dc847439d873a1094246c2cb055910961ce84250bf6175415786bf0919194e046812c891b0384405883705ea12343a486ff0b0b161409687f08bab17ec1ce85d5084a0abc0a581450ca60c2c143863f0e1e202c41b8897091a1d2437f90390fe11c3e35f85fa8ca717ec32986bf115d194e1ce82af084a17ec329880b106e12343a486ff1fb21fc2329c6c30bf710943fd800b003202643ed808d105a216c26c84e10cd6194c62c45d5884a0b341ce4425873a0b142ea885b10321fec0a3800b029200740a58145003202643ed80f1011a0394387832117e22fd417781cb084a08b41878c01101e1a9c10f8c050bce1a045ff45d58d7e0e74162880b046a20a4005801d003202642c287f101e203945fa439d8baa425c2fd839d10b620fc2ae83a58d7a215a1cec5fb0baa43ac84b81470e260adc161886f0aba0e741d288a3084a1d14392873f19f11d16687873f8836223a392c7cd0836344a389d0eb212e002c00980750aba109468545fba1d6002c0098e60884b17ec42b82390ff50fc621283f08e1f02340728ac48dbf0e1c76c46c999821acc65e466f828e004c00e814b20a2044a313c6bb0cdd1856313885e8bf708d411d88068bab051c0058013028a416484b431188523fb2156c6150baa0c4415685fb095a0af435d86c90fe917ee35d88988b9b136400984291b910ab62e685d5109a10cc256831110be0bfc005801d055a03c43ed882d08c603942fd824b0c2641c463746218cae160a2e6c5d5062218842e687f510be226425686c989820bdc0a3800b0026051418b86c9064e1b0411488a90852156c367c07503551b263a486ff201a221c7e3866f8d8222a2310c6210d761f6a310c5d50d76213425684c10c42189e35c88568c43214426c800b002600647e38429013621144248db9107e01d4047806f17211756188866f0c4e175419086bb028e052c41585cd0fea0bf489080fd0c411756188866f0c4e1aec188866f0c4e20ac2e687f510760bf4252903906261c0c38086ff0ed21bd43a485d5064e21cc114823b1152156c2148fc70c0222444438573011e3f8a313c44110321f6c42f8627094a187c380877b1e9a2144156882d0bf6092c7a242ad828e052c19081110cc60ab230ac3110c2919be18880e90c2b185440c4617895a13022e1c5c30c2e32ac1c48ca28c2f0dfc1c18ca48b872e9c5d2837b17510c4600e800b01e2185c25883110982170c33b87db0fce03a45fe866f1e2e3f1c33fc7d301221f8a337c6c10fd5170e33f866e8623007400580f10c2e19dc18886cf0d92) (ReplayFast.packedGroup 6 0x8d411c8a508f07254c11d897c82670bf40994781899a3a5a3bcc49d0c1e10fa3b1c16b1c1d1d060018740872b0e54048808f11810e564b4808d1219088e1118763153e3f1c1ca476384461b0452a4395844629fc52a839504760c9454f86bf1542156c11889b504762a7c11a898104520c8c4918a8f201a023c25484bd0dfa1c0c38087710ed21bd47f185730bf216c42de840f05a602ec4f980e502490e561118a5514fe1d8c49182f7201a023c25487030dfe1ba43a4875f14ce0c5c36086bf0c220c9c54f8aa113e60abc15b84290ab2412c50e83950eef090c2ea47638446295453f89b51246403404787030dd240f454746d18d3a375a004c00906b104c609886d08e8304c43a0476182621e62263c131098d000e09880028e1f06e408642238d76088a352c4a30c3e1a92111c70f04463f1c51b452f864604f2111c8f51b161c0c3b486e90e0e023c25581270ec2266c35b8a530446254c7f28a4084470c8c0db8241148212f420b83b31fc6137c1e78573085a088c51581df8852077a111c33900de0cec0658a49014a12b410e822308be14bc2de800c8ec3362c37e8771217629023afc06f217d1d7603790488e9f35f4771473f874e14c47f3470f8d722942375c23521bd095e1b382568cff160400945c38ab63ccc0b882c90352097c2cc8ead0b220592004c009087d11c62838352889f09647c0444b8cbe196c0284425837a0432197c0e108490cb62b99080865715a43ba42b584960ad486a432984d204f20c0c0e9089d04c6098870f0302214c194832f0fba049c25280e708961ddc197832d09761bb2151c0e50b8504c609881810fb904c6151870f030204c4420885d109e214c25d832b0cfe211a195c70f0302214c25d81311082049c197832d1f8e2164195886109561bac3b1875c865712b4387818110a604c44208f6f09820b6c425841308e10a8e0938181065e0cac3a7875f09761944427873f108e12ac23788610f021bfc15186bd10b10a8e0c0900f1e2e1dac17887fd0546206a3aec4210eb91d7e387818110a51d3e09384a90e7f1c3c0c08853065e0cac19684bb0ca21e0a33fc41d0cfd1c3e0c0813110821c3c423841d03021c3c42387dd030219fc25e884a8cff12a433f470f83021c3c7e388588e1f0604425870f0ee61ae435e86ff10c221742d187fd0fba1cec7e0884e8cff0ca4197832d0c7b049c047863c889f187422741818d7e06022a0c623068106062a081810cfe3f1c442467f83023f1c33f887f03021f9439f86bb10fa222439dc4ad08663ccc27f86310a1119fe0c08fc70262218c3f2873f10fa12b42608879082619fc16d8f6f0d7622222a0c6c10a8119fe25c84708a83229409888690a821064446454183022204257813110d2223425e84c10fda1d3c2a08833064211c426c889c88e30cbc195832d0eba1d843b8875708161cf42384541862e0cbc195867f113a040c23886570a8119fe0c08881095e10cc3af869b1b5642022a0c1270f021e1c2a0873b0956160c4558f33104d11263b28784879b019c6e441818302185c1e6418188920f34209867f1e2e1dac35f8317065206043f987d50fb2420415e80910ae63f0c79d83d08ebf1aec45547438a620a2233fc1310d821e2c434444982621aec43a875f0fed0f36360813106520cbc196878d0e9e128433f875f083a1d743b187430ef20f341e78449089615cc048861301c203a43ea8f0f0fb11e3609888650ebe1fa23c5c7ed0ebf10740c0475d86520cac037838e8e9f1d3c3f6475b86a6439c28386a88e9f1cfc44a467f8e7e1f82308c2f7057a365478841318c2210a433f81310826108c44081810fd90c0e08183028cff1b0409846118cfe18440fd87f68c2307ec33f84c1095e12b4444861111351d160d0819f075d080e30e82028e7f0ca41978737894a039c0bc90388e3b1d3c36d87139e720c9a33fc6bb02611926129901a868f3c7481b41318c92218442587dd097a0ca4197832d024e12ac37687670262211c20b867e826312ac197832d024e1bb437e83c1060a12ac7718131010e038407383468e1f12f4195832d0b66423233fc08f079d192632481fa8cef1d5c3bb46498826108c214832b065a211c4258859097a16cc20487730c9212a43ee46498a82049c3ee418186520cb480684a9030118f638e83ce8c23039c24f8329065a023c81687030ed20f3c20b8892868f213c1a3884688a312bc342444f889e121c22845e3a08a19a2268c3690279095e0db82dd04ae07bc268803b0041116e1eb845b1ba5173678890290b051506196832f0dd513c62c5805089d30acc15b89d089c723dc35c88fa899f00e484d80f2891b08fc5d9444587ca439a20ac1bd01090fee1fd80e501d223fa1fdc8d301ce2752005c00b0b990fae00584f087ab002c26743b7801615021dac00b09c507ce00581f2874b002c7f4400d80160032086c00b02190e76005844483bb002c0ee439580160e921b4c00b08290b4e00582d286cf002c1fd434380160faa1a0c00b07a90ae600583b6855b002c1da426980160e520a5c00b06d105260058366828b002c1a140fb801603ea028c00b068100860058020803b19e4274401980a2390a005c00b073a052400e814b00320ab42468e3f0bc6364431c8ff68033002c1ce82b9028a09a400c45fb8616192215cc63d0bf6))) (q (ReplayFast.packedGroup 6 0x41ec090448781ca0484243833e845f0c0411742cf81ca0b3c32a84b90e1e121e24386f0907f20e4028483b876620ea41ec55702b206c2102cf071e3a0812101c42f04051c162ae8704907712e47a5401b824e3c24217801a88130c6c25e8409203a1ad41ae83950c9e11f241cc31f02e20b2415690a0906f154441ac5950c0120ce2148fee906318ac0a5482d905a0dba417c4a90af6024c7b08f0303fd05260bb8148905b135c414482b8a9e06346ed48298a5a209e6e082208e1f0acc19fc33f1e211b763878f10890f121c36e46df805e1b7a412c82311aa03a4485482381ca039c4ef46338c661bf2410c4b30145207e04689448e1f039416090568d270af417983268c671d5c23942258dfa0894380433f81ca415a163c33f11e10a0e081865708e508963bd812704490a063198efd058e16442c382ad0d2509c630f90bc82c70c2419082c704a63ca414182810376058c13882ad0e1d173608185cc903b18e434c481b856e0a5a40cc2c517c5205e11c895684ff094c162815504fe415471f4425884a3f6a387c70f1d791666164824302e216640058bb3084a41f240ad0f30ca2281a409d08107d616442c382ac88f711ec348481184864012407c42d0dd90a4608882908b7f090c2df905c900705c40d647e1863e38023a0c091116d15262df854882f7008c0bd4705875e38340d5402b98822ff460a8c1f18a230ec291837d00551ac609387051ea5042e085847c8a9315242ff464d80821ac22cfc30d0b3d08ce32682328cbb0914401427b85fa1f82138c27b04e1188618d862085ff0bcc17f444f8cba113a2a2c3970a8912360db848c8a3f1a2428f4207863e081a262c507098900ae275802a8dbf13ac36f43b78ace0eda169c24305a5188608186208a7f0c8c29f433f9ec2253a19ec33f067a1d0218ec31d0b761ad4204864f1e5d203607389ca846708cc4ce8239125908ce119822d12a916d62da8a42901728e411c894c8c6f095431b8050877b0ef4884464d847608c411a893285f30be417f864c901306a476481ae82f706dc0bd48078a5211f2402cd351ad9153601b835a8a6f0dac2a6865f0a6d200e2cd908a900301cc1a483a88fff154c02847fd8a5a1f9a131cda10a5638c212bc263223905ee0bd825705dd1fd60be87f484af09640be825683fb10cc0fe47fb89f241e23fccc75016e30b2041c0831e9d1fde80391168feb199c15447f3886611843f980748d631ebc73986b088c300dc01984608fe7016402e8f188217384c23f40df8216037a3f8c3e703e1167e32d859e8fdf1fbc34c459f8cbe1a2c2cf47ef874e0eb401b91108b3f167c35547ed9dca11f23f5c3f30f7d1fa602b8e808fcf17fc2ea85c88fcb3254685811719a11f8e6588bcd022a337217fc2ff05fa23ea3f0c24b01ca42d23efc55b05711f76084825a8fb710cc7594161868205823ecca0113fa0cec4fd478b874e00dc1d64161848206dc18481ef02c21e2c2fc45fd8bfe17f42a383668faf0914820475f8a62149c1d646418c821d7a195c32b01f51e0e32f87828fab3bb40f847d3945223b483989c48c2b06dc30a47cd8c961a423daca3b011e23e216bc56d05ad13a63db84e90f6a281a3dbc4e90f6d1f0e0aa82451b011ede16182bd13851ed616089b88f671ecc4e88a5b0c3e29323d9ce2313a618644e54649858e19223d5c57100a113a615d84e88b4316842c7805083db06dc11f81ec84e3008c13847a586ca0ac23d1c317063a262a3cccdd300660eaa2aac54d0aaa0142268c32309a11e4621c84808f1b1354264864a88073d6c201478388660034225875f869e445a00bc01708763bfa375c05d1d851a160db824103d9182e0b981aa8b87004400280f6872b088c25886851f8a088c342860b1e2e1bac114839509621d7c11a8969118225c480684a90d7e1c0c380897f0ed21cb479985c31fc624f44a3857301ca1aa430981468ebf3c5c3758229072a12c451b895311ea290418084a91ec21c0c38087690e5a3f8c2b981cb0d521dd4309830b139a039413582c10566294c2e18a028c17088c3428f17013e1e0c11184b10982088c78b84b1082610a43af87910c161e323c8c395013e088c18587750be6309a3afcf170852104c79987990c170e54305900d09521c0c37480d1062e01bc30889d68c17182c46c8901057a0c5c804875e8f070e5451b895311ea29043c18f61082e1c0c374875f145610a41218c248f1b1afc53e4447989a30e42238bfa8f071bac51b895311ea266c52084a90f211d7634585368d0b1d74342878d04460c5c2d1878312fa0bd4490808d0f563ccc4f88793857a0394809475d8d821a16528879314a21e3411185a30f0623d411185a312a6023479989cd05f612c4072812d0e061ba43ae868514551e363c687a50f461eae35f8a9c8f4b1e3411184b11e661e8c53d8a8d13e22484047900d09521c0c3b48fe30ae61dd41868783062e18423d1c6c10f191e6618b8f3313c2243417b861101ca0af4252832714e61d2431886ff1e460e54096478d94a228dc11188f514821e343c9c6bd14a51e3e2168ee68f1b12a404784b11e66273407c87030ed23f8c2b9857b0eea0c344a9478b830e0882305c2f705e6236206dc60b01b610fa2cfc59f0b1a01423c3d0f314051e1629986708f071e143c146eb8dd624c411889528f0b) (q (ReplayFast.packedGroup 6 0x22ea301c8b90d76180c46344ff8cb2231c27f88b90c0707ec3018653117e03a412e80f51f8e10a445e88bb067601bc6538335175513fe32c88c7117210cc27f84b11172194c12e85090c621b3a27fc4ff0d9f1afc46246598d7622e2329c8b90d7e231445c88b51e6615ba30fc8b90c071b04461456f8d76231a295c3010e420752133c0e5210e099a292c0d11af604b21a1c4c91ba10cbe66f8d2b022e32ca149c29319a90b5e213860085670acc125861f0f89099e12580e504cd0a3e27e85030c01007616e902a80030a3c301801d0cb200043dd871b1c110a9e34d830b1fb60c8479984b104a6136c269856b0ade19a488290630f2a0b14153422b939e079e0f389f70962236c11589e3011e403425487030ed20b5c4f680f501ce279c7f185730eea2ff4186809e85af236c11589e3201a1c0c3b484a9011e0b5c0f389f7210215cc7f189e68457236c29289ed20721c0c38f81e713ee168c49f808d09620cbc4f887010ef620e430986a90ae608ac4c4858b0d5a0b7437f87490dfa1d5c16b9085062e0a0c7e189c1055e116c1a14525865e27c446d81e713ee168c49f808d05ae42040fd842307d2279c4ec806f06be2e547368c40865f079c4fb85a3127e08d446d808d05ae0bdc0fd84130846276403780d10dce1bfc81c812d065e27b216bc6bf13e9079e35d89ce83cb0c04329417582ea23ac35d88e082eb23840ba81af8d82239a0bac8e11e2e22dc3a583171f860af435f88cf1e6623a20abc8fb011e28f206fc06700b20ea206bc6811ab500ee0b8909f047e00ec0c2817502ae220c0d782e1036e364424682d7015e0da4086884d01be03d406b8ea482af055c03981e4835f08fc24681710592157c2c2800a82eb08fc01d909f030a05d429587fb0a4a1584005848c82eb00ec0c2909f047e220c295848d02e206bc0f381750d9d06be11f803b03e237340ac8185213e220c29581b71b22123418f81af206a01d20d7c171035e0b240578369021a213470d80df01ea035c88c452ba13e00ec11f818502ae42cc0f841e5910a07c206fc52b1d76037c3344185847e00ec0db8d91213e12340b8831f1f4e16f40d38341107e1b440f281e70bce06a415781ab030a103e0bd840e830b0bc416b85b1014a1d440c283670d6e27423a8c0e500d61a7409b884d074a127c77d8f10830b27ac0c289e483cb123405781e4887b1afc35d8a6c83cb08fc01d81f102ae427c0d3834104b205c40f2819b0879165635b8a2e887b043470c41e5847e00ec0f88157063e427c0d383411f4e1a74246860105ae0da421e911e834f1654856407b94d61aec516403b80f605c401d81e5047e123486981a705920a8e43c81ef8d6e21da03dc03b03ca08fc0b8848d21a606ac2a9909f0b7a0c7c7d3803b03ca0c24178848d00f6021c2d880a5047e05c441f8e0f1f1600f401c81ab0bda157477c81ef081e0a8c35b87508547274c1518a308ea328ec0c28a44881f23ec0f9c6b711f107be0bd86bb03de1bf43b886bf152a2a1425e840e83df1d4443a417b8d7e1aec494403b891a01ec11f81b703e605ec0f7803b013505ee2ca817a83e708fc84f848d02e206dc03d83f3213a383c7c581f302ae22166bc84f90355220e0db90931b39121e1608486910311fc7478480893712a4047849a8d3b1a7434f8050902f0bdc6ca9038876b12c41da437580ba0dd2402c36f1e2614a434b476d900a184c3b68d351add1b8e371881714ad21fe1f38ef69097212c43f8d610712351243fc38d21fd209e144882686cf1aec1b3487d8d0235ba43cc87910f71aec35c8a5690f32a8c3608a5a90ef1af435f8a588dc708ec11a898286cf1afc4fc420984121b8a0bec5b510ed05160a28eb682f706dc18f86d1068209040db831f0da2213c0be817b06ce07ba43bc99d0b66265a43ac9e5201a237a439c23b046a25e238ec2bd0e3921c6870894c90df0acc31081030e721be4091429fa21e1efa06cc29f01b121b66be8132903f06cc3584741903e1d02427c2411b51203616e91128c9b203425ac0e501d223ca138c77b04e1118e25a84630c9a117a40ac469102920e625290328c1f12ec7a3445b899a20e2138c4a304e1037606e860e812b0254427431d897a0c721f1c3e308b51e663cc80f68657124c19547418e8223920e4c1c921b6073489441c999ea072468b486b99fa35141f68cd88c8b1404322422f9e123ff411742c7858e28ca434d0071b75214632b885090cf3f9451345dd8bba292a40fc08f103d1f0e1ed83e10bed07fe2bb81fe85a706dc3e1858905a521960b9854f035d218e1c18d5490c3216c348422197b22edc2368bc8837f088410e8525037d17762d98a3e82b7056c81045d799ba11b46a8427984f206aa2e8d0230bba17442eb8d688bbb35c42ee8d6a90bf056c83382e890bb35342368cd88d5f0f6435740ef886603ba42dc4cd099219c2149c293176d21667708050821736d4085404980922f8a307c60f04b5215e047808d1271214e4f5835f13b9186630c88d68c6718cc81b45b58b7616d23c3c8150f0d214632888e8909f06e473445b78b6e16e43b0484d85ba3a32425cc71179921260208356908f3fcc88848459b6e06b208dcd33197a046c5ea484381aa37f2420c00501e10a0e25d82828e1f20a46e445a785ba169a167c103059d006e25c801a8cab) (ReplayFast.packedGroup 6 0x78c8908bf718062ffc5f98bf914c213ac2dd814e8217052c7568f330056156c07a8f17096e027c0bf8189031a1214188844502160d220a5c17f00561a2c799863101ea3c5c7e386c9013e20942ce811b98b21acc62a410b99722eac1c58ca68057156c0fd810b005605fc40881fb0d321a5c3dc8f331e2e17cc0a5853304bd042e31890810be21a62015c55b052e07ec2e582811e6610a42138f17096205fc34b87b90d32197c317814b00a20d4c3ba85f905be15c424b810b005606b40b2800520fe372408d402b81ea027c78087e9032a00ac390821117ee300c5ff8bf317c2314c2778332805703d404f802a852f07ec1408f33096210a478b82970fd2156c34b87b90d321e1412f85f30eea0b6c285813c852f07ec1408f3301ea109c78b842902fe156c34b87b910b63c4c3c2835321f6078c149813702350a062ad82c9050216442c382ad0d2d0a0678b817f05020a6421385f685030a04258877485030a0414d8ead0c5e0b7416d82c900a20ab480f4281896205fc3ba82db05ba0ef4265855b0bee0a5c84082810b9610a41a9824305920f0c331911b013e03d479280b3027a384c08d8195069a00ae37b802a869b027c390834984222ff208dc0f5013e046c87d83fb04222fcc5f0851b17f10a6e311844f09221aa214cc5470aa205fc25b900f0c460b7c42c429782fe17e4756868f0d120f0a104c8471fcd05fe0bf81fa83c7026c081839482ff17a42138f170852013c10884b10eea0b6c84082090c5e0d4c0bf8efd0bda17bc0f18ef91c8e019c09e41e383c603d4390859d104622ca108c7c51ed108262f48eac82ff18bc2a0415191da0544360890282a305fc4828151120e3ccc78b84ff041224040fd873b084e0fec07a809f0f8a2ff2104c151120e05fc4828f3311a623b478b84ff046a0c5c349874b0dea1d1c39987230e920af4310809b0642204c1fd80f5024203f41648599027a2bc446580a5041105fe35f88ec82a31aec476409b93f6026c35f8a111e6626ec471817f12863c5c0a8417f846a059e046815d862e160a0a8c6c1141d026e35d8a1280cb06340a8818f0536019429a8dbf031205741d7809b05da1a7c34e8503069a042429f86010b81026e14d818f031a05741d6815108ee0ebc29a818900ca36fc0bf8167042205ac04f8e0f013636f403f849d095a373c70888331b4508460c68189026e15920b3c349095e0f7c14c821104d105760c6818f02ba37040a887ad1052059c07e82af0c9e20dc14b87350dfe130424f84b1095a3c4441f82cb0b2920fe1fd8c6f13b920de14d882901fa0abc26084b1095a284c5058305224120a647684c109621aec483453582a214d429987ad88fa1c3624884c082bb37041c641519b6e0544386818f031a0eb436086b903f628c20a8c151031e0634032829b022612cc1d68617098204dc257909d06aa31f40ae8c7b188202d45e4415d82ba31fc05c8c5082bb05745f580bd1729057628a815d18f202d45e34151831e06341d6870d053619cc0a8866d031a2f646b28189018e346a386c18f031a0e320a8c6511419010e0a881cf0e1a1eb402147c78f4e0fb2352d0730f8e1a92031c0631d5520767b587b28bfb20dc1a085fc903702342c147ff8c261fea06cc0d905dd1fee6d7827a879f0ecc20b83ce8ca720a4745438da1d20e343298bc88fbb371c6e447d59252187448f4331899a0cc23e2c1c50b3a023447e47bb8d360a8a28ec51d1ce11e5635b8a3c8c9b1674438808d11dd12d632684b511a11e4e254808f205a1c0c3b483cf07a60ce42b9850c861308ac07283088ecb176c2e98bde8ea331046ab83cb1a711c86656872119711ce635e86c1145d11761a990e708b910162028c508b2b10f42ca8a3083c734540f18d108a431efc76340018a420002390c37d194d1c6e2a587fe8a23144428a85171a011be60ad8d8282df37cc0b746f78b3a2092367c1110fb91676047809109fd13c651a808f11e5128e2ce84f08567128c07482b2802b0b1400a46778c2e2a6a32cc6bb1525194e1c08bd0871b0e34431461f8d8229a2301ccff1a0e11b466743c79a4234b41e38c32828b0514028456f85221af451d4291852228e2239c67708e50a46487825b8ade1aec541869b09621afc5408f3304560c5c39d8a75094a184411a823112d626a41da8f7f0c2a0a44269801704b515be18b856f0d7e2a0453d8f330456180c4b5808d046a160a301cf3304563c9c7918a750c2615e22c1c2f70f2515be35d8a82861308ac074891a84ff0c2413f44f58596207207bc433087603da1c7c4b109e90c0e31c91008247268c1188a2c81c70b2c34b40c1a1ce1f52044c0e712cd009601289550ade255411582bd09fe1aec072898501123dbc31882dd05923c94805895f00de327c72c8bc4811308ac27f80e501ea012e1648c9e804b13fc4aa897d004a1bf439989490cae0c4c08185830ade08aa012c94906260bdc4be8025130a3ccc115865702060adc0728583060604b439c80c10df20472012cc6f004a0394115402598de3b8c01280e112920c4c17b897d1b1625ac07389790c723f5c232895f0672040c15b80e300de022409186f10dee1bd439987650e960c9c11880c50cae0e3c025881a8adf3ccc35d898489ff22e42b78603095a130445c865309fe230435f88c50c3e204c21488b710de))))) (q (q (q (ReplayFast.packedGroup 6 0x39c526433388860a4a16bc84b075e01ea08cc11702322eaa15cc22b05820af452b42a78792347214dc0231b9a3bb41eb8bbe85330d7c03d427b8646371c3ee882d051240ba133c0e501ce24ea12fc2430a9107f67f584b30131079e78880e51df5070e35f898683531fe405f80c517c905fe1d6838d00f505be0338eaa82c30f1c61583c5185905461d48cfb00f504b687d807a82470cec03d409b859a06a203dc07b02c228c40968a2701361ce4516409b897a026c309807b024612b40a881271f8e13043548a251f5e104c2b98ccd09520ecc3c7416180f6289c0e184bd02a212ac04d861300f6048c2568127144a3ebc6c583b30e061c1c2478769085a3cb41e7409b80f60584518869b024612b40b78433093a05fc04d89c482ff10cc31f830b20c60c641ee84628137048c0b7807b02c228c40e9809b025a0544072827b0e5e1b640f2817e83a704448228f190e86389a0b7c07b02c228c4096816f024612b40a88a2b097619443b584c1138a0bf407282c1090e03f4081809b064204f405286bd02fe28b404681e5084e1c0c3808a25144e1ba43b4872d09523f8c7a88fe0838f10cc30b8f8703f904b6096812282c3058403d81c38d723f1c51641618d7201ec5168faf144a05442558123095a049c51384bd0766097c77187c90dfa1c0c2b987710dda1da485d842d079e265419c845f0c6a18943ef412382a201ec0918a31060a058451584bb1452049c81b87070d7228b47e381e6824701ec0b08a2b145205440e1809b024605bc0e3894b060237cc12841c780f63c5c35e8a2c8387048c0bf807b02a228a40b08a2b024605bc10189c50d360c2c7ed8253064212940e28f530dfa1d5c30780fd027a0b147e48081054e070a091c07b14520584515815101ce12c4799812303f6074c07a85a30af2252c309808d0d520fa45fe416180f605840a88a29094a071c0bf8739038a02347a98a2d0e061da403d84b102a228a42528fc7013e289451380e71fc62ff42b9824b8efe03d20e3c16100f6054451484a51e66048c01581fb138a1f4c2d18a2d08260bf437e87030e02252c5138fb704721f2c3d8872d011a12f42d980a5208a026c18d827b04ce092c35a86130d62193c0e390010d21058603d8151146205844a586b9145a3f1c5128fd90e061da4433416182a201ec518830514521adc0b78299206e1c0c38087070ed21cb403d8a3102a2049c35c8a2d1f8e28947d78a27097a137c844842d0ae61a8c7ae8161013609ec4e2429980f628c40a889950d7228b47e38a251b161bf43b890bb144d0a5e86e825a850303d45fe425f8d6e05ba12ac08f2111084684e8e6e830b0d0c3c0867082c33eec12a816080f71aec108843d042201ec4b1831704be3f0c0c282b70135061610886c114d601ec4b18151030a1bf439182350b32269c0d9820b14c5097e10886c114d601ec4b187490dfe05440c2cf611f8e297a03dc2110d82061435d807b0b2a277412281550596156c80181b100b6406403a422f8b360b5a0c2c2f304221b0418b86bb00f616540a880e504be297c0c2808f0952026c13385830ff608bc0a682310c260e544d3855b0d22298c32d839d082e0ecc3c982b884bf109c2cd87d6830b084418b8a5f011e160c1188185134d08be32b85cd1f8e12a452f4211845e097c0a886a10d820c5c339802b0b463ccc108829713b108be117825f8d7e05ba12dc25b0cea21f212dcd6d0cf635da124c2490cea1a046634249998a19ec66441d180561f320bfc16f0d7e1af42ca894b1e2e28b20b7ca2f02a2187c21e8f1712c20bd4258831702fe29743e282351f56346425487030e3e05bc4d2881f002607442b9877f13b505be30f82430c3e10f478b89610d360c5c0a8823502fe297468c84a9055e18440b789db04a60c2c3f081711f92217c212417f8c3e10f478b8961046a023418b817f0b06276a117c12d0245079e5128a2b1ff6289a091c1511e660fec07a8123138a28a451284a101f2023c380877b03ce2654117809f17f908be79989c51e460ed430a861304921fec85e905b013628ac15781110fe9079e0158f33138a03e4380877b0e061ba404784a1145a08bc7d6894b014a3c8c30987fb217a026c8228a2a824700ac3608a650056054412d84a11e66079c15e83170c22366c0918f23219618520e9cf330056097a096cf330056097c793802b1e66420431881510e760a0414c894b145628b47b782df05e20b6c2b981fb011a08e4209812d0a4a1bf4381806b0e661ba438f8621019a074c79f809b014a05344ca82c9100605c411386950aae159c15642998e760544793802b062e1b0401282979b36206a140c0e504bf08ac36089c48423257c4b0802b12c5078e0739047206d05fe80a85948297167446a40f189623ab43ba862305be1eaa015c2811e2e3ccc258855b029612dc756814f00561cec30b83eb199a17cc21a84370f0a05fc2328bbb01e200cc0d5417f9c1a43220a7c4b10d9500ae799802b1e2e052c25b88250b3a3ab42c38591013e156c1a983fb029e112c7898404829f052c2ad86908057052c75685870b2212dc2ad8691089600ac1a990f10a9a10a4085c75f1fe500ae085828102963ab42c885871e6600ac2ad8691089603d40bf84b10d5a0bc425b82af029e10a40b2c7450621053e2e58f17013e3c4c39081510422) (q (ReplayFast.packedGroup 6 0x164245415b8e1a0e2439e86cd034a1b6423f847d0eae056a12bc1f1054d056e019819d19e2069426084b10a3e04440ad8257137a0adc4e3475788fa11fc1c480330e7a1b340ce8cf1034a1b643a584c10962147c088815b04ae26fc15b89ca86ab185c1a9cddf06a60cd41aa84c91f4a05fa3a5c1231a791cf625687f28c6b0a646a843898c6a0e245e3837b17911ce61bf8bd4871318d41c183891a710986698837d1a3d04a66888cff1a4a33b46568d591aba3b543cb812884af095c130445b8d0e13bc22d445588aa0a4239bc493098101fe04c809f00fe3a8a22ac6b908a91cd66568ca706fa32e2397ca1f0d82281a395c6bd0d7e1c9e4aa808d11ed1c8e35d859d046a25ba390ccdb022e32b222dc5db08b51c766288687185d1c4e2578d988e0b1c14148841b14651c1620f84171485117e2b0845f100d1bee2808db28db710cc75346d99a4a34a41bd8d1e8d9b1b3469e8d3907023512366c6cd1aa20df46b046cd86f60e1c6aa438b9a1a0e2c5e046cb8a52209a32bc6571445121e613829f17810eae2748486825b0eac096456189f21582358c29919b5154e2a988348353140c16b40b9835202e2356c06f02491a7e34f80bb017a324a34fcc67018e319233aca3f1e2e292c18684b10b461dd451a857311e609543b7870701f219d44e5423980de108411c88f30602023432a8525149e12d433acf330d7a293232ad03b1dc515e62178736846308c411d89b688ab1b0451e4425884a1e5451d434f8d9a0d5c1a7845488bf13e46d34315a0d23962138c1910bf1082e01586bf122d08162ce8965011a24220e1cf17005624420c7c115181905d602c867482cf07345c6415d847e063a064c0c9148e1afc54a40c982ba032435f89f9130e059c49440c982ea26844e98a5b12b223ec51e80e5011a109c0f287030dd2070c82280a5019a032420c806b02e2090c38241c381ca079438086f5011a0814111415d8642167420b815d13a6296c47d84a910da1cf436e415d8b3a1afc4fc815d125105d60ba81c3011a06cc13889d301ca079437e87230416291a138c3150b060d9a0e1c1c312b1081616080e5040a0494527862700dd05d649486bf11f505360578ff08077002c01d41038946401a025c04b01d2040c2bc81750d761b04493814d0efa3d342508fc71225053617982bd0df61b6c22f812504d608a4035814d05923cda0bac17504e223aa025c0e9020600ac2bc82bd04ba110407a86c10096239a0a3c2f30de61bd4395874b0e25040e15e81030caa051a22bc4571ddd02e66118d09017231b233cc3d70082115487a4675895a01d43f984b28ce319c433a8d5f06f6359a33ac38706fa354a338cd4f1a760e046a046639a8e35a41be8d568bfb17f449b465b85b63c32312c2b7143113ee6a58d5b06fe2f5a27cc55309f213ec2ab86248c6b34f45e6837f1aa118be0e78b8e8b7716ec68846259d5a0a8a000c67900010a9e153894c8c3f244c40b8a788c2328d425288ee8c1f1afc49246018c260e3a2fec22b0af6271a2fdc7d511bd17be6b48d57070a2f4a2f6cbd31a8e0dfc6ab43c7896a03d43d98ca0854f1afc4b64161878e0a9c0b0434f89960d3c1df45d785ee0bd427f45cd923e03942dec9ef01ce237a133c26709fd0f266288d6907923582248c4910222411423f84810cce0a2219dc33b11f11616162819d050907ce3e486bb03e5123675c82db0322375214bc711052e3722049c4a91ec23c0c049443d87ae115206cc30f01b1002e11f82c9091a10f40b8800b212216142a785a08b772f041bf8d0c8b333454686837d1a21165616d8e5287ff0ff41ff8c768b17162c7564591848a027a2c3c31f036e40d2299c06f0a6511b623680bf0aa3175c6b2446d990631a42368c7a84c3098465a45478d6e28222a0c02b06221564825854903be16f473e87b90c6e00348664535864a1c9a299c123178d147663c8c7b06fa31fa28dcc5109bb30ec1be8c40831f063c0cd84dc89fb20c41c744df807a0f9c707401d806200d400e44c39ade0df46a6449f893e08d4118892e893f25441168998891f023c0ab86b90521122e386847e890f3354692846d1a6d014e25c8052890b046473c82d688f30b147fa4093812616041e944638d76249a069c03706aa12b4069439190ba34e21bcc379098501ee1c8807a87170e2c03d441d883a01ea20cc41900f51086210807a87130e2403d4387870e01ea1c2c38500f50e0e1c1807a87030e0403d437f86fe01ea1bec37d00f50dee1bd807a86c70d8c03d436186c201ea22fc2f30e390f761ee8d5488b7145c3e34241848217f20ffc4a703fd030677b80c0889f1adc43d4443809a14720d3c245034d10f626d845a81b711e406d4225894208921d2c69d0749022604484fe886f1adc52244258d7e1aec54244118d7e1aec54a440d9cda43e416b440589fa21221fdc01110810fde208848b08190fae71384330fd90f7e3ba85fb0d510f0e32d8790877b0f0c1de83dd99c211b46b743c39aaa0ef62f08168875f12bc0f8821b07ed0ea6257849c871b015c86984230f7d0d7e1af838d0b9e32145ed80b518b50e365ee8c87016a31721afc7650ba6176c64480b518c10d36164909480df01bc03d434987b62efa199c6bb0d7e29c40158a6e8297215c0a5429397422ea405f8b9682330ccc08c82928677) (ReplayFast.packedGroup 6 0xf1a044cff31b9e3f9a020c6270082156421482c920961a5c84a86611f8e0822040c313209901962568fbe808315640158429008201940408fc70c2e0f0c120809f01120b5c08581190fc6063c15780c50b3a1d0418d81ce821710a430b80f50596058a044c0410486042c03284290102122c7e380410786090404f835d057e193c30b855900560c442d8808918a1042e032842901023f1c02083c30482027c12181df06220d04282810b19d233c40628c14821710a4015804100ca02047e382bf09160f0c1208243062216c42a0835d0c9e185c0858089840a1d0425e831b0d6a1f3c36b8089016e03141fb410b8852122c1cb842906223f1c1e182410982027c24a86170ce6172c191813d042e030c6138df105960de43d0870b08b208d425a8bfc818709b407a4089811219342ce83170275020602080650102216c121855908521cfc2a48ff3018502062ac842909121a5c08581611fe602048888777001902060158223085202041f7824306220594031855102d203140b5cc5903d231020b2c565072e11b40b441618852097a085c55908520b5c7f3819f0a9101960208559085204dc0328fc70c2e042c24485bf0411042e42d81650e7d019609b85590852130403283770f160e9c7088243051d0196214870d0ab21a5c244847d06d6042c16b80650a02020612181de80cb10a403286171f8e00ac19180810c96090c03984db03be087413481b90b59042e21484890ab2185c7e385070a9a44440b582430ac9020631b827504de3912020c559005610a402084890102141c085817f02c23f1c30b80e30c96091485c8f7b0bed0b6683f80c282cb12cc06141618ab210a43fe8310821712242838429006e030e70884c0810302042ac8429074e030c296816481b330ec6288c1f181a316427b80188187156421480810e8a1f9a020c0810ab210a4061865f0fce1d14061865f0ab210a402084cb0a0619ba020c0c31f8e10a430b85590cbe1f9c114802b0a9a0d6c0bf816b00820ddc12280d9031d030e2ac842910b61cfc7e386170a9a042c1ad40b3972e030c5f04081885213042ac8697085212b425787ef0a621f9c2c885590d2e10a425684af0fde0ddc29887e7209612540408229090a06541cb8db50c2600ac12280d9189200ac11480d90b9602cc2b98beb018e02ac20b88cd0f9226aa06cc7a30c9a1674044813a81671e8c059816101b2073e326813b8d76187a06ccc311836304c61585170dbd02ce0448c53016630ec628845b183d02ce6058c0f18120f1428b86df180d022632682b70e81020621485590fde412c34b8377090a01740ca83970a6208246da802b0ce6172c8558e4f016604ec1228f8f0102036412e8637065e173428f839d0ace045c16c8ce3199630340e780888b9b32e41bc87a10eaa1c2c2e68bf10f7a323a2e6cdf120d50cbe1978cf106f237c42768ecc8a3f0e7408b8ce519b230346708e07199d0e7669883790f421d5461787bd1a3d063e5fe818f17290cce35f864c864f00dc78f42518a3e3122105c6db1e323a1409641639f8e39e482541358832031e0638135148a1adc2e68a46826b082c0638513005628cc20e8627147e04d40b1878e826b039c0158a47026a3cf430989c90596412a0b1c41d0c4e28fc0158a47060a023c19385730f921a9430989c90912412c0b1839d055e27fc1288394864f104c3eb40c78a260c9c01580c70c690c9e2e68382818f082c17b83170a26104c38686270666088c7ae863f01ce40dc38086ff0dea1d2435d8413142e0adc7e183270f1e08a40638833023a0e743bf43338c7e12ec17b9037044a0cca105c5130c82246410588f08c831aec47844fd89fa36c231fc6bb151518d620e83328c5b18fc07091008a27144c2e6c41303f5144e3828513082e196420f85138522106c35c8a70817b02f40f140198a2614f46fb80188a470c2429186c5096905e621780e7060e12940bc45bd8d72291a291c5bd04ba03a42e641ad97a21a1c5e240ed85ae108c36d80ed07f606b21ddc24704660e2a0d6c6db025a37242988e270c8e00fc6e081d3059a06b2076c3190c5a10cc2568eb301da19040778423084e1fcc22f812d06da1eec24e436d87720eec028836d0041130e20c838288bb330c2f08c9a86f70dec31a443784a61e746828be28823099442942678ca2195a11bc4b5061208dc13344058cf210121c0c06f17a50dee1bd8381070e328a1bdccaf06f632a21cfc5970ed60c2c22e4383882210dc523416d8986357208ac06f17b101566ae811517b2068c1d18191033a346c6a68d0719ee015429183830e12171c370816d190607e43f443839dae3e6c62c81c520c904566ae837f070635346b2839f080a3164660811519ce04dc05a8c828c47188c75647918866440a3c7c94f0d7625da3c2c4ad0fb51e0683487e28cef1aec35f86768eff03f415f477d8b763b9486b47398d8225420d8c1ab03620b240304201973a08045ea45ed8bbe17642f68dc30e711d962ec87388ebf101c4d647399ab21ce46a446dd89521b722d2c28f06ad0ac635e8a4483b316a42d281d9056118d631a8cb28eaf08cc123859884c30984692438b8716345236cccdb19b20df4670468583160a9231accab06fa329228fcc3b070e31421c4c68505b6213a12bc1c904ad056e20c83890c6a0e540ad82a780ea))) (q (ReplayFast.packedGroup 6 0x15c28e805b008a33cc6aa8d4519c2340c09f84f7005e119c38a87190eaa1c2c7cd8153038a09742e18441068a0f0483281010a3601dc001404d872a04b42cc819f032a062c130827504e637ac09b84b30a3a0a2c0268ca706fa32b2026c1b51a7233b467f8ed50a2e01347ee41b586fa14541b18ceb19fa06d472d4275825a35546798d451972340c76a81170e1233842e38deb1c3e0a2c259427384e60df4390427399b2045c653426f8d7a1b044e880e511f109b61378291011e09b2137c6bd04bf1b043da425784ae097a136c60f11ed08be14f8245045d097e61f8c43070e30da12bcc4b06fa30e210bc39503970a64009416782ce072c317416782ce33a2108c59707e1080655d8bc905322a448408a9308a644520fac30514b107c65ec837f1ab9074628183d482b71a7c14940e382b6004a069c42501a6010422a40d383a2115406980c50729034e037846901a62f3420c801281a7156c07184ad01a6031a071c3350d9a0aac1ba80e30f1a1a420e8c03908a9073615d8b4e8387118c47b41ad883e023c81d902c834f14a42b0415d8bf6186c30c88dc8027055c00986730705055e01c81fa802700e40098041018a031c7e38354818b010401c86171f8e0d4c09a80c503be055c1048e8b1e02132407181d082af00e438883731dca1e02062c04100720312069c0390e1a01040698461074639e42d2819f0d31031e0208039081a03162ad86cc8027291435d8a951e2e25d418b8039046a245c046858313d236c480a857314de031c04f8013184a090c4d7404f807210aa01ed0f9195a0dfc6534039885201bc2138429007217d42f9803d0fd6067c0c58243048a1fa40ab815d009e3ab46d880c504de146a062ce8b1cda1cf47aa404f82ae10a421387eb009e3a2c7368f010dd6017426a84c90e7a411414b864312221be406287b7185d013e21484270fd6013a0aec545042e00dc1ca8deb00ea0d5c09e800f0a0e0cc417182db05ce0c841a78fa30755055e21484270fd600ac34b86991e020c9c027c4270852146c32686bb018100f6213803d009e046632686bf0d76070c060c25f0b3a0234489404f848a00e201ec039084e16445ca4039884e10a40d6804f179200f47b385f117aa0e040608f1702ae069c5ca81cd007207c42038b9d026e41fc0ae811883e3156c1c141cd87e642745ea8bc91782383c1b2853f173a080420389b1132d069e04383cb03e237345e341578ab61092060c429009e00f42f88381084e2f0404f8b950c9a073435f86bb0386097a01ec04f035a2f245e084270852172c0968bd11b9a14545dc84ed007a027c5ca864d1de61c2c3d086bf0a7900f60968dcd17722f245e885150b963c5c0608157213a0fcc01e827322160d946c08507042244045eb9115175610441ca415781822f446e68bb909da2f0455d8b9503e23bcc3d7870b000e1e847a7853d08a61a045eb404f835a013c21484270fd612fc0ab8dcd033a00d428d85991d06095a0abc429084e1fac0fa81a71e2e07c42f485f11ee2162428d81570d6e09b402d8075000e3d3c3da8271831a1a5c41583a484db1664136851a83eb10a421381f503e217a42f88f710a3616641928261031a09b61c487e904af02dc28e41f59b9a06640ce8599064a0982027c429084e1fac0d6804f033a37340cc851b0b320984192864c809f06b4213842903ea095c2f4804f0c9a1fac0e486bb04bf16744b74257835a07d421484270fd6172c12f85f1032206941d1855b04ae07243a8859d18aa307c6178535090d097e21484270fd617e47b8851b0b321c8c32641f58852109c3f584bf04be07d407e81371bd600dc137851b0be209b4613426f884e09ba136c02b0fd61dd46d882710b2a09b40e48c6b126909b612b81c918d622cc36e892a84bf00ac21385e9009e167412b41f58852109c3f5825f072a09b42f88f7103e909b601585f90eea3ab46d88271034a169c2a183aa84bf00ac214873d08fe10e412f85f909f20f7a12fc429084e085c3f585f103eb09bc28d41ad897e109c2148dc1035a1fac1b98e8b1cda085c78086eb0736134c00380350bf20efc12f849d08ee09d416d82e503ea09b213ac4291cda109c37580071d16134c1df87eb006a0dcc1cd85f904be127423b8f01042e370409e87e9071209b61368f6c84df0ccc0e1426d8056109c2e580d90666314433d8c5881b3244406c8c1484bf109c34d82e105da07d47b641ad8852370421381ad1b9a0cdc0d541ad897e109c21481ad1ece17c46e58ee51dba43e4294800f027a411417282e704be11d41df84db0ab619aa12fc1d7090215c421c871a835b10a41c58dc1084e172c5de8bd1178e13ac12f81ad026e1d0c5db8bd90cf600620d6cbd1177a145c2e58b9d208a378c2e3879f0a7a19cc0d68681059a09e45eb425f89ae0dc45ce83f3016e2e52120c04500b233643588cdb1c5e338210bc73d066908261aa82d6840b37045d88bd517722ef45e88bb717b213b40f4c5d30031073e0e7864a83bf13541e683c2839f370427284c90a0237241c080670b862edc5ea85230b9e2eb45d78019173d06e677283c306dd03b6219845f01d905ee1b380e502f505a640a857910a105967b68f7b0cd1058e2008c7282c30ff42038c74827724745268a9b12f629dc33f89b282172ffc3408c04816702cc63340c589d2) (q (ReplayFast.packedGroup 6 0x7ec069841d011e1d2c48f86bb09e1019e00280f70412001475840478e6e001601c842b03be0b2c07b8005033e1cf47808e8b00ba0e6c72c86910992192c2d18047046e1b22023cc95096a1b04184404380ba39641cd873d007210ac25783c108ee04dc24e865307b208cc2e88ce90612326c64b8bf500863262002c039085612bc0ef82cb01ee0abc00280fd08f61f040338477026e04e408486131c8e372426481590e7601bc0a6804707b22aec24e404780de2f64023806f007210ac2578dc1082612741a483b107ae0db41af86db077608ac0709099023a08a437881470f961dc44ce831d1485053603780671b92391c01c842b027203f46e0870f044e36f40a6822905da0d0c134834906a20d7c36d822b01c2047437981470dfe23dc0f2895482b300e421584af1b82077c16581670c96089c34d82df0d5e1272002c1590a1e389c0b384d1000a391c0378bd90d662f520b3cdc1007203dc2e281670776091c10d81aa82cf03dc34880390856077c16586730b4601bc0e74159807210ac25781df01ee1a2c32f87431b92059c09e8011000a0f5c1ec836d064614340ac83ba82cf11d40b1c2e702790586069853300f301e4360816c82b710ac10440f782c206842ad82cb034a1a3407b8617057e07ec09b80f50a46056a07bc68f034a066c27c855b0342153c34e806f02c6059c07b804e82db1ae452740f78d1e0c642ad82cb034a03dc07a83091755059e3c48405097e44046ef844507ae0ebc35483810bbe059c7b2416383422f020b0c68d0d1e0694165819b0592156c1ca90f902c2153c0d0806f02c6144c2158bcc82c712bc2608bc10bbe17b41f2838082c308ac037822117ae2ee425982650c8e2eaa07bc1a1034a172c07b81610f521d9429481b90d96168411941618bbe0e0207bc68d0b763b943888481000a1df416580f680e3172c1c5812d0bc2177c2ec806f07023ea45ee402180e601c4010415381c20c0a0a2c6bb0d7e2a6a0a0c07d1d1104fe2e28da5063e06fa08bc79108fd045616280f4821b1adc09d41018026040469181611a5d04061ff81631a4d03ee17b81f4815b004c5214077839a287c1618a0480bf07ec0f7405588421064548404980ee012402a82c305761af4502404980aa07bc341867d0ce60abc35e82c30572294425d876b071e292c3158a510092017c47b409d868e20e202ac6870d0601540ab8673055e19b416182c10d6e274c04e82530a86157410b806f06423c9421b8bcb1cb2161204ec0391ac235b400986051cba3c542988d6b07fa355202ac6870cfa0274341867300aa13a405684fc80bf03f402f409d85820aec161867d0d0e0abc2a386b713a6040404e40ad8a9635ba04ec09d0642375204ec2170f3a357202ac2c105860abc02a9015096e403c4e688d105ba0b6c40684bb054a03f40bb805f139618ec0a283b90422072c5d88d5c80ab35bc2ae81150f36157402a40778d6e1af415d82c30d0e19cc03b84e914122814258814f202a1dac27e8db100720e7c3ec89fd0a96107469f40778d7a0b04161867d0d0e01dc11581ef0d3612c46d8830b013a199c07d856b1fb50276103899d1b6235bc3d485b51ae901de35b82c1058600e403b81fb13a501de01c86170d061a1c33980770cce13f4056809d08a235b421290450df61d8c1e440778cfa1a1c03b81018aba35ba03bc0390cfa1a1c33982af1ade152c03b84fd00de130c5e7409d80720272056c0390aba027624884c080ef06440ce848d1d0a0aa2024c32100923af202fc4731071016e21e83e280133a4400e84ad02fe00e4096805b00120f5c215405b82fe00e434882a2805f1a6c222875b1d5a0f5c004402782fe12fc0968e9108fa111421c80270d2e00bc756850707bd00be0138697025a05fc7488445070211f421d84390536438c017876d0d2e00e46e9805a805f37f41424027825a05fc23e84991caa12fc01c802f0546009c348405b80b632e46798d6d04ca207202dc5db00be0c2465f402f825a05fc7488445070221fc24184bf0072092c6d88137005e176c184804d80de2eaa017cc5117a202d463f402785961312004cde70a0e12742298008803b2dbc55d838516b100661ca8003804e1cd43668003025a009c01c801d0a160064017842a803304b436c811704c206341148673059600643458465008b12d411d830880331b640b683dd0722180c1de84eb003100ce1c6829f07d2196c09e402f825a1b34019829f005e146a019c0390b460a8a017c6cd000600e4022401d825a08a401c802f0066007414f851b008b1cac3714033825a1fac136851a805f04b433982c904c21a5c08b86d904820a84404401d802a0c8425f80390b46148c2328ea7092e10d401787e9012a04f40868059006200d4290801d21460a742c7864504e242ba017c58700161efc3229006804f04b43668e5920d20fec01c876b09ea0a8a001c6cd0b3204b41ca804d032a04b472c805b1d0a067c130802f004e000c1f6886b06fa33fa013ccdb06fa3362001c5c70f3e04b40cf82611d0a00bc72c800f006600e400184dd013a198c27380270a2a1a1c71c4027825a396402d8d3908b633fa001c719025a396402b851d00b6011403b80271a7233fc01481410202000a013c0770e2e1b9438a870b06fa0a6467584ed004e37b40e280ad03f21d5a017c12d1cb2) (ReplayFast.packedGroup 6 0x13343328059048a090c2d682630089016601c80010e1a120400f860d0cca130424a848b06d6053c228855d004e20cc0c681bf1ef60c8c09e8d8d03b6018404d401f80ba000401c848b00260dac228814f0c4e1574013805100b220cc0d78e291192034c2078047003e0ecc073879280b3009c000803909160dac38684810cd6017402884c108a2053c313855d0452091412185c90bc601140c980a5215641fc0b688c901e60b5c3a2828500d6016202ec0390002122c1b584510e1a12040a7855d004e136c265819b0cd608a412282430bc6029416c82d70e8a01ac0c580a100b3034c20782f90935000601c81fb098212b4000804680af015c02c813c808f009c01c8677029a2932008c24502310006000801100723ac407140019f8e00042a584410072004c3888e8b1dca0a2420c906907e6158c0d08564802300042208fc71bbd00062208027008e0c540008eed01fe151401b8deb06b201d474184c909960044268813d0b920c8487282cd09d20402000c0130882011c18a8039083232c401c81fb0002039c07484ff00ba011c3f5801308321104013803921ba38a4745867104ae034c2c080c081d33c5c0e7405d8002039c07480470fd6004c20c8441062a009c01c805d048a3c5c0cb882502ba048c6a1405d888200e400980010832011c3f58315088e052c1c781ca800311040238027007208bc1fa85970b360754745805d1e02370473690dd00ea00d42348441008e0c5403580270072103c09a81cf1f9a33c465a8c91196e000414641d58072011c11783f50b2e110418a837b039f009c0e6c0e7081d072e01380c112221b0c3264135804e04d42cb84c2808f00e402341c98b9617b20e1c48f00b502262568088827f368c09f40c9804e03220dfc0390fcd06e62568508836b004c7c841b1875e0562080c039020106be01c85528357108c40041a9807215220d3c4ad1d6500960138024833700e42ea419989623dfa0c9c039207d063601c85fe8313004c5434183802625ca0bfc013122905ee0098a9282ef12c413e41758c0e115a0b6c4ad1b9d009e7e3802682cf14040ec4159895e0fe2094cd3908ca150c094414d8d6e293a013c0390c2e009a08bd10106320d2c1c98647022d051e24c80690d39042e15189250b463d4c4c140f780720e640d340f1800a201206ed0810c620372015c8ef05fa28d406980f1072a0274309802b1d5903c6477861101e228ec258802b1d5a1dd430982dd0ff627f4164901a81e323bc17e82c101a603c451a828d00de053c35e829081e300ac47780e501a612c413e894d03ca1c0437a82c10d5a1af43138290805700ac0ab80d28057034c06e86130d4e15bc47782fd005607ec7b78291082628d43089073013a1fec37e839513fa1dc48228111014a395c519835d0b660fda06ec15711de0e3c4e380e51e420c344a681e50e061ec438f86fd0f96193417885731016075416a880b052215cc5198513097a16cc2f286b50d7a14e432786911475036e185869b08f23f6a063c4b50215031628c844d0c0208aa05bc1af11c101060028698804f01040628027018d02be2d783c701ea00e40bd8c9d1f8e007a026c911003e3122023cfc70411011601c85f6804f00146ef84710d31007e20b8424801300e470a85e70351001607b8005001205fc366801f0592185c01b83591b0e218200fc0f7000a00240bf86cd006e0a9a00ec0af06d209a400f4009808a011c00280f7055e002400e812d097e0c8c09e804f07ca0f5c24e804d210200bc06d8026809b00e4026805b89c61b040e1404d825a0f942f783d7003a00e40378bd10bb603ec1468079177e019c1ca4009800a03dc022812d09be007402382cb0592013c1f2804d00b6002416f82db07ca0f5c16482cb00721a2c756830f075e051c5df81831d5e087a004c12d009e0f941eb84df0d22141c05b85a300120eba05bce0d061e182c0d880f080b70b7c165800501ee083c11f8213061e3b8484286231d5a1d74028404d803a013c09683d700b60834026405b81ba0ea2026c12d09be007401c804d03da06ac0d88219042a0bbc06e805b07ca11147b785aa80b707242e88025026e11fa026cf931b3a3832022c047031a067c07b800505960b2401c8323008a04f410e81751d0a37ac0db80370b3208dc39a404581623a0c72c80370e6a00642cc820b0089011e02387e9000a03dc096801d009e0134165805a809b03dc00280470072013c83f812d016e0f946c38ead0596148c02640b7809e001407b812d07ae0f9400e8bbf072a01bc033c5ef025a00e43398bd10bb60802023c0f7000a011c096804f07ce40940c48193029a01bc0334047808e067c0c6814d18d5011e01c80f7008e06640cf80b71ee2013c1f38147039208cc4998d150bb6345a05bc2cb000a03dc00c85990a3a1d5c10580b70a361efc83480590e6a120c2cf8522808f011c0a6c0390b89051e1f287f0808f001407b804680cf19cc5ce8bd1177a2f545dc85110886174c27687a6808f00e4215812d00720f941f3806f06be2e745ea875f1791001607b8005008e1e745d88e6d1c823c4c339806f178e2f445de8bd5176e2f6427581e8808f001402384d701ee19cc2a2806707ce3904789806f040a064c8124067809e011e75880f7041239b4002c0f7000a011c03385450e7a01743df873104a2)))) (q (q (ReplayFast.packedGroup 6 0x51402e802705ee04aa0a2c1770ae6042412f8147024704ac12a82f70ede19d43838306821305140da40d18d82009a066c0e9017a244406883070e061bfc3748749019a0294085904501020422085ca4500ba28ec417895681030bdc04040d19512018c53b882f12f5026609188f880ab0154360809880ab114402a85a3017a23e44ab806f0602023429280e1038e0cea04cc45100aa168c05e805d008e01bc17a809901a2023401f409980ba114437386e90dfe1d34040809903a6018c08584a5007d051e3608a3a828b1b0415841238d8200fa089c07901a6037c08981230fd630ea0a1c9d30d72016209fc1f11a9904ee03086b91341022636086bb011102d635d80b4821b3c8c304861481e703cc0864135809e185a098c55f069904ae7d58f0304a9046e11d8235004904661d081f6822b11f40a3844b07721272000c00102cd042e000810a818b000406240b7800202da089c00102c10436000815a8213000439740ed800203b203cc00100f103ee00080fa80ab000402a4077800201da083c001027d017e000805e8203000439340f38002117a074c0010a25038e00085fc81bf00040e140d980020ae206ac0010309032600087ba818f000418440c1800205f205fc001089d02f600086e28173000415140b5800208c2059c00110e502be00085dc815300046e1405b8002016a053c0010255028e0008da28143000442a40998002287a045c0010b5102260008a20810b0004502407f8002292a03ec0011235018e0008a9680c300044ce405d8002295a02cc001045501360008954808f00044c14045800223da01fc001124900e600085c4804f00041484023800226da010c00114b1007e0538143049e029c054833d0262022c1e74015811a1b044ab4013800215b42e040118866389c821847e8013000411982470b750006000855d0072004400a8243106606340d4802309fa0c8c09b82d30026114426081090012027c24984150041004e01f80150002090c0098023072a12e4008832305a6007c0fe8137035213f407e8627004e00e405c840f009202247e680630c6500fe000801504860044013802306460b4c0d484fd0c4e03f4157840f008e3f34890402380220054121801f026e009c01c84e9059a008c7e3809f0171008e013801f059a13a400080130c4e3c5c057401f802a0004121855d031a004401c81370222041c5d9816f037a00841d6401582ae013400a8087002204dc07e80010c4e009c01c840f011e011c06980e70cba007c7e681e300d602d4059401582ae013411180010c4e009c207804702f20ce40088015009a000401f865d03fa12bc01c855d01be04e401184cd09aa136c85c82591b7206fc3e18151074a067c3424023802200540268001007e19740fe8107095e055c01386271c76157421f8059031a1f0c022822900ba12742b9859305c2008c3218287019207cc35d87b280b3004400a804d000200fc32e81fd020e055c013840f1f9a12bc3138e3b01fa157401c816f1eb606ac0a885c900fe026403590dd07c217ac38981e300ba0b84011849f028a0a1c25a8aee807f00e400880010aba037c02680150272027c84e8245035e044c419818d00fa07ac36883b6802b3f1c00a401f80220004313855d0072210c41080d501463e3c01f8115108a054200ac0110002189c2ae8039002a210c06a8f8f05ad00560ab804d04460004313801f0c260054013840f1f9a027402c4015804e00043138157003e43740268e5d0b5e004409b8039048a00540318bef189e02fc614401f82ae007c1228197004e103c03080e717f9018601380010c4e15740a280c71499007e0ab801101fa00043138027003e103c7e6912100b305140868a4e803f055c02682230002189c0138039009204ec060801f00b207345fd401f82ae013411180010c4e009c09d8325003d01660ab804d0446004407e80010c4e009c09d80c10bae009c05e840e809b004409b81570002189c013803908a2130482281090926004c030824500b2027c06c866b009a067c7c78021032a02140e082e90b9216bc27480a1186a414c616404d807200040138011026e1304228815700c2016482280d90cd6091404f80130c4e157416b90e304b6013206cc0010aba00e4264836b05a21e2c708406180720004260855d106601841b581be8183046404f80270072267c4ab8a4d11f20cec51d822d036612940bc8bfb078a14aa050c0010c4e157401389110dee092204dc321027902263128a4c80c70e5401382670d761e1a02cc243048a00042ae8f7b00b10176175877880b342e4022401f804e034c20782950e061ba406684bb0449004600f80010aba009c01c85cb08a207ec111805900ba19b403182450486004404f816b1b6a022416b8745032a1c7406c408980720004228809f03f6189c2ae80270672438c12d813b02d23162031c001003e016401c84c10aba018a02ec0590072130400f80010aba0174031c833031a01840e8852d1fcd0186000855d00720e9c3c5816c80bb016401c801f03f60004228855d004e0914008809f064204f402e804502ca046a02ec03903f6088c0138f1500c605aa02cc03903f60004228855d099a135426d8059048a090c2d685c90089016626a80390982000400f855d011220ca00fc0010aba009c01c8451029e1c34240805d003e) (q (ReplayFast.packedGroup 6 0x1c22080f1095e13041e083e907ca159c2d080090d2a05d4005819103460674094805b05321e3c0468c1518762ff40af8c2e80171144002869500de0782004c4af09820f941f4800108a211a4003806f088203c41e0868908ca002c00484fb17922e545e384f306c20d8c01480d5068a0a2c0b887531d2a2ef2005c007000211a42288e5901aa0c8402b400788a2001425784c1210a001c31890810b16010434a83d90a4e0e92003c4af0b460004234845101e213040178019000e06440d1854f03ba0a7c16d82df00ae01d4005813d20fe087c7cc801302b1002e000846908a203c425784c1005e0064003854f03ba0b7c16d82dd034606448428005026e142c152810721a20ab2003c4511e660014003806f0039001e799800108d2114407884af098200bc00c80f5096a00f45d54001800e0004228800b0b46007c1ca873b1e6603d425a803500de2eac00b800f0bbe17642f08054806b04040378bab053e2ff200fc00b0002168c0038451072a1cec799801f04760c9411a80b300b213fc252806f03cd007e003800108a2001400583950e763ccc037800f002e007636080f500b2031c15e8ba2802f114400290850b461cec0d1829f00821ee434b80ff0cbe112c25183b902b1003e00383950002114400585a3000a3ccc39d80f503f61a6c86c87e5053e04646f58035001e010c2cc400fa10a12c41b9854f218e040c08a4001800e0e540058f33001e000439d86c101ea027c01380c70b3a2ff2000c007072a002c0fd804f076a0dac34d84b102ee163400b8f3303323d0422584831e4604c43678139021a04dc087800102821e940399024801f001c0058f33001e016401380ad003a01340bb8573008a0bf4095401d801e001c1ca800b0d421b1c3e880451e66016417d802701221cec03f84a1015a0ecc25e80a103f6013c0938f0702561bf42bf86ed085a10c400e85b7003d003e003800b072a1cec79980370ae6173c0bb864d01c600ac2bd894f09fe1ce425e800f0766049c78384a5085a3aa201bc007072a002c0fd804f006e16c406080390e7602bc2e985d908263ccc34d84b1013e19342d986b3139228cc47882c7094203ac0d6870300d61da42af83d307a2317c1d8833908ea04b201cc3b502e614da01bc395001e10e421d8037000e0e5400581fb009e0ed41b58f330e7605dc2c685550cbe120c3cc8f2302221b3c09c84b5021a000401c845c806f001c00581fb072a1cec79980f5096a027c3268c031802028c725400f800e002c0fd804f072a1cec007801d003f0ed4799869b0962127407a84b5013e16740098c02803b0dac034400f9e6600ac4e3400b800e0e54005801d0b7a106c02d800f01a6037c1d9801f006e10cc26c8071025609541828767141216cc03040718866034c25483b30836173c2bb8a0900c21bf4097813301c20c0c0a140618f961dc4204403780b6034c25483b301be049c20d8079052a1bf438187cb0ee21da409881ff1fc628242e784bd101e102200fc00f003a013c09a83530225003e1ca800b00b6114400f800f0bbe17642f080370e7a0c5403c80e700ab32f465d8f99197100de003800b003e003c2ef822908a2001425784c110ca0e041f280a903921b2c038401f88a201bc005801d0b7a00e4041813a801f001c228806f095e13041ca800b003a16f402d841b0d72003c6c989591f9a023429280e101ce0c0c11c400f801600742de841b0d721144037805b13a60bfc0728525011a256400780f5047e3252007c00708a2001425783950866100c007401d8d82002a007c78307d61a5a005c00b000e0e540078451000a016c07d801d057a0adc02c86490111007602d806f003a1cf41468078803b01bc5e2400f800e0e54005801101d2034c007801d00b6023c254900d0e061ba4065806f0abe12f429d401d814a4114297805b011203f404784a9201a0adc38187010dfe1da437a8749079e020419c80bb023a038407386db00f1003e005805b072a02d406980e9201a1c9437f80a50e9241140408088801702b401084bd0016034c0078061018209dc00e8772801f002c0748007072a02b40fc800e803b1bfc6c5805a801f008406984a7076612f4050805b01be049c07d8055012604ac37e87030aea15f435187cb0ee21bb43b4842d079e3d7419c808506361fec20481430b721e1403c84310ec2131c394801f047a1d3a005c007072a008405684af08a2001403784190116002c02d810100aa1954381870104521ba437a80cb014a14bc07e810f001e1c3c03c843309c20452005c08b000e0e540568451083201bc002802100b603ec02a87030e021ba437a8095014a04dc058801d019e021c4408097006e08a439e90072032002c03c857300b20acc0424095804212ac1919045012a14bc042832901fa003c03c843301de06e43ff8058810f06dc00284af019e032c1148087107a09ec43290c7022a168424b84330361022e228806f015a00e40308083818202ac64087e917a9015683b8fcb18de050c0a9807880231aec0bd400f80de039c08f400781720e5402a8099019a1dac30b804f022e051c0a586290c7612c434d8433093a15a40418f4f0116005c8228007001e004430481390f49052e0bb86c10215051e084805d004e016417b808f062e04ac2c1857302ee02f2066c1090132015406681770ae6) (ReplayFast.packedGroup 5 0x104c002805d007e0c5c17b800100c61dac0a380590b46108c07280bd008e01bc04685248003001402e803f05ee000404e86131e420e3c18680d9017a205a004c42300dd001e2b9812a800b001c0058009000a003400780dd0055003e00280090016001c006800108d2003c0088025008a0c0400d812b065a01fa008c005000200240058007001e027c3268f330b66004484080a701523152008c4b50501003e1d98f331e463c9c30984b501ea19d42508af900a5003679988d100b2271c047882f126e3c9c0bb85730245001e0048f33001627240028a33000e1304027800111e203e437e87010e661dec31089ff0592402c3098631107228fa005c00b00123ccc00086c100b200347918f270c26012c0c4400d801a1b04005818301220004234811b00123ccc02c83170b0605fa006c00501a1002e00280d10d820024799805905e6001400384c1009e0004234800b013e046c0068631210215cc09583170d261d1c399900b0c420b2405b400d8b3a03d40638bfc80170024799805905e600047918f2702ee184c2b9804b025601f2004c00b0d760022005c009000a034c00783b3000212e423486c1062e016c093808f0952403437e87030ee220ec3768769217601e421683cf00460ce488c81a70c2601643fd8583011200ec08d400980b60014069800f0766000425c80e908d2049c04784a9001601e400483051dc6024c09586fd0e0615dc35187710dda1da401290bb085a0f3c09d8339034e050c3fd803b010900260058079000a034c0078001097203a401085b3105e256400486fd0f961dc480e90bb141200ec09d40098952023c099902d13a6038431c806508ca10b419c80088017001406984a9024e0004007829510761bf2004c3b30c79001e00384b1095a01e402d800501d2039c25f8cb0800f001425880d300b6023c25680e9099e12fc624400580120014003800108d21144078805b00f2002c03780e705320032004c00108a2001c002807900120a6423480f100b601bc073800d97920c546564005800e0004234845101e212bc260806f000a010400c863907ae0f941a884c500ce37ac7418162800b153c25784c1000a0ee41ec83db07ae00343fb400588a2155c34e8539000201bc25784c10826127421680050c9e004414c84b900f611242374011800e003e004800b8d820042004ca470d7202b2002c4af08a200142ab869d093a00240008469000e01bc22080f109820f0434a8639098a05d4434800b17922f145e3813f17560e041b1802d09de0d143a987590b8e1b4c7048ed5177a061c5dc400b834606740188deb0065002622880050aae10d4028800108d2))) (q (ReplayFast.packedGroup 4 0x1274240847f06d60caa005c00500021dec3968003000e01fc0738009038a036402c812502420bf486a8203056a18740c0806d049a09ac08286ef1f35002600280010d3612c40018049000e01fc080804d094a039c1838301051a1c04890806b00de1dec07e80c5085a10bc24e839503ae11fc22884c106d603dc04f832b0e3a063c16d82df0185000e00086bf00060024027805f0001000e004806f001600140008395019201bc25680ad053213040068049000500360008395015a0a645e48f132185000e0008e6d1a4a06940018d5507ae114c06b400b800a0324256873d0866127400580ed015a0f5c20c8bcc8017001421980f2801300142288027015a03a4254808f0766003400486fd0e061dc43b483cf06720c64309800f010a1fec0058058801f04448228f19014a0d7425e840a801b00140008451004e02b41d984a901d2049c1ca84b9001a036402c80f9059e0cfc37e808501fa1dc404d80a5081611ac376400d800a002e3b580b88013362c07c902d004218b402c40078d7e0002002c6730003001405c800503f6000400580090d820cec003830112ae168c0a24007801600042098005000e0422005c005013100263b580050002104c08486c113a209bc17e8007800e02f400a810b00121492003c0050b4605dc0038a3a8003) (q (ReplayFast.packedGroup 2 0xc03f800b0e02003614a85a3004d002e0028007000601fc0738009094a1dec36a800b001e0e5400880770d5a048407e800c80230554186832104a6044440c80db03760522007c28304fe0212006c009000e000c03f80e7094a0c3400686130d56365c2b98027011e048c056400d8ef61a6c258844d085a) (ReplayFast.packedGroup 1 0x2001c00186bd0089000e00086bd000e001400180bf0041000e0018009000e01fc00586f30dfe0032005c0070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22415 : (runProg 6 (evenMask 217) (s22415,get4 s22415 0) p22415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h63 h64 h72 h76 h78 h80 h84 h96 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R (R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80) u96 96)
  have u112 := (R (R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80) u96 96)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u79 Z2412 79) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s22415 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4334,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1158,(R Z5656 u96 96),Z1158,Z1158⟩,⟨Z1987,Z6912,Z1987,Z1987⟩,(R Z2892 u128 128)⟩,⟨⟨(R u65 Z232 65),Z4607,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,Z5811,Z1355,Z1355⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7154 u44 44) u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u12 Z516 12),(R Z5151 u78 78),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1508 29),Z6252,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),Z7601,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3454⟩,⟨⟨(R u84 Z1016 84),Z5497,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1824,Z6680,Z1824,Z1824⟩,Z2754,Z3718⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4442,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1197,Z5703,Z1197,Z1197⟩,⟨(R u8 Z2049 8),Z6966,(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z2968⟩,⟨⟨(R Z298 u78 78),Z4709,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1406,Z5860,Z1406,Z1406⟩,⟨(R u45 Z2334 45),Z7245,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3158⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z5179 u78 78),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6432,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2590 49),Z7692,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3533⟩,⟨⟨(R u84 Z1033 84),(R Z5540 u96 96),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1857,Z6752,Z1857,Z1857⟩,Z2779,Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4515 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1231,(R (R Z5726 u96 96) u103 103),Z1231,Z1231⟩,⟨Z2136,(R (R Z7002 u44 44) u108 108),Z2136,Z2136⟩,Z2992⟩,⟨⟨(R u8 Z365 8),(R Z5096 u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u12 Z1429 12),Z6016,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),(R (R Z7276 u44 44) u108 108),(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128)⟩,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5441,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,(R (R Z6508 u44 44) u108 108),Z1735,Z1735⟩,⟨(R Z2652 u20 20),Z7743,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3595⟩,⟨⟨(R u93 Z1088 93),Z5594,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,(R (R Z6822 u44 44) u108 108),Z1924,Z1924⟩,(R (R Z2834 u103 103) u127 127),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4547 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,(R Z5761 u103 103),Z1321,Z1321⟩,⟨(R Z2184 u108 108),Z7027,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3034⟩,⟨⟨Z459,(R (R Z5127 u78 78) u96 96),Z459,Z459⟩,⟨(R u93 Z1488 93),Z6132,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2519 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3363⟩,⟨⟨Z926,Z5470,Z926,Z926⟩,⟨Z1773,Z6592,Z1773,Z1773⟩,⟨Z2675,(R (R Z7797 u44 44) u108 108),Z2675,Z2675⟩,Z3652⟩,⟨⟨Z1134,Z5619,Z1134,Z1134⟩,⟨Z1960,Z6884,Z1960,Z1960⟩,(R u64 Z2858 64),(R Z4151 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4356,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1169,(R Z5661 u96 96),Z1169,Z1169⟩,⟨Z1998,Z6919,Z1998,Z1998⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z249 8),Z4615,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1359,(R Z5820 u103 103),Z1359,Z1359⟩,⟨(R u45 Z2299 45),Z7163,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3080⟩,⟨⟨(R u79 Z551 79),(R (R Z5157 u78 78) u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1531 93),(R (R Z6268 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),Z7635,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3488⟩,⟨⟨(R u84 Z1020 84),Z5517,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1831,Z6713,Z1831,Z1831⟩,Z2764,Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4458,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1201,(R Z5710 u96 96),Z1201,Z1201⟩,⟨(R u112 Z2073 112),Z6980,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2978⟩,⟨⟨(R u8 Z307 8),Z4714,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1410,Z5890,Z1410,Z1410⟩,⟨(R u45 Z2338 45),Z7251,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5190 u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6452,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7705 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3546⟩,⟨⟨(R u84 Z1037 84),Z5555,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1867,Z6756,Z1867,Z1867⟩,Z2783,Z3808⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4522 u96 96) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R Z5732 u96 96),Z1254,Z1254⟩,⟨(R Z2157 u44 44),(R (R Z7009 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2996⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5104 u78 78) u96 96),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u84 Z1448 84),Z6060,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u113 Z2506 113),Z7290,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3318⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5450,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,Z6528,Z1751,Z1751⟩,⟨Z2660,(R (R Z7750 u44 44) u108 108),Z2660,Z2660⟩,Z3615⟩,⟨⟨Z1107,(R (R Z5600 u96 96) u103 103),Z1107,Z1107⟩,⟨Z1940,(R (R Z6849 u44 44) u108 108),Z1940,Z1940⟩,(R (R Z2839 u103 103) u127 127),Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,Z5783,Z1330,Z1330⟩,⟨Z2189,(R (R Z7061 u44 44) u108 108),Z2189,Z2189⟩,(R Z3046 u127 127)⟩,⟨⟨(R u12 Z475 12),(R Z5135 u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1493 93),Z6160,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2524 49),(R (R Z7505 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨(R Z957 u20 20),Z5475,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1791,Z6616,Z1791,Z1791⟩,⟨(R u113 Z2713 113),(R (R Z7818 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3672⟩,⟨⟨Z1140,(R Z5629 u103 103),Z1140,Z1140⟩,⟨Z1966,Z6893,Z1966,Z1966⟩,Z2869,(R Z4163 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1182,Z5669,Z1182,Z1182⟩,⟨Z2002,Z6946,Z2002,Z2002⟩,Z2942⟩,⟨⟨(R u8 Z263 8),(R Z4642 u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1370,(R Z5832 u103 103),Z1370,Z1370⟩,⟨(R u109 Z2314 109),Z7219,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u79 Z557 79),(R Z5162 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,Z6284,Z1553,Z1553⟩,⟨(R u49 Z2576 49),(R (R Z7653 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3496⟩,⟨⟨(R u84 Z1025 84),Z5529,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1843 u44 44),Z6722,(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2771,Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4492,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u8 Z1209 8),(R Z5715 u96 96),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u45 Z2089 45),Z6986,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2984⟩,⟨⟨(R u79 Z343 79),Z4724,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1414,Z5968,Z1414,Z1414⟩,⟨(R u112 (R u109 Z2358 109) 112),(R (R Z7265 u44 44) u108 108),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3209⟩,⟨⟨(R Z694 u16 16),Z5425,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6468 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z7712 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3570⟩,⟨⟨(R u84 Z1041 84),(R Z5564 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1871,Z6766,Z1871,Z1871⟩,Z2787,Z3829⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4530 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1267 29),(R Z5739 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2162 u44 44),(R (R Z7016 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u63 Z3005 63)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z5116 u78 78) u96 96),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z6076 u44 44) u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2510 113),(R (R Z7336 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3327⟩,⟨⟨(R Z906 u20 20),(R Z5457 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1756,Z6556,Z1756,Z1756⟩,⟨Z2665,(R (R Z7769 u44 44) u108 108),Z2665,Z2665⟩,Z3620⟩,⟨⟨Z1116,(R Z5605 u96 96),Z1116,Z1116⟩,⟨Z1947,(R (R Z6863 u44 44) u108 108),Z1947,Z1947⟩,Z2844,Z3888⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4580,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1341,(R Z5794 u103 103),Z1341,Z1341⟩,⟨(R Z2211 u44 44),(R (R Z7111 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3051 u127 127)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z5140 u78 78) u96 96) u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1500,Z6189,Z1500,Z1500⟩,⟨(R u49 Z2529 49),(R (R Z7539 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3432⟩,⟨⟨(R u84 Z967 84),(R Z5482 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1813 u103 103),(R (R Z6636 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2731,(R (R Z7823 u44 44) u108 108),Z2731,Z2731⟩,Z3680⟩,⟨⟨Z1144,Z5639,Z1144,Z1144⟩,⟨Z1971,Z6903,Z1971,Z1971⟩,Z2878,(R Z4178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4426 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1191,Z5690,Z1191,Z1191⟩,⟨(R u8 Z2037 8),Z6956,(R u8 Z2037 8),(R u8 Z2037 8)⟩,Z2958⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4666,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1385,Z5848,Z1385,Z1385⟩,⟨(R u109 Z2323 109),Z7233,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u12 Z573 12),(R (R Z5170 u78 78) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1564 29),Z6416,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2586 49),(R (R Z7669 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3505⟩,⟨⟨(R u84 Z1029 84),(R Z5535 u96 96),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1850,Z6736,Z1850,Z1850⟩,Z2775,Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4504,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1217 8),(R Z5721 u96 96),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z2121 109),Z6993,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2988⟩,⟨⟨(R u8 Z357 8),(R (R Z5091 u78 78) u96 96),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1420,Z5996,Z1420,Z1420⟩,⟨(R u45 Z2393 45),(R (R Z7272 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z5434,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1712,Z6484,Z1712,Z1712⟩,⟨Z2628,(R (R Z7734 u44 44) u108 108),Z2628,Z2628⟩,Z3578⟩,⟨⟨(R u93 Z1076 93),(R Z5587 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R (R Z6799 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u63 Z2804 63),Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4539 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1293 93),(R Z5748 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,(R (R Z7020 u44 44) u108 108),Z2179,Z2179⟩,Z3023⟩,⟨⟨(R u65 Z446 65),(R Z5121 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6088,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2514 113),(R (R Z7355 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3337⟩,⟨⟨(R u84 Z922 84),(R Z5462 u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1762,(R (R Z6576 u44 44) u108 108),Z1762,Z1762⟩,⟨Z2671,(R (R Z7778 u44 44) u108 108),Z2671,Z2671⟩,Z3641⟩,⟨⟨Z1125,Z5613,Z1125,Z1125⟩,⟨Z1953,(R (R Z6867 u44 44) u108 108),Z1953,Z1953⟩,(R u64 Z2849 64),(R Z4139 u78 78)⟩⟩,⟨⟨⟨Z218,(R Z4591 u103 103),Z218,Z218⟩,⟨Z1348,Z5800,Z1348,Z1348⟩,⟨Z2231,(R (R Z7130 u44 44) u108 108),Z2231,Z2231⟩,Z3056⟩,⟨⟨(R Z510 u78 78),(R (R Z5145 u78 78) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1504 29),(R (R Z6205 u44 44) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2549 113),Z7570,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3437⟩,⟨⟨(R u84 Z972 84),Z5490,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1818,Z6656,Z1818,Z1818⟩,Z2749,Z3708⟩,⟨⟨Z1148,Z5650,Z1148,Z1148⟩,⟨Z1975,Z6908,Z1975,Z1975⟩,(R Z2888 u128 128),Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4336,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,(R Z5657 u96 96),Z1161,Z1161⟩,⟨Z1990,Z6913,Z1990,Z1990⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z233 65),Z4608,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,Z5812,Z1356,Z1356⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7156 u44 44) u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u64 Z3065 64)⟩,⟨⟨(R u12 Z522 12),(R Z5153 u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1509 29),Z6256,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2554 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3455⟩,⟨⟨(R u84 Z1017 84),Z5503,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,Z6692,Z1825,Z1825⟩,Z2756,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4446,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1198,Z5705,Z1198,Z1198⟩,⟨(R u112 Z2067 112),Z6971,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2973⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4710,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1407,Z5869,Z1407,Z1407⟩,⟨(R u45 Z2335 45),Z7248,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 Z3169 64)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z5181 u78 78),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6436,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2591 49),Z7697,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3536⟩,⟨⟨(R u84 Z1034 84),Z5547,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1860,Z6753,Z1860,Z1860⟩,Z2780,Z3797⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4516 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1234 84),(R (R Z5728 u96 96) u103 103),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2144,Z7003,Z2144,Z2144⟩,Z2993⟩,⟨⟨(R u8 Z366 8),(R Z5098 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u12 Z1432 12),Z6024,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u49 Z2490 49),Z7279,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5444,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,Z6512,Z1736,Z1736⟩,⟨(R Z2653 u20 20),Z7745,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3602⟩,⟨⟨Z1091,Z5595,Z1091,Z1091⟩,⟨Z1925,Z6831,Z1925,Z1925⟩,(R Z2835 u127 127),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4555,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,(R Z5766 u103 103),Z1322,Z1322⟩,⟨(R Z2185 u108 108),Z7028,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3035⟩,⟨⟨(R u12 Z460 12),(R Z5128 u78 78),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1489 93),Z6136,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2521 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3368⟩,⟨⟨Z927,Z5471,Z927,Z927⟩,⟨Z1774,Z6596,Z1774,Z1774⟩,⟨(R u49 Z2682 49),(R (R Z7798 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3653⟩,⟨⟨Z1137,Z5621,Z1137,Z1137⟩,⟨Z1961,Z6889,Z1961,Z1961⟩,Z2859,(R Z4154 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4358,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1172,Z5665,Z1172,Z1172⟩,⟨Z1999,Z6922,Z1999,Z1999⟩,(R u113 Z2933 113)⟩,⟨⟨(R u8 Z260 8),Z4616,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1360,(R Z5821 u103 103),Z1360,Z1360⟩,⟨(R u45 Z2303 45),Z7180,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3082⟩,⟨⟨Z554,(R Z5158 u78 78),Z554,Z554⟩,⟨(R u93 Z1533 93),Z6272,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2558 113),(R (R Z7636 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3489⟩,⟨⟨(R u84 Z1021 84),(R Z5521 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1834,Z6714,Z1834,Z1834⟩,Z2768,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4462,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1203,(R Z5711 u96 96),Z1203,Z1203⟩,⟨(R (R Z2079 u72 72) u103 103),Z6982,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2979⟩,⟨⟨(R u8 Z310 8),Z4715,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1411,Z5902,Z1411,Z1411⟩,⟨(R u45 Z2339 45),Z7257,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5418,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6456,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),Z7706,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3564⟩,⟨⟨(R u84 Z1038 84),Z5557,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1868 u108 108),(R (R Z6757 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2784,Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4523 u96 96) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),(R Z5734 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2158 u44 44),Z7010,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2997⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5105 u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u84 Z1454 84),Z6064,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u113 Z2507 113),(R (R Z7313 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5454 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,Z6536,Z1753,Z1753⟩,⟨(R u84 Z2661 84),(R (R Z7751 u44 44) u108 108),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3616⟩,⟨⟨Z1108,(R Z5601 u96 96),Z1108,Z1108⟩,⟨Z1943,Z6853,Z1943,Z1943⟩,Z2840,Z3880⟩⟩,⟨⟨⟨Z141,Z4576,Z141,Z141⟩,⟨Z1333,Z5784,Z1333,Z1333⟩,⟨Z2204,(R (R Z7100 u44 44) u108 108),Z2204,Z2204⟩,(R Z3047 u127 127)⟩,⟨⟨Z478,(R Z5136 u78 78),Z478,Z478⟩,⟨(R u93 Z1495 93),Z6164,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2525 49),(R (R Z7524 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3401⟩,⟨⟨(R Z958 u20 20),Z5477,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1799,Z6620,Z1799,Z1799⟩,⟨(R u113 Z2714 113),(R (R Z7819 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3675⟩,⟨⟨Z1141,(R Z5630 u103 103),Z1141,Z1141⟩,⟨Z1967,(R (R Z6894 u44 44) u108 108),Z1967,Z1967⟩,Z2870,(R Z4174 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4408,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1184,Z5670,Z1184,Z1184⟩,⟨Z2030,Z6948,Z2030,Z2030⟩,Z2946⟩,⟨⟨Z267,(R Z4643 u103 103),Z267,Z267⟩,⟨Z1380,(R Z5833 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2315 109),Z7230,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z562 u76 76),(R Z5163 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1554 29),Z6288,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2577 49),(R (R Z7660 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3498⟩,⟨⟨(R u84 Z1026 84),Z5530,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1845,Z6723,Z1845,Z1845⟩,Z2772,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4499,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1211 8),(R (R Z5717 u96 96) u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z2110 109),Z6987,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2985⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5088 u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u12 Z1416 12),Z5980,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2360 109),Z7266,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R Z695 u16 16),Z5427,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6472,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7714 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3572⟩,⟨⟨(R u29 Z1044 29),Z5569,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),Z6770,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u63 Z2795 63),Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4531 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),(R Z5740 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,(R (R Z7017 u44 44) u108 108),Z2170,Z2170⟩,(R u63 Z3006 63)⟩,⟨⟨Z429,(R Z5117 u78 78),Z429,Z429⟩,⟨(R u29 Z1473 29),Z6080,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2511 113),Z7345,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3328⟩,⟨⟨(R Z907 u20 20),(R Z5458 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1759,Z6560,Z1759,Z1759⟩,⟨(R u84 Z2667 84),Z7771,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3632⟩,⟨⟨Z1118,(R Z5606 u96 96),Z1118,Z1118⟩,⟨Z1948,(R (R Z6864 u44 44) u108 108),Z1948,Z1948⟩,(R u64 Z2845 64),(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4582,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1345,Z5796,Z1345,Z1345⟩,⟨(R Z2212 u44 44),Z7119,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3052⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5141 u78 78) u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1501 29),Z6192,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),(R (R Z7546 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3433⟩,⟨⟨(R u84 Z969 84),(R Z5484 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1814 u103 103),(R (R Z6640 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2734,(R (R Z7825 u44 44) u108 108),Z2734,Z2734⟩,Z3682⟩,⟨⟨Z1145,Z5641,Z1145,Z1145⟩,⟨Z1972,Z6904,Z1972,Z1972⟩,Z2882,(R Z4179 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4427 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,Z5694,Z1193,Z1193⟩,⟨(R u8 Z2040 8),Z6960,(R u8 Z2040 8),(R u8 Z2040 8)⟩,Z2959⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4667,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1394,Z5850,Z1394,Z1394⟩,⟨(R u109 Z2325 109),Z7234,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 Z579 12),(R Z5174 u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6420,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2587 49),(R (R Z7671 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3506⟩,⟨⟨(R u84 Z1030 84),(R Z5536 u96 96),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1851,Z6740,Z1851,Z1851⟩,Z2776,Z3773⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4506,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1221 8),(R Z5722 u96 96),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z2122 109),(R (R Z6994 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2989⟩,⟨⟨(R u8 Z359 8),(R Z5092 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u12 Z1423 12),(R (R Z6004 u44 44) u108 108),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7273 u44 44) u108 108),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z5436,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1723,Z6488,Z1723,Z1723⟩,⟨Z2649,Z7736,Z2649,Z2649⟩,Z3579⟩,⟨⟨(R u93 Z1077 93),Z5588,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6809,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u63 Z2807 63),Z3857⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4542 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,(R Z5750 u96 96),Z1304,Z1304⟩,⟨Z2180,Z7022,Z2180,Z2180⟩,Z3028⟩,⟨⟨(R u65 Z447 65),(R Z5123 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z6092,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),(R (R Z7363 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3339⟩,⟨⟨(R u84 Z923 84),Z5464,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1763,Z6580,Z1763,Z1763⟩,⟨(R u84 Z2672 84),(R (R Z7779 u44 44) u108 108),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3642⟩,⟨⟨Z1128,Z5614,Z1128,Z1128⟩,⟨Z1954,Z6869,Z1954,Z1954⟩,(R u64 Z2851 64),(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4594,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1350,Z5803,Z1350,Z1350⟩,⟨Z2235,(R (R Z7138 u44 44) u108 108),Z2235,Z2235⟩,(R u64 Z3057 64)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5146 u78 78) u96 96),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1505 29),(R (R Z6208 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2550 113),(R (R Z7571 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3439⟩,⟨⟨Z979,Z5491,Z979,Z979⟩,⟨Z1819,Z6660,Z1819,Z1819⟩,Z2750,Z3710⟩,⟨⟨Z1149,(R Z5653 u96 96),Z1149,Z1149⟩,⟨Z1976,Z6909,Z1976,Z1976⟩,Z2889,(R Z4326 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4342,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1166,(R Z5659 u96 96),Z1166,Z1166⟩,⟨Z1995,Z6914,Z1995,Z1995⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z244 u77 77),Z4611,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1357,Z5814,Z1357,Z1357⟩,⟨(R Z2241 u111 111),Z7158,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3067⟩,⟨⟨(R Z538 u15 15),(R Z5154 u78 78),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1510 29),Z6260,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2555 113),(R (R Z7614 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3456⟩,⟨⟨(R u84 Z1018 84),Z5504,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1828,Z6696,Z1828,Z1828⟩,Z2757,Z3721⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4454,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1199,(R Z5708 u96 96),Z1199,Z1199⟩,⟨Z2068,Z6974,Z2068,Z2068⟩,Z2975⟩,⟨⟨Z300,Z4711,Z300,Z300⟩,⟨Z1408,Z5878,Z1408,Z1408⟩,⟨(R u45 Z2336 45),Z7249,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3183 u61 61)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z5187 u78 78),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u64 Z1624 64),Z6440,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2602 113),(R (R Z7698 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3540⟩,⟨⟨(R u84 Z1035 84),Z5548,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1863,Z6754,Z1863,Z1863⟩,Z2781,Z3799⟩⟩,⟨⟨⟨Z88,(R Z4518 u96 96),Z88,Z88⟩,⟨(R u84 Z1240 84),(R (R Z5729 u96 96) u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2153,Z7004,Z2153,Z2153⟩,Z2994⟩,⟨⟨(R u8 Z369 8),(R Z5099 u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u84 Z1441 84),Z6036,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u49 Z2499 49),Z7280,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5445,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,Z6520,Z1737,Z1737⟩,⟨(R Z2654 u20 20),(R (R Z7748 u44 44) u108 108),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3613⟩,⟨⟨Z1095,(R Z5598 u96 96),Z1095,Z1095⟩,⟨Z1936,(R (R Z6832 u44 44) u108 108),Z1936,Z1936⟩,(R (R Z2837 u103 103) u127 127),Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4563,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,Z5770,Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z7041,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3041⟩,⟨⟨(R u12 Z471 12),(R Z5129 u78 78),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1490 93),(R (R Z6144 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2522,(R (R Z7379 u44 44) u108 108),Z2522,Z2522⟩,Z3385⟩,⟨⟨Z934,(R Z5473 u103 103),Z934,Z934⟩,⟨Z1788,(R (R Z6604 u44 44) u108 108),Z1788,Z1788⟩,⟨(R Z2705 u61 61),(R (R Z7801 u44 44) u108 108),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3656⟩,⟨⟨Z1138,Z5623,Z1138,Z1138⟩,⟨Z1962,Z6890,Z1962,Z1962⟩,Z2863,(R Z4155 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4362,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1177,Z5666,Z1177,Z1177⟩,⟨Z2000,(R (R Z6925 u44 44) u108 108),Z2000,Z2000⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z261 8),(R Z4635 u103 103),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1368,(R Z5824 u103 103),Z1368,Z1368⟩,⟨(R u45 Z2306 45),(R (R Z7181 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3087⟩,⟨⟨(R u79 Z555 79),(R Z5159 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1535 93),Z6276,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2574,(R (R Z7645 u44 44) u108 108),Z2574,Z2574⟩,Z3491⟩,⟨⟨(R u84 Z1023 84),Z5526,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1837,Z6717,Z1837,Z1837⟩,Z2769,Z3737⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4470 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1204 8),(R Z5713 u96 96),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2083,Z6984,Z2083,Z2083⟩,Z2982⟩,⟨⟨(R Z326 u15 15),Z4716,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1412,Z5910,Z1412,Z1412⟩,⟨(R u112 (R u109 Z2356 109) 112),(R (R Z7258 u44 44) u108 108),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z692 u16 16),(R Z5420 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6460,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),Z7707,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3566⟩,⟨⟨(R u84 Z1039 84),(R Z5562 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1869 u108 108),Z6758,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2785,Z3813⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4526 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1260 29),(R Z5735 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2159 u44 44),Z7013,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2998⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5106 u78 78),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R Z1462 u76 76) u96 96),Z6068,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u113 Z2508 113),Z7323,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3320⟩,⟨⟨Z883,(R Z5455 u96 96),Z883,Z883⟩,⟨Z1754,(R (R Z6544 u44 44) u108 108),Z1754,Z1754⟩,⟨Z2662,(R (R Z7752 u44 44) u108 108),Z2662,Z2662⟩,Z3617⟩,⟨⟨Z1111,(R Z5602 u96 96),Z1111,Z1111⟩,⟨Z1945,(R (R Z6856 u44 44) u108 108),Z1945,Z1945⟩,Z2841,Z3881⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4577,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1336,Z5786,Z1336,Z1336⟩,⟨Z2209,Z7107,Z2209,Z2209⟩,(R Z3048 u127 127)⟩,⟨⟨Z495,(R (R Z5138 u78 78) u96 96),Z495,Z495⟩,⟨(R u93 Z1497 93),Z6172,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2526 49),(R (R Z7532 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3403⟩,⟨⟨(R Z959 u20 20),Z5478,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1811,Z6624,Z1811,Z1811⟩,⟨(R u113 Z2719 113),(R (R Z7820 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3677⟩,⟨⟨Z1142,Z5634,Z1142,Z1142⟩,⟨Z1968,Z6896,Z1968,Z1968⟩,Z2872,(R Z4175 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4414,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1186,(R Z5683 u103 103),Z1186,Z1186⟩,⟨Z2033,(R (R Z6952 u44 44) u108 108),Z2033,Z2033⟩,Z2952⟩,⟨⟨Z283,Z4659,Z283,Z283⟩,⟨Z1383,(R Z5835 u103 103),Z1383,Z1383⟩,⟨(R u109 Z2316 109),(R (R Z7231 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u12 Z567 12),(R (R Z5168 u78 78) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1555 29),Z6408,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2578 49),(R (R Z7667 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3500⟩,⟨⟨(R u84 Z1027 84),(R Z5532 u96 96),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1847,(R (R Z6724 u44 44) u108 108),Z1847,Z1847⟩,Z2773,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4500,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1215 8),(R Z5718 u96 96),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2115 109),Z6988,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2986⟩,⟨⟨(R u8 Z354 8),(R Z5089 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1417,Z5984,Z1417,Z1417⟩,⟨(R u109 Z2361 109),Z7269,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z696,Z5428,Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6476,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z7715 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3574⟩,⟨⟨Z1065,Z5575,Z1065,Z1065⟩,⟨(R u45 Z1879 45),Z6771,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u63 Z2796 63),Z3843⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4537 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),(R Z5741 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,(R (R Z7018 u44 44) u108 108),Z2171,Z2171⟩,Z3009⟩,⟨⟨(R u65 Z434 65),(R Z5118 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),Z6081,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2512 113),(R (R Z7346 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3333⟩,⟨⟨(R u84 Z920 84),(R Z5460 u96 96),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1760,Z6564,Z1760,Z1760⟩,⟨Z2668,(R (R Z7776 u44 44) u108 108),Z2668,Z2668⟩,Z3633⟩,⟨⟨Z1119,Z5610,Z1119,Z1119⟩,⟨Z1950,(R (R Z6865 u44 44) u108 108),Z1950,Z1950⟩,Z2846,(R Z4131 u78 78)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4583,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1346,Z5798,Z1346,Z1346⟩,⟨Z2229,Z7120,Z2229,Z2229⟩,(R u64 Z3053 64)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z5142 u78 78) u96 96),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1502 29),Z6196,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),(R (R Z7547 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3434⟩,⟨⟨(R u84 Z970 84),(R Z5485 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1815,(R (R Z6644 u44 44) u108 108),Z1815,Z1815⟩,⟨Z2742,(R (R Z7828 u44 44) u108 108),Z2742,Z2742⟩,Z3684⟩,⟨⟨Z1146,Z5647,Z1146,Z1146⟩,⟨Z1973,Z6905,Z1973,Z1973⟩,Z2885,(R Z4182 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4430,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1195,Z5696,Z1195,Z1195⟩,⟨(R u8 Z2043 8),Z6962,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2962⟩,⟨⟨(R Z296 u72 72),Z4679,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1396,Z5857,Z1396,Z1396⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7240,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5175 u78 78),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6424 u44 44) u108 108),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2588 49),Z7689,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3525⟩,⟨⟨(R u84 Z1031 84),(R Z5538 u96 96),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1854,(R (R Z6741 u44 44) u108 108),Z1854,Z1854⟩,Z2777,Z3774⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4508,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1223 u20 20),(R Z5723 u96 96),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 Z2128 109),Z6996,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2990⟩,⟨⟨(R u8 Z360 8),(R Z5093 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u12 Z1425 12),Z6008,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7274 u44 44) u108 108),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z5437,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1729,Z6496,Z1729,Z1729⟩,⟨(R Z2650 u20 20),(R (R Z7741 u44 44) u108 108),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3589⟩,⟨⟨(R u93 Z1082 93),Z5589,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),(R (R Z6811 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2817,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4543 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,Z5758,Z1307,Z1307⟩,⟨Z2182,Z7023,Z2182,Z2182⟩,Z3029⟩,⟨⟨(R u65 Z452 65),(R Z5124 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),Z6096,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3341⟩,⟨⟨(R u84 Z924 84),(R Z5465 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1765,Z6584,Z1765,Z1765⟩,⟨(R u84 Z2673 84),(R (R Z7780 u44 44) u108 108),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3649⟩,⟨⟨Z1131,Z5615,Z1131,Z1131⟩,⟨Z1956,Z6870,Z1956,Z1956⟩,Z2853,(R (R Z4147 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4595,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1353,Z5804,Z1353,Z1353⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7145 u44 44) u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u64 Z3059 64)⟩,⟨⟨Z512,(R Z5148 u78 78),Z512,Z512⟩,⟨(R u29 Z1506 29),Z6244,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2551 113),(R (R Z7590 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3451⟩,⟨⟨Z980,Z5495,Z980,Z980⟩,⟨Z1821,Z6668,Z1821,Z1821⟩,Z2751,Z3715⟩,⟨⟨Z1154,(R Z5654 u96 96),Z1154,Z1154⟩,⟨Z1983,(R (R Z6910 u44 44) u108 108),Z1983,Z1983⟩,(R Z2890 u128 128),(R Z4327 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4354,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,(R Z5660 u96 96),Z1167,Z1167⟩,⟨Z1996,Z6918,Z1996,Z1996⟩,(R u113 Z2927 113)⟩,⟨⟨Z247,Z4614,Z247,Z247⟩,⟨Z1358,(R Z5819 u103 103),Z1358,Z1358⟩,⟨(R u45 Z2298 45),Z7159,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u79 Z550 79),(R Z5155 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1526,Z6264,Z1526,Z1526⟩,⟨(R u113 Z2556 113),(R (R Z7616 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3458⟩,⟨⟨(R u84 Z1019 84),Z5506,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1830,Z6704,Z1830,Z1830⟩,Z2762,Z3724⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4455,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,(R (R Z5709 u96 96) u103 103),Z1200,Z1200⟩,⟨(R u112 Z2070 112),(R (R Z6975 u44 44) u108 108),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2976⟩,⟨⟨(R u8 Z304 8),Z4712,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1409,Z5886,Z1409,Z1409⟩,⟨(R u45 Z2337 45),(R (R Z7250 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3202⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5188 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1627 u16 16),Z6444,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2603 113),Z7701,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3545⟩,⟨⟨(R u84 Z1036 84),Z5549,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1865 u108 108),Z6755,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2782,Z3800⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4519 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z5730 u96 96) u103 103),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2156,Z7007,Z2156,Z2156⟩,Z2995⟩,⟨⟨(R u8 Z372 8),(R Z5100 u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1443,Z6052,Z1443,Z1443⟩,⟨(R u49 Z2505 49),Z7281,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u64 (R Z3290 u48 48) 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5448,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z6524,Z1749,Z1749⟩,⟨Z2659,(R (R Z7749 u44 44) u108 108),Z2659,Z2659⟩,Z3614⟩,⟨⟨Z1102,(R Z5599 u96 96),Z1102,Z1102⟩,⟨Z1937,(R (R Z6841 u44 44) u108 108),Z1937,Z1937⟩,(R (R Z2838 u103 103) u127 127),Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4568,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1328,Z5777,Z1328,Z1328⟩,⟨(R Z2188 u108 108),Z7045,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3045⟩,⟨⟨(R u12 Z472 12),(R Z5134 u78 78),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1492 93),Z6148,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2523 49),(R (R Z7381 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3393⟩,⟨⟨Z936,Z5474,Z936,Z936⟩,⟨Z1789,Z6612,Z1789,Z1789⟩,⟨(R u113 Z2708 113),Z7803,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3671⟩,⟨⟨Z1139,(R Z5628 u103 103),Z1139,Z1139⟩,⟨Z1963,Z6892,Z1963,Z1963⟩,Z2867,(R Z4162 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4378 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1180,Z5668,Z1180,Z1180⟩,⟨Z2001,Z6926,Z2001,Z2001⟩,(R u113 Z2939 113)⟩,⟨⟨(R u8 Z262 8),(R Z4638 u103 103),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1369,(R Z5826 u103 103),Z1369,Z1369⟩,⟨(R (R u45 Z2312 45) u61 61),Z7205,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3093⟩,⟨⟨(R u79 Z556 79),(R Z5161 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6280,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2575,Z7652,Z2575,Z2575⟩,Z3495⟩,⟨⟨(R u84 Z1024 84),Z5528,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1840 u44 44),Z6719,(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2770,Z3738⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4476,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1205,(R Z5714 u96 96),Z1205,Z1205⟩,⟨(R u45 Z2084 45),(R (R Z6985 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2983⟩,⟨⟨(R u79 Z340 79),Z4722,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1413,(R (R Z5926 u44 44) u108 108),Z1413,Z1413⟩,⟨(R u112 (R u109 Z2357 109) 112),Z7259,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z693 u16 16),Z5424,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6464,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),Z7708,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3569⟩,⟨⟨(R u84 Z1040 84),(R Z5563 u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1870 u108 108),Z6762,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2786,Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4527 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1266 29),(R Z5736 u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2160 u44 44),Z7014,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z2999⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5115 u78 78),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1469 29),Z6072,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2509 113),(R (R Z7325 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3325⟩,⟨⟨(R Z905 u20 20),(R (R Z5456 u96 96) u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1755,Z6552,Z1755,Z1755⟩,⟨(R u84 Z2663 84),Z7754,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3619⟩,⟨⟨Z1114,(R Z5604 u96 96),Z1114,Z1114⟩,⟨Z1946,Z6861,Z1946,Z1946⟩,(R u64 Z2842 64),Z3884⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4578,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1337,(R Z5793 u103 103),Z1337,Z1337⟩,⟨(R Z2210 u44 44),Z7110,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3050 u127 127)⟩,⟨⟨Z505,(R (R Z5139 u78 78) u96 96),Z505,Z505⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6188,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2528 49),Z7533,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3422⟩,⟨⟨(R Z960 u20 20),Z5479,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1812 u103 103),(R (R Z6632 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2726 113),(R (R Z7821 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3679⟩,⟨⟨Z1143,Z5636,Z1143,Z1143⟩,⟨Z1969,Z6899,Z1969,Z1969⟩,Z2876,(R Z4176 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4422,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1190,(R Z5685 u103 103),Z1190,Z1190⟩,⟨(R u8 Z2034 8),Z6954,(R u8 Z2034 8),(R u8 Z2034 8)⟩,Z2956⟩,⟨⟨Z292,Z4662,Z292,Z292⟩,⟨Z1384,Z5847,Z1384,Z1384⟩,⟨(R u109 Z2322 109),Z7232,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u12 Z568 12),(R (R Z5169 u78 78) u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6412,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2579 49),(R (R Z7668 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3501⟩,⟨⟨(R u84 Z1028 84),(R (R Z5534 u96 96) u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1848,Z6731,Z1848,Z1848⟩,Z2774,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4502,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1216,(R Z5719 u96 96),Z1216,Z1216⟩,⟨(R u109 Z2116 109),Z6992,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2987⟩,⟨⟨(R u8 Z356 8),(R Z5090 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u12 Z1419 12),Z5992,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2363 109),Z7270,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5432 u96 96),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6480,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2626,(R (R Z7716 u44 44) u108 108),Z2626,Z2626⟩,Z3575⟩,⟨⟨(R u93 Z1070 93),Z5582,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1880 45),(R (R Z6772 u44 44) u108 108),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u63 Z2801 63),Z3850⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4538 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1292 93),(R Z5747 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2172,(R (R Z7019 u44 44) u108 108),Z2172,Z2172⟩,(R u63 Z3018 63)⟩,⟨⟨(R u65 Z441 65),(R Z5120 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),Z6084,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2513 113),Z7351,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3335⟩,⟨⟨(R u84 Z921 84),(R Z5461 u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1761,Z6572,Z1761,Z1761⟩,⟨(R u84 Z2669 84),(R (R Z7777 u44 44) u108 108),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3639⟩,⟨⟨Z1121,Z5611,Z1121,Z1121⟩,⟨Z1951,(R (R Z6866 u44 44) u108 108),Z1951,Z1951⟩,Z2847,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4584,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1347,Z5799,Z1347,Z1347⟩,⟨Z2230,Z7124,Z2230,Z2230⟩,Z3054⟩,⟨⟨(R Z509 u76 76),(R (R Z5144 u78 78) u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1503 29),Z6200,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),(R (R Z7550 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3436⟩,⟨⟨(R u84 Z971 84),(R Z5486 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1817 u103 103),(R (R Z6648 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2748,(R (R Z7830 u44 44) u108 108),Z2748,Z2748⟩,Z3707⟩,⟨⟨Z1147,Z5648,Z1147,Z1147⟩,⟨Z1974,Z6907,Z1974,Z1974⟩,(R Z2887 u128 128),(R Z4183 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4438 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1196,Z5702,Z1196,Z1196⟩,⟨(R u8 Z2046 8),(R (R Z6964 u44 44) u108 108),(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2965⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4686,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1402,Z5858,Z1402,Z1402⟩,⟨Z2329,(R (R Z7241 u44 44) u108 108),Z2329,Z2329⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z5176 u78 78),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1590 93),Z6428,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R (R Z7690 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3531⟩,⟨⟨(R u84 Z1032 84),(R Z5539 u96 96),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1856,Z6751,Z1856,Z1856⟩,Z2778,Z3793⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4514 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1228 84),(R (R Z5725 u96 96) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2133,Z7001,Z2133,Z2133⟩,Z2991⟩,⟨⟨(R u8 Z363 8),(R Z5095 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1426,Z6012,Z1426,Z1426⟩,⟨(R u112 (R u80 Z2476 80) 112),(R (R Z7275 u44 44) u108 108),(R u112 (R u80 Z2476 80) 112),(R u112 (R u80 Z2476 80) 112)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5439,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,Z6500,Z1730,Z1730⟩,⟨(R Z2651 u20 20),Z7742,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3591⟩,⟨⟨(R u93 Z1083 93),Z5591,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),Z6821,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2820,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4546 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1309,Z5759,Z1309,Z1309⟩,⟨(R Z2183 u108 108),Z7025,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3033⟩,⟨⟨(R Z455 u77 77),(R Z5125 u78 78),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1486 93),Z6128,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),Z7371,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3361⟩,⟨⟨(R u84 Z925 84),Z5469,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1770,Z6588,Z1770,Z1770⟩,⟨(R u84 Z2674 84),Z7782,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3651⟩,⟨⟨Z1133,Z5618,Z1133,Z1133⟩,⟨Z1957,Z6874,Z1957,Z1957⟩,(R u64 Z2855 64),(R (R Z4148 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4599,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1354,Z5805,Z1354,Z1354⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7152 u44 44) u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3061⟩,⟨⟨(R u12 Z515 12),(R Z5150 u78 78),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1507 29),Z6248,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2552 113),(R (R Z7598 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3452⟩,⟨⟨Z988,Z5496,Z988,Z988⟩,⟨Z1822,Z6676,Z1822,Z1822⟩,Z2753,Z3716⟩,⟨⟨Z1155,(R (R Z5655 u96 96) u103 103),Z1155,Z1155⟩,⟨Z1984,Z6911,Z1984,Z1984⟩,(R Z2891 u128 128),Z4330⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22415 ok22415)
