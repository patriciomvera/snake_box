import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s33416 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 6789041407241773760524) (lf 77978150488493595035746308)) (node (lf 90673421238059478307602444) (lf 1008911880586788928) (lf 936839987864404006) (lf 90673421238059478307602444)) (node (lf 8412670170696942895236) (lf 900819985864507432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 9150548943038434689100) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 6789077437138304417806) (lf 7453250302387237781643)) (node (lf 401453) (lf 1135043453861691459) (lf 936857580050448454) (lf 401453)) (node (lf 114912724082829) (lf 7527136367765052981292) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824868412175078228012) (lf 936826796073680910) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117110136283269) (lf 864776894858919964) (lf 7674584206371291693076) (lf 117110136283269)) (node (lf 135802102669479) (lf 7896107269240841109532) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 1116988373153202222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205941) (lf 936856485035114564) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1351717) (lf 94568939372588) (lf 1044917583902081046) (lf 1351717)) (node (lf 8389140541) (lf 1008906378532012062) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 918834384776822838) (lf 1826971) (lf 1826971)) (node (lf 8389566573) (lf 828752500516913188) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1089541) (lf 3457327) (lf 8707538819708075819020) (lf 1089541)) (node (lf 8707709976289488486564) (lf 1135017065582231619) (lf 891809489148756016) (lf 8707709976289488486564)) (node (lf 1035945575395639430) (lf 109956397858856) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 9150548947436481200212) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907278172292) (lf 3473761) (lf 8781388847497343172622) (lf 774704907278172292)) (node (lf 12282388627) (lf 783712100156768284) (lf 9076897090125446414440) (lf 12282388627)) (node (lf 44535523106831) (lf 9298077842039919706156) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943791) (lf 747682760361295894) (lf 16040943791) (lf 16040943791))) (node (node (lf 117657878806662) (lf 1135014318951071772) (lf 9076626827968315326484) (lf 117657878806662)) (node (lf 31339772813353) (lf 95660598951966) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426915254343) (lf 8264961099116549947444) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130803) (lf 1062977065811017832) (lf 16712130803) (lf 16712130803))) (node (node (lf 25841275035655) (lf 963865983540813870) (lf 6789194542823244169252) (lf 25841275035655)) (node (lf 16980091037) (lf 954875276826345502) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 9298122883533751631926) (lf 15101305045) (lf 15101305045)) (node (lf 8389599297) (lf 1062940780652232742) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 7674638245168773726220) (lf 13221798021)) (node (lf 97318524510375) (lf 116553870327875) (lf 9003074054247129382960) (lf 97318524510375)) (node (lf 114912455614661) (lf 138546787237928) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 107762542510148) (lf 16577847527) (lf 16577847527))) (node (node (lf 11678113930) (lf 3178869) (lf 828740402667782158) (lf 11678113930)) (node (lf 103916265447589) (lf 7822194192156302082076) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223439) (lf 810743595673223214) (lf 6510223439) (lf 6510223439)) (node (lf 7047094321) (lf 828752501791981604) (lf 7047094321) (lf 7047094321))) (node (node (lf 1286299) (lf 112155286855710) (lf 8560027923010472411158) (lf 1286299)) (node (lf 136902151184567) (lf 918828887084204062) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568553853078) (lf 918833285265195060) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440393833) (lf 738668413341433870) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57727112241189) (lf 1008913530995081268) (lf 9002839860469435924516) (lf 57727112241189)) (node (lf 11806208975238779568176) (lf 1135024762163740702) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6375989279) (lf 9298077853035035983936) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 1044936277747367992) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 8707800028486463782924) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 1117009263874179139) (lf 1044936275599753272) (lf 8781505959783715651726)) (node (lf 1663051) (lf 8264925065921484406828) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 891797947766325260) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161191059) (lf 3473789) (lf 1098956382189322254) (lf 14161191059)) (node (lf 31339772698647) (lf 9150395794262824747036) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 7822284274044454305838) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 1071947981182058534) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960982613777399830) (lf 94568939094056) (lf 7305739397988488773654) (lf 10551960982613777399830)) (node (lf 94905178124558540946620442) (lf 819754091852234782) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8120901705) (lf 9150593965840568942644) (lf 8120901705) (lf 8120901705)) (node (lf 8121032761) (lf 1062930885047582740) (lf 8121032761) (lf 8121032761))) (node (node (lf 11611234443) (lf 1116992774085738550) (lf 8781695104366632828964) (lf 11611234443)) (node (lf 1613893) (lf 918829986595848232) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1135017065582280776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 1044949471886901328) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 6051198665889813790732) (lf 1335429)) (node (lf 95119232770189) (lf 1116999922857476160) (lf 9076861025044543668262) (lf 95119232770189)) (node (lf 98531217821735768226848834) (lf 1008906378532012072) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 9298276018015710412876) (lf 7315693637) (lf 7315693637))) (node (node (lf 1946263557) (lf 3539287) (lf 8559964868217642598414) (lf 1946263557)) (node (lf 532529) (lf 783712100156686364) (lf 1044949469739286608) (lf 532529)) (node (lf 114912724033677) (lf 8265006130714777223212) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 1071941932995690510) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087049461892) (lf 918841536836894748) (lf 9002749779680795328532) (lf 954862087049461892)) (node (lf 135801968418967) (lf 918820091125661724) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319253) (lf 9298113871936450363438) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664330421) (lf 1071964473856475204) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274378863047984037892) (lf 1008900885470511148) (lf 8707908120375079010326) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 918839882200645662) (lf 4094009373) (lf 4094009373)) (node (lf 999920077649821850) (lf 9298077847537477845046) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 139104597409980) (lf 90169081004068) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 7231862344203410636812) (lf 2483200005)) (node (lf 8707709976289488437388) (lf 112163272900684) (lf 936845485422542896) (lf 8707709976289488437388)) (node (lf 57729259987013) (lf 1117002666804314152) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 9150593984532266614870) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980775231620) (lf 3162467) (lf 6789149494732342476814) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 900805692213231644) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465414) (lf 1135001672419491884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909417) (lf 828747553654112278) (lf 909417) (lf 909417))) (node (node (lf 963870385950048390) (lf 95662008287262) (lf 8707800032884510294036) (lf 963870385950048390)) (node (lf 3825655849) (lf 109955994943518) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151174) (lf 7527136372163099492404) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 666609719791747084) (lf 16712130743) (lf 16712130743))) (node (node (lf 88859811084653856798556166) (lf 1135014320159031342) (lf 792723700276658212) (lf 88859811084653856798556166)) (node (lf 4362592287) (lf 1135019264605519902) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 7527172407557188288576) (lf 14832804045) (lf 14832804045)) (node (lf 991329) (lf 882802293115224112) (lf 991329) (lf 991329)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 9002803818478277361676) (lf 4764852231)) (node (lf 97318524477583) (lf 117660831105102) (lf 8707746009480191049784) (lf 97318524477583)) (node (lf 114912455614601) (lf 1135023662652096552) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 127553751810152) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435940877) (lf 3211639) (lf 9002839848374808018958) (lf 5435940877)) (node (lf 134702591025317) (lf 9297933718055750565916) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 9297969756748374245422) (lf 6510223437) (lf 6510223437)) (node (lf 7852679251) (lf 90170356072484) (lf 7852679251) (lf 7852679251))) (node (node (lf 10478020865789331144716) (lf 116553870237726) (lf 747680007421476886) (lf 10478020865789331144716)) (node (lf 1116998273120780468) (lf 1116987273641295902) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332287348809) (lf 9298077846437966217268) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147481) (lf 936826796946096142) (lf 8121147481) (lf 8121147481))) (node (node (lf 31339370061861) (lf 864791194952532022) (lf 7674737337554715590692) (lf 31339370061861)) (node (lf 12953559225) (lf 783720896249823272) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 1135012667535769664) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 891820487486259268) (lf 3244303) (lf 3244303)))) (node (node (node (lf 109960357789828) (lf 3440973) (lf 8707908114877520871436) (lf 109960357789828)) (node (lf 3288719405) (lf 1008923970718318659) (lf 8707908139066776682552) (lf 3288719405)) (node (lf 15772246155) (lf 7822230229749414133804) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 1062934733606715404) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3244417) (lf 6051207677487115059220) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 819740899323330588) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 900815588220796974) (lf 14295916691) (lf 14295916691)) (node (lf 112434528969722038816768052) (lf 891809493645049904) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1573020) (lf 112161125400616) (lf 8707691947592964833302) (lf 1573020)) (node (lf 1548443) (lf 98961281417246) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 7527136373262611120182) (lf 761931) (lf 761931)) (node (lf 136905775554793) (lf 828744803935518742) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15771984011) (lf 900825483422752832) (lf 7231916401692590342182) (lf 15771984011)) (node (lf 97926681079912863791333380) (lf 1008901980485435432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 9150548940839411433544) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 129751499767896) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 7674512144379207122956) (lf 1335431)) (node (lf 97318390243469) (lf 109962102161480) (lf 828759094365454384) (lf 97318390243469)) (node (lf 98531217821735768159698950) (lf 918839882200645672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906709733) (lf 1135023662652096590) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3391835) (lf 6125057700878335901710) (lf 42334217805837)) (node (lf 105564995961004) (lf 900805692213149724) (lf 1107999865461997648) (lf 105564995961004)) (node (lf 130305886822541) (lf 7896107278036934131756) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 792718756500865044) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080563219) (lf 954848888547205148) (lf 7305703368091958116372) (lf 2080563219)) (node (lf 7010591510958326464662) (lf 963856087936253980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 9150593962542034059310) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 1071965573368102982) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 125906229502117) (lf 1116999921515298860) (lf 6494001601647080685604) (lf 125906229502117)) (node (lf 12953559213) (lf 1116998268757737502) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 1116992771199713334) (lf 8389402717) (lf 8389402717)) (node (lf 16577847519) (lf 1107975677414391844) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 8560027917512914272268) (lf 10000343173)) (node (lf 61026184060967) (lf 963882476215304259) (lf 1044931877553242160) (lf 61026184060967)) (node (lf 48933703852101) (lf 963882476215304232) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 85221547507724) (lf 7449927719) (lf 7449927719))) (node (node (lf 3154370575) (lf 3342697) (lf 7305703364793423233038) (lf 3154370575)) (node (lf 93091568025198314593337364) (lf 963856087935942684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929432590) (lf 8265105209906579554348) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909361) (lf 82471627194390) (lf 909361) (lf 909361))) (node (node (lf 5973155861) (lf 100060054863902) (lf 9076861015148939018260) (lf 5973155861)) (node (lf 4362543157) (lf 117653515862046) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 9150449850652492824628) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 828739306377379852) (lf 16577880279) (lf 16577880279))) (node (node (lf 127005875364007) (lf 918833290969448500) (lf 9002803831672416895012) (lf 127005875364007)) (node (lf 12953575607) (lf 136347495546910) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 8265042170506912530496) (lf 14832738461) (lf 14832738461)) (node (lf 1729450434685042752) (lf 1044931879700856880) (lf 1729450434685042752) (lf 1729450434685042752)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 828739303156154380) (lf 9597689991)) (node (lf 131403384971431) (lf 138549404860494) (lf 8707755016679445807160) (lf 131403384971431)) (node (lf 128106595131529) (lf 1117015860944044072) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032745) (lf 135250333204598) (lf 8121032745) (lf 8121032745))) (node (node (lf 149538950201356) (lf 3342711) (lf 891790797451083790) (lf 149538950201356)) (node (lf 6936804533563976614036) (lf 783712102304301084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 663625) (lf 819750794927980590) (lf 663625) (lf 663625)) (node (lf 16577880275) (lf 792724804284579878) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312397) (lf 117660831105054) (lf 7674638250666331865110) (lf 10537312397)) (node (lf 516157) (lf 864786790262095902) (lf 516157) (lf 516157)) (node (lf 8120901719) (lf 1116991671688085556) (lf 8120901719) (lf 8120901719)) (node (lf 66528440164409) (lf 675621317093015572) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10920940896786848227366) (lf 100060793167926) (lf 8560226089090658467876) (lf 10920940896786848227366)) (node (lf 565315) (lf 954857684640038952) (lf 565315) (lf 565315)) (node (lf 6510288977) (lf 9298167925027583557696) (lf 6510288977) (lf 6510288977)) (node (lf 3457297) (lf 1062957273326649412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13422895236) (lf 3408207) (lf 5534689832924518449166) (lf 13422895236)) (node (lf 4362477615) (lf 1135024762163740739) (lf 9076897063737167347768) (lf 4362477615)) (node (lf 44535388872717) (lf 9297969755648862617644) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 738675560569667598) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704687637) (lf 89620666974236) (lf 675621313871790100) (lf 5704687637)) (node (lf 93696104730988573316399126) (lf 7379562406379015110684) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1744981) (lf 918829986730311726) (lf 1744981) (lf 1744981)) (node (lf 136905641320629) (lf 1062946279485440048) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15033958556) (lf 138549404860456) (lf 8560172038198548529174) (lf 15033958556)) (node (lf 1466539) (lf 1116991671687872542) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 9150449851752004452406) (lf 680011) (lf 680011)) (node (lf 136905708437736) (lf 82472499609622) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 59926403964941) (lf 918841539252813888) (lf 8560081975002093977638) (lf 59926403964941)) (node (lf 125907840344261) (lf 864790088797028392) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 954875276826361932) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 1099005861554978920) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597579) (lf 3440941) (lf 6493929530858903093260) (lf 1597579)) (node (lf 130304007577741) (lf 954873085252239432) (lf 7305793455477668479024) (lf 130304007577741)) (node (lf 1035945575462789314) (lf 1008911876090232872) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 1117015860944044110) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 3318163) (lf 7305649321597894688782) (lf 95118293049477)) (node (lf 3691421747) (lf 963856087935860764) (lf 1108013059601662040) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 918828887218683948) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 85222083985428) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 47832447049751) (lf 1116978477548462108) (lf 7231952420594004721684) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 9298113862040845713436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 7379517383576880857140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 1071971070926241872) (lf 2023543) (lf 2023543))) (node (node (lf 1026919682161262724) (lf 864786790463569966) (lf 7674593222366639472676) (lf 1026919682161262724)) (node (lf 12685058205) (lf 963880277192015902) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 9150539923744552026166) (lf 6241820701) (lf 6241820701)) (node (lf 15973728446) (lf 891803994811842598) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 9076536751577721241612) (lf 11074117765)) (node (lf 91276186993368266130636814) (lf 1135019267223158860) (lf 8707908134668730171440) (lf 91276186993368266130636814)) (node (lf 99135754527527676485877828) (lf 116553870327848) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 90170356465700) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370723245044522893318) (lf 3408241) (lf 8707655914397899292686) (lf 81605370723245044522893318)) (node (lf 134702591025331) (lf 6641602571436743295004) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465229) (lf 9298276000423524368428) (lf 5436465229) (lf 5436465229)) (node (lf 893009) (lf 1098963531296833558) (lf 893009) (lf 893009))) (node (node (lf 153937533927446) (lf 109962102112286) (lf 7231862349700968775702) (lf 153937533927446)) (node (lf 8120705081) (lf 783720896249823262) (lf 8120705081) (lf 8120705081)) (node (lf 1108007568553951430) (lf 7822320306140008218676) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 1062926487001071628) (lf 16577650871) (lf 16577650871))) (node (node (lf 1035927981061849222) (lf 954862087988478004) (lf 7674674287159932289060) (lf 1035927981061849222)) (node (lf 1564855) (lf 1117009263874179102) (lf 1564855) (lf 1564855)) (node (lf 6510338127) (lf 7822338327135587500096) (lf 6510338127) (lf 6510338127)) (node (lf 3227907) (lf 882806691161735224) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 882782498684698636) (lf 10134610055)) (node (lf 131403384938639) (lf 963886874261880899) (lf 8560226100085774745656) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 7084333445201925619756) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899593) (lf 738675560435449868) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1543675923) (lf 3219847) (lf 8707800029585975410702) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 7084360458003596869660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027423944) (lf 9297978763947629002798) (lf 14027423944) (lf 14027423944)) (node (lf 2007157) (lf 936839992360697894) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 136352529055774) (lf 8781442895090918227990) (lf 121506572181645)) (node (lf 516139) (lf 963865983540641822) (lf 516139) (lf 516139)) (node (lf 5973385289) (lf 9150539922645040398388) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077785) (lf 828743704423890964) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154468875) (lf 963870386754863158) (lf 9076734923155465437220) (lf 3154468875)) (node (lf 1614019) (lf 1135001672419213352) (lf 1614019) (lf 1614019)) (node (lf 123709958095056) (lf 954873077803106376) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408153) (lf 1044943974328762438) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13624254603) (lf 3391829) (lf 666610816082149390) (lf 13624254603)) (node (lf 3288703017) (lf 1135030262339436640) (lf 1044942872669519940) (lf 3288703017)) (node (lf 100344237589254090412032012) (lf 8264961094718503436332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501005) (lf 882790748645785614) (lf 8389501005) (lf 8389501005))) (node (node (lf 117110136283283) (lf 810737553593761820) (lf 6493992585651732906004) (lf 117110136283283)) (node (lf 105015777091751) (lf 7896071240443822080028) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610133) (lf 9298077843139431333934) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028069) (lf 101165472350264) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351843) (lf 864785697394393132) (lf 936831191771381782) (lf 1351843)) (node (lf 1548349) (lf 918834384642424862) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 7896107283534492270646) (lf 1810635) (lf 1810635)) (node (lf 136905708339384) (lf 1098960781578240022) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 59926403915789) (lf 954868685058244672) (lf 7674674288259443916838) (lf 59926403915789)) (node (lf 117111747289221) (lf 1008905279020367912) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 1135019264605536332) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 1099009160089862254) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1106053) (lf 3309861) (lf 7674485122781442850828) (lf 1106053)) (node (lf 97318390292645) (lf 1008911876090257472) (lf 8560226090190170095654) (lf 97318390292645)) (node (lf 8412670172895966150788) (lf 918834384642424872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 9298122895628379537484) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3408215) (lf 7305586271203111387150) (lf 1155085)) (node (lf 4362477609) (lf 1135043458626453624) (lf 8707800060372300988486) (lf 4362477609)) (node (lf 130305886871749) (lf 864785691690139692) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 85221681332238) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 810733704834072708) (lf 900809546141335580) (lf 738671708655091732) (lf 810733704834072708)) (node (lf 135802102669463) (lf 8265042150715703230492) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726246480931749908) (lf 1135002771931119662) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641074869) (lf 107762542116932) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29140078370853) (lf 107213927071788) (lf 1062931982679998486) (lf 29140078370853)) (node (lf 4094074925) (lf 1116992771199516702) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 7896125297933001785398) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 882795696045457444) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1409392645) (lf 3506479) (lf 6125057699778824273932) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 1135017070347386952) (lf 8707755012281399296048) (lf 8707655931444491223180)) (node (lf 1646665) (lf 954873077803057192) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 9150593983432754987092) (lf 15369543845) (lf 15369543845))) (node (node (lf 918820095354028164) (lf 3490145) (lf 9002749776382260445198) (lf 918820095354028164)) (node (lf 16308953267) (lf 810733698323644444) (lf 9076870070726705397868) (lf 16308953267)) (node (lf 61028331806735) (lf 963864884029276204) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040911023) (lf 792716001010737174) (lf 16040911023) (lf 16040911023))) (node (node (lf 117659959222418) (lf 10939072542) (lf 7674728321559367811092) (lf 117659959222418)) (node (lf 3825655861) (lf 98959536488478) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 9150404814656219037748) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775538391) (lf 1099008061853302892) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 56628003282983) (lf 1008913530592428078) (lf 7231916400593078714404) (lf 56628003282983)) (node (lf 1564735) (lf 963882476215304222) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 9150593966940080570422) (lf 15101305037) (lf 15101305037)) (node (lf 1024097) (lf 1098969577671262246) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1105927) (lf 3547567) (lf 792710506137124876) (lf 1105927)) (node (lf 97318524510351) (lf 116561319460942) (lf 9076861030542101807152) (lf 97318524510351)) (node (lf 128106595147973) (lf 963886874261880872) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 108862054137926) (lf 16040911047) (lf 16040911047))) (node (node (lf 11678113926) (lf 3277173) (lf 8560117990604973473806) (lf 11678113926)) (node (lf 103916265447573) (lf 7895981168451274506268) (lf 103916265447573) (lf 103916265447573)) (node (lf 663631) (lf 7822230230848925761582) (lf 663631) (lf 663631)) (node (lf 663601) (lf 882795697320525860) (lf 663601) (lf 663601))) (node (node (lf 1269907) (lf 10939383838) (lf 8707601875600417259542) (lf 1269907)) (node (lf 136902151184565) (lf 954857684640038942) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076798001593970114710) (lf 7896125296833490157620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393817) (lf 747675612596191246) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 31339370061863) (lf 1116991671687995444) (lf 7674728330355460833316) (lf 31339370061863)) (node (lf 106115691389105) (lf 1117015860944044062) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321431) (lf 954868679756595264) (lf 15101321431) (lf 15101321431)) (node (lf 3482023) (lf 1062950676256882744) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 3539273) (lf 1044912086343942156) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 1117009268907638868) (lf 1062950674377670712) (lf 8781505959783715618958)) (node (lf 5302231115) (lf 9150368781461153497132) (lf 5302231115) (lf 5302231115)) (node (lf 136355080093896) (lf 936833944040112140) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 12013723795) (lf 3506557) (lf 1107963581578280974) (lf 12013723795)) (node (lf 65424767508519) (lf 9297969746852769595420) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 7896071250339426730030) (lf 5839167571) (lf 5839167571)) (node (lf 112434676557187077582389332) (lf 1107976778201088038) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10551960982613777399822) (lf 98966985670696) (lf 7674674279463350894614) (lf 10551960982613777399822)) (node (lf 1564861) (lf 864790088797028382) (lf 1564861) (lf 1564861)) (node (lf 103972048137830297584173128) (lf 9298167918430513791028) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8120901689) (lf 738672811387944982) (lf 8120901689) (lf 8120901689))) (node (node (lf 15772000427) (lf 1116992771199623222) (lf 9003074047650059616292) (lf 15772000427)) (node (lf 46734412161093) (lf 95662746484776) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 7896161336625625464904) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 1062963870396416080) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 6493920523659648335884) (lf 1597573)) (node (lf 130303739125925) (lf 1135012670153392192) (lf 7231952435987167510576) (lf 130303739125925)) (node (lf 98530627489893313900199942) (lf 1116992771199516712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564549) (lf 963886874261880910) (lf 7852564549) (lf 7852564549))) (node (node (lf 3020136461) (lf 3211609) (lf 8707538820807587446798) (lf 3020136461)) (node (lf 106114751783085) (lf 810733698323562524) (lf 1062963868517204048) (lf 106114751783085)) (node (lf 130306155323533) (lf 9150449846254446313516) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 698140415546802196) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957683957892) (lf 89620667285532) (lf 6494001592850987663380) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 7896125283639350624284) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206597) (lf 8265105211006091182126) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 108862053744710) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88255274414891845003001860) (lf 1008913530458210348) (lf 8781695096670051434518) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 105558351282206) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 954863182198456374) (lf 1810525) (lf 1810525)) (node (lf 139104597278908) (lf 1044925282631090212) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 7305649320498383061004) (lf 4630683653)) (node (lf 1433647) (lf 954875282128011340) (lf 8560226095687728234544) (lf 1433647)) (node (lf 48933703852103) (lf 1135017065582231592) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 9298167937122211463254) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828892453707908) (lf 3309923) (lf 7674593210272011567118) (lf 918828892453707908)) (node (lf 64325255864357) (lf 918820090991149084) (lf 64325255864357) (lf 64325255864357)) (node (lf 100948774286038799349235726) (lf 7896161321232462676012) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449944145) (lf 882790749182656534) (lf 7449944145) (lf 7449944145))) (node (node (lf 3825393685) (lf 98966985670686) (lf 1062930883168370708) (lf 3825393685)) (node (lf 66524279136297) (lf 112155286634526) (lf 66524279136297) (lf 66524279136297)) (node (lf 103366625961301253300994070) (lf 864790089736650804) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775440087) (lf 675616919046504460) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88859811120682653817520134) (lf 819754099167117364) (lf 8560081973902582349860) (lf 88859811120682653817520134)) (node (lf 4228309039) (lf 116553870327838) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 900825483825446976) (lf 16980353237) (lf 16980353237)) (node (lf 991297) (lf 891809492369981488) (lf 991297) (lf 991297)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 9076590794773249785868) (lf 2617434119)) (node (lf 131403519221927) (lf 123151745400899) (lf 9002893914660080746552) (lf 131403519221927)) (node (lf 128106595147913) (lf 1008923970718318632) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 129752775065708) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436219407) (lf 3252619) (lf 9076626824669780443150) (lf 5436219407)) (node (lf 134702591025301) (lf 6641611578635998052380) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 7084369475098456277038) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 1044925283906158628) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164980977407000588) (lf 116561319460894) (lf 6789194535126662774806) (lf 10478164980977407000588)) (node (lf 136351858475188) (lf 1135001672419213342) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526963769431) (lf 954862082686828596) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147449) (lf 78074453098510) (lf 8121147449) (lf 8121147449))) (node (node (lf 57727649128485) (lf 864791188510081078) (lf 891802892078989348) (lf 57727649128485)) (node (lf 12953559217) (lf 864785690750451752) (lf 12953559217) (lf 12953559217)) (node (lf 6510338137) (lf 9150548936441364922432) (lf 6510338137) (lf 6510338137)) (node (lf 3375377) (lf 936856483760046148) (lf 3375377) (lf 3375377)))) (node (node (node (lf 109960357789828) (lf 3457357) (lf 9003056020057410568204) (lf 109960357789828)) (node (lf 3288719405) (lf 1117010363385823299) (lf 9003056044246666379320) (lf 3288719405)) (node (lf 1053954476615417994) (lf 7896017206044386557996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 698139315632504846) (lf 15906726091) (lf 15906726091))) (node (node (lf 1946329107) (lf 109962102112323) (lf 6493929535256949604372) (lf 1946329107)) (node (lf 93696104730989123407855638) (lf 7896026204447548293148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 7822320302841473335342) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187076642734132) (lf 936845489918836784) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1835164) (lf 10939383848) (lf 8781478923887937257494) (lf 1835164)) (node (lf 1564851) (lf 954862082686615582) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 864791189248278582) (lf 1007709) (lf 1007709)) (node (lf 136905775554745) (lf 882787999464062998) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8633859947400709554314) (lf 900827140743299136) (lf 7305703377987562766374) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 1116988373152940072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 9298122893429356281928) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 134149546344536) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 666609716570521612) (lf 1597575)) (node (lf 130304007577765) (lf 109956397858883) (lf 8560118009296671146032) (lf 130304007577765)) (node (lf 127008023060679) (lf 105558351282216) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 1008923970718318670) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 3440987) (lf 6493992582353198022670) (lf 95118293049483)) (node (lf 12886352046) (lf 918820090991067164) (lf 9076861048134287851600) (lf 12886352046)) (node (lf 8707854109071898132676) (lf 8265042159511796252716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 828747553519894548) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3691241495) (lf 963859940924637212) (lf 792714904183635988) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 1116978477548552220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 9298167915131978907694) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150688575524852891828) (lf 114355115524123) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 810742502000967812) (lf 1135001675037114412) (lf 6789149506826970382372) (lf 810742502000967812)) (node (lf 12953559197) (lf 1135012667535654942) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 1135007169977630774) (lf 6510321693) (lf 6510321693)) (node (lf 16510730462) (lf 792724803009511462) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 11074084997) (lf 3473719) (lf 8707601870102859120652) (lf 11074084997)) (node (lf 61026184060943) (lf 1008918473160097859) (lf 1062946276331159600) (lf 61026184060943)) (node (lf 57729796874309) (lf 1008918473160097832) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 85221681725454) (lf 7986798663) (lf 7986798663))) (node (node (lf 5301854223) (lf 3244397) (lf 7674638246268285353998) (lf 5301854223)) (node (lf 93091568007182266614972436) (lf 1116978477548240924) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1712209) (lf 9150548925446248644652) (lf 1712209) (lf 1712209)) (node (lf 7449747505) (lf 1044920335768289302) (lf 7449747505) (lf 7449747505))) (node (node (lf 153935386165268) (lf 107214597963806) (lf 6125057705276382412822) (lf 153935386165268)) (node (lf 3825639465) (lf 123151745089566) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 9298023803242437673012) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 936825697434468364) (lf 16577880247) (lf 16577880247))) (node (node (lf 819750800901554310) (lf 98966985883700) (lf 9076590807967389319204) (lf 819750800901554310)) (node (lf 12953575599) (lf 138546787237918) (lf 12953575599) (lf 12953575599)) (node (lf 16980353181) (lf 9150485886046581620800) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 1062946278210371632) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 8560117989505461846028) (lf 10134560903)) (node (lf 131403384971407) (lf 138546787237955) (lf 9002902921859335503928) (lf 131403384971407)) (node (lf 128107132035209) (lf 1135030259721961512) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047028777) (lf 698136016963354636) (lf 7047028777) (lf 7047028777))) (node (node (lf 1225023082331226124) (lf 3424633) (lf 9076689875064563744782) (lf 1225023082331226124)) (node (lf 9002857885867424759972) (lf 7895990175650529263644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794705) (lf 7896026214343152943150) (lf 794705) (lf 794705)) (node (lf 16577880243) (lf 828753601303609382) (lf 16577880243) (lf 16577880243))) (node (node (lf 12684861589) (lf 123151745310750) (lf 792716003695263766) (lf 12684861589)) (node (lf 499763) (lf 918829986595848222) (lf 499763) (lf 499763)) (node (lf 53332287332425) (lf 1135006070466002996) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121131113) (lf 738671711876317204) (lf 8121131113) (lf 8121131113))) (node (node (lf 10920940896786848227364) (lf 107214598160438) (lf 8707800041680603316260) (lf 10920940896786848227364)) (node (lf 581699) (lf 963864884028997672) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 9298276011418640646208) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490065) (lf 1098986070345678916) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1006739467) (lf 3457359) (lf 6051198666989325418510) (lf 1006739467)) (node (lf 4362477615) (lf 1135024766928781398) (lf 891820484265033796) (lf 4362477615)) (node (lf 59928820162573) (lf 7084369473998944649260) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 747682759824424974) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 774708756574732316) (lf 8559964871516177481748) (lf 46732801187861)) (node (lf 101717107957927) (lf 7527136358968959959068) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135158341) (lf 7822338317239982850094) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 1071953478740197424) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 303139) (lf 783720904101576748) (lf 8707745990788493377558) (lf 303139)) (node (lf 1466523) (lf 1135006070465789982) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 9298023804341949300790) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521933496) (lf 1044917586049695766) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 26941055082509) (lf 105564055650368) (lf 8707655927592038826022) (lf 26941055082509)) (node (lf 125908377215173) (lf 900818886352863272) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 963882476215320652) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 1108013060809736296) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335443) (lf 3457325) (lf 6789077436038792790028) (lf 1335443)) (node (lf 130304812884133) (lf 963880284506996808) (lf 7674728336952530599984) (lf 130304812884133)) (node (lf 963880284776317062) (lf 1116998268757737512) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676933) (lf 1135030259721961550) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 3375457) (lf 7674584203072756809742) (lf 112710479093893)) (node (lf 12282405043) (lf 1116978477548159004) (lf 1108015258624950360) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 7896125292435443646508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1044920335634071572) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 1116999920441557020) (lf 7305739396888977145876) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 9150548916650155622428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 7527091336166825705524) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440148023) (lf 127553751547992) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8412526040113556504708) (lf 918841538044854318) (lf 747687704002871332) (lf 8412526040113556504708)) (node (lf 16980091061) (lf 1117002666804314142) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 9298113876334496874550) (lf 8389369933) (lf 8389369933)) (node (lf 135255903944894) (lf 936839991085629478) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 6494001588452941152268) (lf 13221601413)) (node (lf 91277957880799342247591950) (lf 1135019264605519939) (lf 8781695110963702595632) (lf 91277957880799342247591950)) (node (lf 12101460473106039095364) (lf 117653516173352) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577798375) (lf 91269868093478) (lf 16577798375) (lf 16577798375))) (node (node (lf 95667109314694) (lf 3457393) (lf 8781442890692871716878) (lf 95667109314694)) (node (lf 99517816152213) (lf 6715389547731715719196) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 6715425586424339398702) (lf 5436465225) (lf 5436465225)) (node (lf 892977) (lf 1107970730551590934) (lf 892977) (lf 892977))) (node (node (lf 153937533927444) (lf 109955995164702) (lf 7305649325995941199894) (lf 153937533927444)) (node (lf 8120639529) (lf 810742494416699422) (lf 8120639529) (lf 8120639529)) (node (lf 999917328870719638) (lf 8265042163909842763828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 1098955284020101132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8486322024707295297670) (lf 954870335466537012) (lf 828752497295687716) (lf 8486322024707295297670)) (node (lf 1564847) (lf 1135023662652096542) (lf 1564847) (lf 1564847)) (node (lf 6510338079) (lf 7896125303430559924288) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 891813890416492600) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 8560181039900245147660) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 963886881576763476) (lf 8707800052675719594040) (lf 7010555477762724118670)) (node (lf 1044945627757707400) (lf 7527055302971760164908) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129425608) (lf 747682759690207244) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5570224147) (lf 3391869) (lf 9076734911060837531662) (lf 5570224147)) (node (lf 9002857885867424645268) (lf 7379508363183486566428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15034097868) (lf 7379562416274619760686) (lf 15034097868) (lf 15034097868)) (node (lf 68727597867093) (lf 91269867700262) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8117414155484147122316) (lf 138549404860446) (lf 9002803823975835500566) (lf 8117414155484147122316)) (node (lf 1007679) (lf 1008901980485435422) (lf 1007679) (lf 1007679)) (node (lf 8120901717) (lf 9298113875234985246772) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 891794099207192596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7181033515) (lf 963870381587324982) (lf 1044925280483475492) (lf 7181033515)) (node (lf 1630403) (lf 819750793317302312) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 963880277192065096) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 1062958372838277190) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11476787339) (lf 3424597) (lf 6051207674188580175886) (lf 11476787339)) (node (lf 3288703017) (lf 1135030259721961539) (lf 1062957271447437380) (lf 3288703017)) (node (lf 100344827939109294114947084) (lf 9150404810258172526636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389500973) (lf 891797947900542990) (lf 8389500973) (lf 8389500973))) (node (node (lf 99516339626117) (lf 819744752848519196) (lf 6789140490831622602772) (lf 99516339626117)) (node (lf 105015777091735) (lf 9150449837458353291292) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 954858784151945262) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 1044936279022436408) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1368227) (lf 900814494413422636) (lf 8560226081394077073430) (lf 1368227)) (node (lf 4362575925) (lf 100060793061406) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 8265042165009354391606) (lf 1810587) (lf 1810587)) (node (lf 136905574121656) (lf 1107967980832997398) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 90671650296583557193433100) (lf 954868679756505152) (lf 828753596807315494) (lf 90671650296583557193433100)) (node (lf 8412670172896167502018) (lf 1116991671687872552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 7896161338824648720460) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 5534662810227242549260) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1138821) (lf 3326245) (lf 639588118806249484) (lf 1138821)) (node (lf 97318390292621) (lf 1116998271643877440) (lf 1044926379995103270) (lf 97318390292621)) (node (lf 1630279) (lf 100060793061416) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 9150593979034708475980) (lf 7047258181) (lf 7047258181))) (node (node (lf 1946263563) (lf 3424599) (lf 7674521152677973508110) (lf 1946263563)) (node (lf 4362477609) (lf 85764591566876) (lf 9076734941847163109446) (lf 4362477609)) (node (lf 112713566560397) (lf 7822284272944942678060) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 1044920335231418382) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954848892909928580) (lf 900827138327379996) (lf 8560027921910960783380) (lf 954848892909928580)) (node (lf 100617327796375) (lf 9150485866255372320796) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 8265096203806836424750) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 1044942876092203076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 24741763391493) (lf 954857689941966892) (lf 1071939182068957206) (lf 24741763391493)) (node (lf 4094074909) (lf 1135007169977434142) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 8265060179407863906358) (lf 1728667) (lf 1728667)) (node (lf 139104664527037) (lf 891802895300214820) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483134469) (lf 3522863) (lf 6493992581253686394892) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 112161125417036) (lf 9002902917461288992816) (lf 8707709976289488486540)) (node (lf 44535120453701) (lf 963880277192015912) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 9298167936022699835476) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891447050372) (lf 3514795) (lf 9076536752677232869390) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 819740897712603164) (lf 9076897092324469669996) (lf 8929043885775664726162)) (node (lf 43435743043599) (lf 1008900880974069804) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407344877742) (lf 792718756635082774) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963870385950048390) (lf 94568939094046) (lf 8560172037099036901396) (lf 963870385950048390)) (node (lf 35737953558569) (lf 100059182333982) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426915254295) (lf 9297978767246163886132) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130791) (lf 1108015261108060268) (lf 16712130791) (lf 16712130791))) (node (node (lf 30239321546759) (lf 1116988376039227438) (lf 7305703376888051138596) (lf 30239321546759)) (node (lf 4362592311) (lf 1008918473160097822) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 9298167919530025418806) (lf 16980386013) (lf 16980386013)) (node (lf 1024065) (lf 1107976776926019622) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 8560081960708442816524) (lf 1543626759)) (node (lf 131403519221931) (lf 117658683621454) (lf 7674728341350577111096) (lf 131403519221931)) (node (lf 110514274869385) (lf 1008922871206674472) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 114359612276816) (lf 16040911015) (lf 16040911015))) (node (node (lf 95667109314694) (lf 3309941) (lf 8707691943194918322190) (lf 95667109314694)) (node (lf 134702859493557) (lf 8264916049926136627228) (lf 134702859493557) (lf 134702859493557)) (node (lf 5436448841) (lf 7896017207143898185774) (lf 5436448841) (lf 5436448841)) (node (lf 13577299093589848621104) (lf 891802896575283236) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1269899) (lf 5235040286) (lf 6494001593950499291158) (lf 1269899)) (node (lf 105565532897460) (lf 963864884028997662) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348821) (lf 8265060178308352278580) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440393785) (lf 792711608869978126) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 57727649128487) (lf 1135006073083625524) (lf 882795692824231972) (lf 57727649128487)) (node (lf 12953575609) (lf 1135030259721961502) (lf 12953575609) (lf 12953575609)) (node (lf 1843423) (lf 963875879145553984) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 1071957875511640120) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 1062926485121859596) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 1135023665269669972) (lf 1098979471933505592) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 7084360466799689891884) (lf 15772262603) (lf 15772262603)) (node (lf 136355080077512) (lf 85221547114508) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 14161436819) (lf 3539325) (lf 9003056021156922195982) (lf 14161436819)) (node (lf 65424633159703) (lf 7379517370382741323804) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 9150449847353957941294) (lf 14430150867) (lf 14430150867)) (node (lf 112434676557187077582389300) (lf 828759098861748272) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 86441664369572064459407374) (lf 105564055535656) (lf 828744800714293270) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 900818886352863262) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 9298276004821570879540) (lf 778333) (lf 778333)) (node (lf 66527500640313) (lf 747680010642702358) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745452171) (lf 1135007172595253302) (lf 9076861023945032040484) (lf 11745452171)) (node (lf 97926681115943860034904130) (lf 954858784151683112) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 8265096218100487585864) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 1071971069651173456) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 6789068428839538032652) (lf 1138823)) (node (lf 130303739125901) (lf 1135012667535679552) (lf 7305739412282139934768) (lf 130303739125901)) (node (lf 98531217785703672605851654) (lf 1135007169977434152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 1008922871206674510) (lf 7852564517) (lf 7852564517))) (node (node (lf 5167620109) (lf 3277145) (lf 9002686725987477143566) (lf 5167620109)) (node (lf 105564995961004) (lf 819740897712521244) (lf 1071971067906162768) (lf 105564995961004)) (node (lf 130306960629957) (lf 9298023798844391161900) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 738675560972320788) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087519248516) (lf 85767142006812) (lf 6789149498030877360148) (lf 954862087519248516)) (node (lf 135802505322663) (lf 9150503880653881835548) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330671253) (lf 9150548926545760272430) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 1044943975603830854) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88255274414894044026257412) (lf 1116987276527599660) (lf 9003056025554968707094) (lf 88255274414894044026257412)) (node (lf 8389107741) (lf 954868679756480542) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 963870381587415094) (lf 6510321749) (lf 6510321749)) (node (lf 139104060407996) (lf 1062939681140604964) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 7674584201973245181964) (lf 4630814725)) (node (lf 26941189349415) (lf 954875276826345539) (lf 8707800048277673082928) (lf 26941189349415)) (node (lf 57729796874311) (lf 112155421147176) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 9298276023513268551766) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3178857) (lf 6789194530728616263694) (lf 1171471)) (node (lf 64324987297813) (lf 85767141785628) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364581849158054887438) (lf 8265096202707324796972) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449944113) (lf 891797948437413910) (lf 7449944113) (lf 7449944113))) (node (node (lf 5972877333) (lf 107214463729694) (lf 1098959680724205588) (lf 5972877333)) (node (lf 8120639543) (lf 5234819102) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 7822284277342989189172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775440055) (lf 747674513084563468) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88859811120685952352403462) (lf 864790095440904244) (lf 8707655926492527198244) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 117653516173342) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 7822320312737077985344) (lf 14832803997) (lf 14832803997)) (node (lf 8120967233) (lf 936845488643768368) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 7231952416195958210572) (lf 4764917767)) (node (lf 131404458762415) (lf 136347495546947) (lf 891813887195267128) (lf 131404458762415)) (node (lf 128107132035269) (lf 1117010363385823272) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 130852286693486) (lf 1908841) (lf 1908841))) (node (node (lf 5436219405) (lf 3277175) (lf 7674728318260832927758) (lf 5436219405)) (node (lf 103915996881045) (lf 6715398554930970476572) (lf 103915996881045) (lf 103915996881045)) (node (lf 663629) (lf 7379517380278345973806) (lf 663629) (lf 663629)) (node (lf 16443662547) (lf 1062939682415673380) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478164998020038606868) (lf 117658683621406) (lf 7231916392896497319958) (lf 10478164998020038606868)) (node (lf 136352328261814) (lf 810743593928343582) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288983) (lf 963869282075787316) (lf 6510288983) (lf 6510288983)) (node (lf 66528440295513) (lf 1044913188003184654) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 57728185999397) (lf 918834390481076278) (lf 8560181053094384680996) (lf 57728185999397)) (node (lf 12953526449) (lf 900814488306286632) (lf 12953526449) (lf 12953526449)) (node (lf 6510321753) (lf 9298122889031309770816) (lf 6510321753) (lf 6510321753)) (node (lf 3408145) (lf 107761267048516) (lf 3408145) (lf 3408145)))) (node (node (node (lf 109960357789828) (lf 3539277) (lf 9003074034455920082956) (lf 109960357789828)) (node (lf 3288719401) (lf 1117010368419266646) (lf 9076843020541638803512) (lf 3288719401)) (node (lf 1679437) (lf 8264952087519248678956) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 698140415144149006) (lf 15906726059) (lf 15906726059))) (node (node (lf 3557007381) (lf 89620666892316) (lf 6789077440436839301140) (lf 3557007381)) (node (lf 93696104703966975552176150) (lf 9150404801462079504412) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 9150485876150976970798) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028083) (lf 96767425839152) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15033958556) (lf 123158389325864) (lf 9076626829067826954262) (lf 15033958556)) (node (lf 1564843) (lf 963869282075574302) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 7822284278442500816950) (lf 778315) (lf 778315)) (node (lf 136905775456441) (lf 891795198718820374) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1417261) (lf 918839888039215168) (lf 7674638259462424887334) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 1135002771930857512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 9150593976835685220424) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 135249057988696) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 8707529812508821061644) (lf 1204363)) (node (lf 103915728511117) (lf 109964249645128) (lf 8707691961886615994416) (lf 103915728511117)) (node (lf 118210990497927) (lf 954868679756480552) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 1117010363385823310) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 3473755) (lf 6789140487533087719438) (lf 112710479093899)) (node (lf 12886352044) (lf 85767141703708) (lf 1062977062656868440) (lf 12886352044)) (node (lf 8117504253868195217548) (lf 9150485875051465343020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 882790749048438804) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5838725143) (lf 963856087936163868) (lf 8560081965106489327636) (lf 5838725143)) (node (lf 9076653869361651925142) (lf 1134992876326469660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 9298276001523035996206) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 114357464399952) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1026919682631049378) (lf 810743601377476654) (lf 7231871364596804927524) (lf 1026919682631049378)) (node (lf 16980123837) (lf 918844280247222302) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 7896161326730020814902) (lf 6241820749) (lf 6241820749)) (node (lf 16510730430) (lf 828753600028540966) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 8781388846397831544844) (lf 13221568645)) (node (lf 25841409253391) (lf 1008918479804039244) (lf 1098975073886994480) (lf 25841409253391)) (node (lf 57730333745221) (lf 1117004865827602472) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 85222084378644) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301985295) (lf 3285391) (lf 792711605648752654) (lf 5301985295)) (node (lf 101716973740197) (lf 1134992876326158364) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412365) (lf 9150593961442522431532) (lf 53331750412365) (lf 53331750412365)) (node (lf 893033) (lf 1062934734277804054) (lf 893033) (lf 893033))) (node (node (lf 153937533648916) (lf 105564055535646) (lf 6493992586751244533782) (lf 153937533648916)) (node (lf 8120639541) (lf 136347495235614) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 7527172400960118521908) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 76974941470732) (lf 16577781975) (lf 16577781975))) (node (node (lf 1035927981531652258) (lf 98961281540148) (lf 7231952429390097743908) (lf 1035927981531652258)) (node (lf 1581247) (lf 963886874261880862) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 9298059838636526469184) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 1071953477465129008) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 8707691942095406694412) (lf 11208302727)) (node (lf 105015105872015) (lf 138551552344142) (lf 9076689898154307928120) (lf 105015105872015)) (node (lf 1044949476249747652) (lf 1135043453861691432) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807751456828358694338600) (lf 698139315498287116) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 149538950479886) (lf 3449251) (lf 936826793724870670) (lf 149538950479886)) (node (lf 9002857885867424759956) (lf 9150368772665060474908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 8264961095818015064110) (lf 123709085556937) (lf 123709085556937)) (node (lf 16309182643) (lf 882796796832153638) (lf 16309182643) (lf 16309182643))) (node (node (lf 14832345229) (lf 136350381572126) (lf 8560081966206000955414) (lf 14832345229)) (node (lf 499755) (lf 95662746484766) (lf 499755) (lf 499755)) (node (lf 66526963769429) (lf 7896161325630509187124) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131097) (lf 747678911131074580) (lf 8121131097) (lf 8121131097))) (node (node (lf 1400875) (lf 954863187500105782) (lf 8781587017975575740452) (lf 1400875)) (node (lf 614467) (lf 1008900880973791272) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 9150503904843137646664) (lf 15101321425) (lf 15101321425)) (node (lf 3522833) (lf 936857583271673926) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597722763) (lf 3539279) (lf 6789068429939049660430) (lf 9597722763)) (node (lf 401455) (lf 1117015863829921888) (lf 936856480538820676) (lf 401455)) (node (lf 59928551661581) (lf 7379517379178834346028) (lf 59928551661581) (lf 59928551661581)) (node (lf 1071986469458493610) (lf 792718756098211854) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516339626131) (lf 878296495806578716) (lf 8707538824106122330132) (lf 99516339626131)) (node (lf 101717107957911) (lf 864776895597117468) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610181) (lf 7896125293534955274286) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 1098975076504469552) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 319523) (lf 878297596391964716) (lf 7674737329858134196246) (lf 319523)) (node (lf 1400987) (lf 864791188308672542) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 7527172402059630149686) (lf 1827037) (lf 1827037)) (node (lf 136905708437688) (lf 1062931984559210518) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 59926672416805) (lf 105558351306816) (lf 9002803832771928522790) (lf 59926672416805)) (node (lf 117111478853765) (lf 918833285130780712) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 1008918473160114252) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 1099008060578234476) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597587) (lf 3506477) (lf 675616915825278988) (lf 1597587)) (node (lf 130303739076749) (lf 1117002666804314179) (lf 882802289893998640) (lf 130303739076749)) (node (lf 1035937878814244998) (lf 1135012667535654952) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 1135043453861691470) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3408225) (lf 738668410120208398) (lf 112711552835717)) (node (lf 12148170899) (lf 1134992876326076444) (lf 1108019656671527000) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 8265060173910305767468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960495) (lf 1062934734143586324) (lf 7449960495) (lf 7449960495))) (node (node (lf 118209782145159) (lf 1134996726765027356) (lf 828743701202665492) (lf 118209782145159)) (node (lf 1515577) (lf 9298122869240100470812) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 819754093462863924) (lf 1761367) (lf 1761367)) (node (lf 13798705064518622167126) (lf 129752774836312) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 1368103) (lf 95668451000366) (lf 8560036937906308562980) (lf 1368103)) (node (lf 12684992669) (lf 1135017065582231582) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 8265105215404137693238) (lf 6241755165) (lf 6241755165)) (node (lf 1024121) (lf 91268592631846) (lf 1024121) (lf 1024121)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 6789194529629104635916) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 1135019269370642508) (lf 9003056039848619868208) (lf 91277957943850287122169870)) (node (lf 12101532535098593321030) (lf 123151745400872) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15638257863) (lf 96767426232368) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597698182) (lf 3482023) (lf 9076590795872761413646) (lf 9597698182)) (node (lf 134702322573477) (lf 7084324429206577840156) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436465225) (lf 7084360467899201519662) (lf 5436465225) (lf 5436465225)) (node (lf 860241) (lf 747687708499165220) (lf 860241) (lf 860241))) (node (node (lf 237595) (lf 109964249595934) (lf 7674584207470803320854) (lf 237595)) (node (lf 106115288719541) (lf 864785690750451742) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 9150485879449511854132) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 666610819303374862) (lf 2039929) (lf 2039929))) (node (node (lf 26940786663461) (lf 963869287243235380) (lf 8560118002699601379364) (lf 26940786663461)) (node (lf 1581121) (lf 1008923970718318622) (lf 1581121) (lf 1581121)) (node (lf 6376054863) (lf 8265060184905422045248) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 936849886690279480) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3375433) (lf 936825694213242892) (lf 13355835527)) (node (lf 8781505959783715651750) (lf 1008922871206674499) (lf 8781587028970692018232) (lf 8781505959783715651750)) (node (lf 1044949476249747592) (lf 783720898397323308) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136355080093924) (lf 792718755963994124) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10134659219) (lf 3416479) (lf 1044913185855569934) (lf 10134659219)) (node (lf 1499191) (lf 7822230220953321111580) (lf 1499191) (lf 1499191)) (node (lf 15034097864) (lf 7527136368864564609070) (lf 15034097864) (lf 15034097864)) (node (lf 68727597867061) (lf 1044926383417786406) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10551816850382935736334) (lf 138546787147806) (lf 9076590800270807924758) (lf 10551816850382935736334)) (node (lf 417835) (lf 1116988373152940062) (lf 417835) (lf 417835)) (node (lf 6510288969) (lf 9150548929844295155764) (lf 6510288969) (lf 6510288969)) (node (lf 66528305946681) (lf 936830095480979476) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 90068884478223274941366282) (lf 963877534855512118) (lf 1062939679261392932) (lf 90068884478223274941366282)) (node (lf 1663171) (lf 864786790262095912) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 1008916274136858696) (lf 827459) (lf 827459)) (node (lf 3473689) (lf 1098987169857306694) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13624270987) (lf 3473749) (lf 6124994650483552600078) (lf 13624270987)) (node (lf 4362477613) (lf 1135030264486920288) (lf 1098986069003272260) (lf 4362477613)) (node (lf 114912724082885) (lf 9297978762848117375020) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 936826793187565582) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525670533) (lf 819740898585133084) (lf 7231862348601457147924) (lf 117108525670533)) (node (lf 135802505339063) (lf 900805692616146972) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 963865983540903982) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028021) (lf 1062950677531951160) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1400995) (lf 918828892922937388) (lf 8707800033984021921814) (lf 1400995)) (node (lf 4362575917) (lf 954863182198259742) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 9150485880549023481910) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 747687707224096804) (lf 1024123) (lf 1024123))) (node (node (lf 90673421184014633310388236) (lf 963875884313002048) (lf 8560118003799113007142) (lf 90673421184014633310388236)) (node (lf 7822338331541218279556) (lf 1135006070465789992) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 8265096220299510841420) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 6051171644292049518604) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1204357) (lf 3162407) (lf 5534689831825006821388) (lf 1204357)) (node (lf 130304007577771) (lf 1116998268757762112) (lf 8707908129171172032550) (lf 130304007577771)) (node (lf 47834058006599) (lf 954863182198259752) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 9298167931624653324364) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957888523) (lf 3473751) (lf 675618015336906766) (lf 24740957888523)) (node (lf 401449) (lf 774704900767727644) (lf 9076861042636729712710) (lf 401449)) (node (lf 130306155323589) (lf 7896071249239915102252) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 1062934733740933134) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087519248530) (lf 918820090991370268) (lf 8707601874500905631764) (lf 954862087519248530)) (node (lf 135801968418983) (lf 9298059818845317169180) (lf 135801968418983) (lf 135801968418983)) (node (lf 117112149942421) (lf 9150539919346505515054) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 1062957274601717828) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414894044227608610) (lf 963864884029186092) (lf 1098960780235833366) (lf 88255274414894044227608610)) (node (lf 8389107765) (lf 900825483422728222) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 9150503894947532996662) (lf 1663131) (lf 1663131)) (node (lf 139104597410012) (lf 936838891574001700) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 6789140486433576091660) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 112155421147203) (lf 9076689893756261417008) (lf 8707709974640019669132)) (node (lf 48933166964805) (lf 1008916274136809512) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 9298276022413756923988) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707914) (lf 3539297) (lf 6494001589552452780046) (lf 918828892453707914)) (node (lf 1482805) (lf 864776894657396764) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 1116987273641574444) (lf 61028197523471) (lf 61028197523471)) (node (lf 909421) (lf 792716006044074006) (lf 909421) (lf 909421))) (node (node (lf 117659959222406) (lf 107213926793246) (lf 8560226080294565445652) (lf 117659959222406)) (node (lf 4362543159) (lf 105557411561502) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 7379562419573154644020) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130775) (lf 639588122027474956) (lf 16712130775) (lf 16712130775))) (node (node (lf 88859811120685952419553314) (lf 1116988373153112110) (lf 7674638258362913259556) (lf 88859811120685952419553314)) (node (lf 4362592303) (lf 1117004865827602462) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 9298276005921082507318) (lf 15101304989) (lf 15101304989)) (node (lf 8389402689) (lf 828759097586679856) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 8707655913298387664908) (lf 2617368583)) (node (lf 105015240155303) (lf 117653516173379) (lf 882806687940509752) (lf 105015240155303)) (node (lf 128107132035271) (lf 1117009263874179112) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 10402988120) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288457229) (lf 3162487) (lf 8781478919489890746382) (lf 3288457229)) (node (lf 101716973625493) (lf 9150359765465805717532) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 9150395804158429397038) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 936838892849070116) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286173) (lf 116559171977246) (lf 6789149499130388987926) (lf 1286173)) (node (lf 1116998273120780468) (lf 1008900880973791262) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 5973401685) (lf 9150503893848021368884) (lf 5973401685) (lf 5973401685)) (node (lf 8121147497) (lf 828740405889007630) (lf 8121147497) (lf 8121147497))) (node (node (lf 57728185999399) (lf 864791188308672547) (lf 8707745998485074772004) (lf 57728185999399)) (node (lf 12953575601) (lf 1135043453861691422) (lf 12953575601) (lf 12953575601)) (node (lf 1827031) (lf 1116998268757852224) (lf 1827031) (lf 1827031)) (node (lf 3547567) (lf 1098979473275912248) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9195012228) (lf 3391821) (lf 1098955282677694476) (lf 9195012228)) (node (lf 1450033) (lf 1135023662652096579) (lf 1107986671322464312) (lf 1450033)) (node (lf 13758980235) (lf 7379508371979579588652) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1044920335097200652) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 9076861011850404134926) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 7527091322972686172188) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309199059) (lf 9298023799943902789678) (lf 16309199059) (lf 16309199059)) (node (lf 112434676557187077582258228) (lf 882802294390292528) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 15101075613) (lf 109962102112296) (lf 8560117995003019984918) (lf 15101075613)) (node (lf 1548459) (lf 918833285130780702) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 7379562420672666271798) (lf 761939) (lf 761939)) (node (lf 113643491687329514818043960) (lf 792716006916489238) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15772016811) (lf 1135007169977540662) (lf 6789194543922755797030) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 963865983540641832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 9298113886230101524552) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 127552476479576) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 7231790286609372577804) (lf 1204359)) (node (lf 103915728511141) (lf 918844288233209928) (lf 7674674293757002055728) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 900825483422728232) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1117009263874179150) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167751181) (lf 3359067) (lf 9076473702282449567758) (lf 5167751181)) (node (lf 11879694508) (lf 864776894657314844) (lf 1098992666073038928) (lf 11879694508)) (node (lf 121509793800333) (lf 7822320301741961707564) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 747682760227078164) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 954852741669879836) (lf 6789194534027151147028) (lf 1237015)) (node (lf 135801968320663) (lf 9298077833243826683932) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 9298122879135705120814) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 1062958374113345606) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99517413499013) (lf 1116987273641484332) (lf 9076861016248450646038) (lf 99517413499013)) (node (lf 12953559221) (lf 963875879145439262) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 1008906378532208694) (lf 6510321741) (lf 6510321741)) (node (lf 1139544861982818492) (lf 1098968478159634468) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 738667310608580620) (lf 9463472261)) (node (lf 26941189316623) (lf 963882476215304227) (lf 9002947953457562779696) (lf 26941189316623)) (node (lf 57730333745223) (lf 954875276826345512) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 9298276029010826690656) (lf 7449927751) (lf 7449927751))) (node (node (lf 3154239499) (lf 3211625) (lf 7231916388498450808846) (lf 3154239499)) (node (lf 93089501971846011145191444) (lf 954848888546983964) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465358) (lf 9150539918246993887276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909393) (lf 85222218203158) (lf 909393) (lf 909393))) (node (node (lf 5973155863) (lf 100066497314846) (lf 8707908119275567382548) (lf 5973155863)) (node (lf 35737953542185) (lf 116553870016542) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038389123694614) (lf 8265006135112823734324) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775308983) (lf 792710509358350348) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100617059360903) (lf 900818892459933748) (lf 8781442902787499622436) (lf 100617059360903)) (node (lf 4228243487) (lf 123151745400862) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 7896107289032050409536) (lf 16980353229) (lf 16980353229)) (node (lf 794689) (lf 96766150770736) (lf 794689) (lf 794689)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 7674674273965792755724) (lf 4765048839)) (node (lf 131403519221903) (lf 136352529055822) (lf 8560181064089500958776) (lf 131403519221903)) (node (lf 114912455598217) (lf 1135024762163740712) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032777) (lf 134150821576820) (lf 8121032777) (lf 8121032777))) (node (node (lf 149536802717708) (lf 3309943) (lf 7674737325460087685134) (lf 149536802717708)) (node (lf 134702322458773) (lf 7527055294175667142684) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 7527091332868290822190) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 1071946881670430756) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998020038606860) (lf 117653516083230) (lf 7305703369191469744150) (lf 10478164998020038606860)) (node (lf 136352328261812) (lf 819750793317302302) (lf 136352328261812) (lf 136352328261812)) (node (lf 5973401673) (lf 1008905279020580916) (lf 5973401673) (lf 5973401673)) (node (lf 66528440295481) (lf 1098956383531728910) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 57728186064937) (lf 100066497511478) (lf 936838888352776228) (lf 57728186064937)) (node (lf 869299194305118384) (lf 918828887084204072) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510321745) (lf 9150593972437638709312) (lf 6510321745) (lf 6510321745)) (node (lf 3440913) (lf 1044942874817134660) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13422895238) (lf 3359055) (lf 9076861010750892507148) (lf 13422895238)) (node (lf 3288719401) (lf 1135024764781297750) (lf 9076861034940148318264) (lf 3288719401)) (node (lf 59928820162629) (lf 9150395803058917769260) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 675618017685717006) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704491029) (lf 85766403506204) (lf 7231799298206673846292) (lf 5704491029)) (node (lf 93696104730989123407757334) (lf 9297978754052024352796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929188018558074372242) (lf 9298059828740921819182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320661) (lf 1044931880975925296) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1835200) (lf 136350381572136) (lf 882787996242837526) (lf 1835200)) (node (lf 1564827) (lf 1008905279020367902) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 7896071254737473241142) (lf 1007711) (lf 1007711)) (node (lf 136905641238713) (lf 936831194992607254) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 24741897609229) (lf 918839882200670272) (lf 792724799788285990) (lf 24741897609229)) (node (lf 117111747322053) (lf 819754091852234792) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 9298276015816687157320) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 1062977064535949416) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335435) (lf 3391789) (lf 6051207673089068548108) (lf 1335435)) (node (lf 130304812916909) (lf 954873077803057219) (lf 9002839867066505691184) (lf 130304812916909)) (node (lf 127008023044231) (lf 963875879145439272) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 1135024762163740750) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3539291) (lf 7231862345302922264590) (lf 112711552835723)) (node (lf 1466419) (lf 954848888546902044) (lf 1099005860212703320) (lf 1466419)) (node (lf 8707800064226900869260) (lf 9298059827641410191404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 891797948303196180) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5838921751) (lf 1008892084880957468) (lf 8707655917696434176020) (lf 5838921751)) (node (lf 9076626847213796245654) (lf 9150539909450900865052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 7084369478396991160372) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040562678857908) (lf 1062963871671484496) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1026915284114751620) (lf 864786796906020910) (lf 7305658340891777351716) (lf 1026915284114751620)) (node (lf 12685058221) (lf 954873077803057182) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 8265096208204882935862) (lf 8389369941) (lf 8389369941)) (node (lf 16510599358) (lf 882796795557085222) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 9002749775282748817420) (lf 10000375941)) (node (lf 61026049777679) (lf 1117004865827602499) (lf 1107982273275953200) (lf 61026049777679)) (node (lf 57730333810761) (lf 1135019264605519912) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 85222218596374) (lf 6912794663) (lf 6912794663))) (node (node (lf 43433863667727) (lf 3375473) (lf 8560081961807954444302) (lf 43433863667727)) (node (lf 101716973740181) (lf 6420241642551826022428) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465229) (lf 9298167914032467279916) (lf 5436465229) (lf 5436465229)) (node (lf 7315726417) (lf 1071941933532561430) (lf 7315726417) (lf 7315726417))) (node (node (lf 1261056277933637652) (lf 105557613084702) (lf 6789140491931134230550) (lf 1261056277933637652)) (node (lf 4362543145) (lf 138546786926622) (lf 4362543145) (lf 4362543145)) (node (lf 135804116066455) (lf 900818886755680308) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 1044912088491556876) (lf 16577781943) (lf 16577781943))) (node (node (lf 1035923583015338118) (lf 107214463942708) (lf 7305739405685070168100) (lf 1035923583015338118)) (node (lf 12819292335) (lf 1008922871206674462) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 918839882334961728) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 1098975075229401136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 9002839847275296391180) (lf 13355786375)) (node (lf 131404458746023) (lf 963886879429279828) (lf 936849883469054008) (lf 131404458746023)) (node (lf 936859236700815496) (lf 6715398563727063498796) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835915977) (lf 698140415009931276) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 149538950479884) (lf 3187075) (lf 8560226076996030562318) (lf 149538950479884)) (node (lf 9002839869819446395028) (lf 9297942725255005323292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 9150404811357684154414) (lf 123159329734856) (lf 123159329734856)) (node (lf 1108019665060905138) (lf 891803996086911014) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 103914386137229) (lf 136347495456798) (lf 8707655918795945803798) (lf 103914386137229)) (node (lf 516147) (lf 954858784151683102) (lf 516147) (lf 516147)) (node (lf 6510288981) (lf 8265096207105371308084) (lf 6510288981) (lf 6510288981)) (node (lf 8121131065) (lf 792714907404861460) (lf 8121131065) (lf 8121131065))) (node (node (lf 3154485291) (lf 954863182198366262) (lf 9002947946860493013028) (lf 3154485291)) (node (lf 680003) (lf 1116987273641295912) (lf 680003) (lf 680003)) (node (lf 15101305041) (lf 9298077857433082495048) (lf 15101305041) (lf 15101305041)) (node (lf 3375385) (lf 108860778676294) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11476770955) (lf 3375445) (lf 7674512145478718750734) (lf 11476770955)) (node (lf 35737416605737) (lf 1117015860944044099) (lf 8707800059272789360708) (lf 35737416605737)) (node (lf 100344827939109294114947140) (lf 7896026213243641315372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 828747553117241358) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 783715955829489692) (lf 6125057704176870785044) (lf 117108525670547)) (node (lf 135802102669491) (lf 7822284264148849655836) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972254741) (lf 9150503890549486485550) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706483601589) (lf 1107982275759226928) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 352291) (lf 810742501865848876) (lf 891795195497594902) (lf 352291)) (node (lf 855787295240175770) (lf 900819985864507422) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810643) (lf 900819986267308086) (lf 1810643) (lf 1810643)) (node (lf 1121531563521933496) (lf 1071939183813967894) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 59926672416781) (lf 107215269249088) (lf 7305739406784581795878) (lf 59926672416781)) (node (lf 125908377247941) (lf 954862082686615592) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 1117004865827618892) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 1108015259832991852) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 8559964867118130970636) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 1117002671837872200) (lf 8707746005082144538672) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 918844280247222312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 8265105231896812109908) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 3440993) (lf 8560027918612425900046) (lf 112711552966797)) (node (lf 16308936883) (lf 774704900767809564) (lf 9076861061328427384936) (lf 16308936883)) (node (lf 61028331806791) (lf 9150503889449974857772) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449731119) (lf 738675561106538518) (lf 7449731119) (lf 7449731119))) (node (node (lf 100065692762246) (lf 1134992876326379548) (lf 9002839851673342902292) (lf 100065692762246)) (node (lf 35737953558581) (lf 9298275991627431346204) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106587207) (lf 7896026217641687826484) (lf 48934106587207) (lf 48934106587207)) (node (lf 113038991888536552793096246) (lf 130852286480472) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 30239724216359) (lf 95662746656814) (lf 8707610890496253411364) (lf 30239724216359)) (node (lf 16980091053) (lf 112155421147166) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 9150548930943806783542) (lf 8389369885) (lf 8389369885)) (node (lf 8389599329) (lf 1044926382142717990) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 7231916387398939181068) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 116559171977294) (lf 9076843016143592292400) (lf 91277957943850287122137102)) (node (lf 12101532535098593321028) (lf 136347495546920) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638257831) (lf 101165472743480) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 3539313) (lf 7674674275065304383502) (lf 95667109314694)) (node (lf 134702322573461) (lf 7527046286976412385308) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223439) (lf 7527082325669036064814) (lf 6510223439) (lf 6510223439)) (node (lf 860209) (lf 792723704772952100) (lf 860209) (lf 860209))) (node (node (lf 253979) (lf 112161125400606) (lf 738672808166719510) (lf 253979)) (node (lf 136901614297269) (lf 900814488306286622) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108003719927611542) (lf 9298059832039456702516) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147509) (lf 675618018558132238) (lf 8121147509) (lf 8121147509))) (node (node (lf 31338833174565) (lf 963869282075697204) (lf 8707691955289546227748) (lf 31338833174565)) (node (lf 4362543153) (lf 1117010363385823262) (lf 4362543153) (lf 4362543153)) (node (lf 6376054815) (lf 9150503900445091135552) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 101164197281848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 8560226075896518934540) (lf 11208417415)) (node (lf 8781442908838841073806) (lf 1117009266760155220) (lf 9002947957855609290808) (lf 8781442908838841073806)) (node (lf 1044949476249731208) (lf 7895990184446622285868) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108541542600) (lf 882790748511567884) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013707411) (lf 3441021) (lf 1071934784022446094) (lf 12013707411)) (node (lf 31339772796967) (lf 7896017197248293535772) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329734856) (lf 864786791201767470) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528305913909) (lf 1062940781927301158) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10551960965571011592206) (lf 138551552344094) (lf 7231952421693516349462) (lf 10551960965571011592206)) (node (lf 1007667) (lf 1135002771930857502) (lf 1007667) (lf 1007667)) (node (lf 8120967257) (lf 9298122882434240004148) (lf 8120967257) (lf 8120967257)) (node (lf 8121032793) (lf 81372987981844) (lf 8121032793) (lf 8121032793))) (node (node (lf 11745468587) (lf 1008913531129298998) (lf 8707908128071660404772) (lf 11745468587)) (node (lf 1728707) (lf 900815587817930792) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 1117002666804363336) (lf 942187) (lf 942187)) (node (lf 3490073) (lf 114358336815184) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13624500363) (lf 3539285) (lf 6493929531958414721038) (lf 13624500363)) (node (lf 4362477613) (lf 1135043456478969976) (lf 9076861041537218084932) (lf 4362477613)) (node (lf 130306155323595) (lf 7379562415175108132908) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 936833944174329870) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136348821) (lf 864780749122306076) (lf 7305649324896429572116) (lf 117110136348821)) (node (lf 101717107859607) (lf 7822320292945868685340) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 1008901980485697582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641205973) (lf 891820488761327684) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1466531) (lf 918841537910636588) (lf 9076734915458884042774) (lf 1466531)) (node (lf 4362575901) (lf 963870381587218462) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 9298059833138968330294) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 792723703497883684) (lf 2072701) (lf 2072701))) (node (node (lf 90673421238059478307651596) (lf 963875879145463872) (lf 8707691956389057855526) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 864791188308672552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 9298113888429124780108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 6493893502061884063756) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p33416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fc69f88690a83f1f4c3f8541d83ce0ddaa0dc157021550660ba863505ca06aaa0bc1750c6e06aa9a2c63f2689505646e889d0ba5504e0bd81b8a82308ac062540f90b250040d4540d87a618cc290840ea817092c99f42158ebe1952102c215040a0ddaa04c117081d501e9778852a80b0b2c08454038e7619049b154019132202a9ffc57f09254ff644c880b27f706b49fcc22b05254fde10c849101494fd618191d8a7e708c40d453f18bea1c322a0c3d10c1613d41f5453f8a7e15f42a0530780c64c1a9f7c4e50a794fb6365861f0bfd4fae27b83ea904b0f6441253b1806e05449d853e185ca4f829f4c3cd02d10c663198527081d0c5e18b836b06314f9e309876f0cc14de60b99378a7c305d49f053e5800e000c08f53e3800604829f0c62d009606aa9efc6cb0ed61cea20cc3db08314f7602e841c85b71c9c394812285af0b6c1b282d6a5db018c97653db889a4f6630a865aa7af15d49eac3b90f2d049e0178067001a0292091c127001e048a9e9c72926854f460bc803903254f3e19d83371a614f3605980b516411c5e06e81028e231b8436e8b168d331c5c2f387108d2f1a642f28696a7970d8c3cc53c989aa168c24e48e191c2206e45e881aa78f18ac32a53c583ae08f2283c5070b114f0e365870ea7830bf417b8376a77f0edc188475b8eb64efa835c0dd0241415e835905120a61d6482b53bfa182430c3ac90c88eb74efc3b2875b21c14efe86e875d21c94ef63b090dca777219c46e8870a773130c26984cd1be941ae83590670eb6418a835c7650eba41aa9dbc0dd02114ed696d83770da60a929b0c3b326c14ece05f81e100ea089a418c8d510614ec603a80a2a75f05140a080a2a75b139c36b53ab80ea02f29d4c17d03c2007a9d3ce4f0e86391a9d2c2e303554e8e00885fea53b18dc206c3d3081949c6938875b0eb2499a938d2710eca4a729d0c3d3009e103a9cfc801118722d4461539d85360dda9cdc7450e8649829ccc03f02094e5e0bd86450bfd4e561b48588a727191402a81b6a723030c456538f83be096a46fc8df10f7235443d538d8c721972469c32d0672359a3e0c7c111a50fa61e883e888130f4c204538b91ae21429c4c57b0b0e12520c4c17303114e1e0298068a70b096c352538387a2181421983e8a703156c622537f8d4a077c1bb537d840e0dda9bdc6cd0b114de615486070052062a9bbc605086a19529bac1df00f602ea055c7090f15029e053800501554dce26580d2a6e3171c39c8796a6df1e541808262a6db04fc1d6811302c14dae09f83af016e058a9b4c3b50e421e5a9b3c7050de617fa9b2c3b50b8a1e5c32083950b4a1e34334810ca6c717149af536183be0a2c130535f876a1e629aec5bf027e04540af935b8a5a4d6644287f2a6af16bc3c6410d8f161e3436586190bfd041e083800702194d560bc80330c420b240cc407180e2000c0375353807e0ff23dbc015001e02f23dac0010f6e1ed29a8c66f08d510860308420a69f1c843cb857d0dad1f6e46a87da88430f6c29b864708414d361dd879aa69718541fd53498c2e197a9a3c60703114d160bd82ff03714d0e1dc8794a683111c331450b8426422a282c5050a16162299fc17b0c7e06da99ec39302d54cee38f85db0ca94ce6090801501794cde0b785a702d14cd61518376a66716a424c533185360c4a0b6c5d709b616c40b6532f807e0422953d2a7161a023c563532d81ba0492995c3cb06ed4ca61ec81790082007a462c4e50b111ef63de88c49d133a242c453278ffa22ba992c62300820ffa991c89910991ff646c87fca643111c98fc63d2631201606f83768f7f1efc4024081828a0202123c24704820dda446c8b511194c7603e80bc88370f6c20d531ba5ea116a98cc3db08394c5e321864b04b94c1e1ed9306a62b1e7465a42bd857a18843678714a62716ec2e08ca4a5ff0ecc1e747efa5fe1fba988c4ab261f1f0c3fa530d817a005408f530b8b8e1e62984c7a317254c1e325841ca60b19240dc530381c6047a980c0dd023d4bfe473889aa5fb03f407b801ea5f717d438752f98b52144a97bc64725eb0f6c21052f387b6192c21041bb82f6192c0dd486f91ce21ba459c8cb11654bc6365870c91d3232c47452ef91b2211a976c64b03714bae44d888191ce2202439c7d311391f0e3e18872902f237440b48858f822212974c84d1132200a973c39125b1222e42388d911154b9642388d9115d4b8e0a280bca5c319440c191aaa5bf19a434948e383be0972332c63b0cb5198e33185e30cc91fae3f588e291771f0c45d52dd86360dc413252db82fa05fc1bb52d983be089296bc4670b114b561cf868f0f1d4b4e00280bca5a3016405e48a9874a22a2967c7c30fa2034a3f2c83d0fa723743f247c58f8a1f4a966c38106fa325a414c8dd10514b2e1ee83df0b114b261c5859f25594b1e271852ca58b02740c78226a5870ad495e52c185364af295fc38106fe2c1a95ec1df072e0dda95dc13d0b3e053295cc0e9026d4ade11e835d05d522a614c82ea904b187c20040c391ae201a060c0c1001a030a3e3c7c710491ece3d988a90bc1208645e8820903f239c40f52b589ca145246dc8dd11b54ace41d92b191ce1fba3fbc8a50fed4abe1cb82208fd71f143f552ad827a022c0a792ab81a64aa63f288dd0f994a9e045808d193d) (ReplayFast.packedGroup 6 0x219a409c8e7102520be473882e912322d446641dd919607722f0c8ab0bc115ce44b8572911f224c2b94837912a15ca409c88f0ae51ee6448857286c320dc1b041dd90260772000c7b900011eee3dd8000a6f318dc02784a108194dc63218418919f0124467536b80a6515a9a9c04f282d4d461ed93dca53b013c94e534b8b8a4f2a9a2c3dd26a14c962e0936aa60b07349bc52ed87b24d4a96ac3d92695039e0a180e683d705f40f541b782f606da0dac17b036911ae1ee846a82b705040ad419b82f2066a0ccc179033106560bc8194832f05e40cb41b382f606ca1fec3d907f9100e1ec8402883f0f6c20f42a582fe0a92277c3df09dd064e0bc819287ff0f641ff43fb87b20fea8ebc05f2609473e3239476a393017c9a251c382fa503a8dcc05b288d469e1dc93708377018c0dd519987b24c92880c5af25a93e1e024804f2121213624483fe81730dc41b6831280df01bc8e480b91f0e440402980491099426e272853880df475c7c3910100a601bc976946080df3e1c880805300de2136969909a80df44048cc806f272207148d381c723723e1ca1a84452386473c2118053008e516c7c3910100a6213416e93e500cd2136037862d02ea509c42683cd27f94e460378f87286a11148e191cf08464664316910100a65224a2d51d7a3ae473a8ecc4352911475e880806f0eca1d343ac91b923b2475c29b864706064f7a89ec4f1280906ae3168175272206aa114c05502f609240db422384460d9c1145101a39e3e1c880805528c644f2880d13d2332473c0969101009602e47c3803100ae019a9f5c43527d5528e3239318a943015c034544380ae4c62a13c02b27d550260a88103002a02829f0c05723ab190c98c51d38c524e449f0502d8cd21a42763d407081902e67c3806f0c9a02e489e805300e22156033803508a91f26018939281733e1c8e7812d220200c4a04806700a2426c03791c90c560f4c2178523081e215446587c910b22264405812f23720f34a1381751d8e1ad4149829523a608ac10c81ad205a0b740898073068a02e415b8851094e09348ea540980de1afc8d348d78c36510a428c293257a0a52403c1750c560f4c9e388ad11ae201c428940903554e4e0298066a5830f341a6834f05260a5412bc3b7258106e602a817b2726191412882570371527e018949d80aa019aa13d19902f63e1c03786bf0d52469c8ea824b272520e602a9426901b20e4406543d838e50f2a4dc031270d06e60dc949985e60ddaa4bc03500cd52560288068a9270144a48c067000a02faa47c053024a001c033548d8c8219a42ff548b87b21a849f6548980564ddc97293eaa74b071c3a793a527234e4432a530582f60c3c982548780a6019c0038120a673014c99c52d3a5a6019aa42c7b510a5520e0bd83010c9206d2a13c17b284d21e646e8878a8631daca1853eb87a218149f547e58fca0f02286c3d32905141e2868506916318a445843eb87a20faaa29c175035550f60ba862d28a5503e336943ca67705d44678237281d23463209424916322c4468933aa5db05ec97654838a46103a9f9c17527e54bb617f92eca9030184835547f80ba4bd2a0ad41510f150c6365861f2861509e3249426a8fb19ac2c4547b841a0ddaa3cc06325e5510629a9440a8ef0f6c0308537083d51d631c865ea8e7517c32f5471877a05a2037cf8700de51be2118070a8cb182c27d86e8a86b01c47c351d18b92211e1de816e906b239c41a836080df01bc42380571f0d23661e68294908f01bc02191d123920f4ca328f8700a6015489e91990c6e236442391cf0a46103c42c889910164fee0ba83cd069a0b749fd48d98c6e1cf43b6876f239e47648eb8523281a1b1c1729434908f01548cc80512136469c117804300a644f431b817507a6000c00691cf0a46103c429885911b22264423880b035a0b74172834b23b218ec9ec91c3025a440416591d70a8213d4305802707ca40b4236944ca8db09141bb54659f0e46e40299465227951ae0a8810507de028a9fac6112851233e31784a70819146e2fa86a480df47447c3841d1f0e47448e483d328c201bc03391cf08a2001c01080312386440427b946b268a4fd48cc804f0c6e103c429885911b2226442388cf0a360fac8eb85db0c021dbc32e863b23b21d2438e546b9f0e019c0189101239e04b489e441d87b618f4225841ca8d305ec976537d8e3e4df4406451b804200d42a091c28a2f145c2bb851aa8cf00c40345465825e473aa31c12d28b54fd628e852127ea0492200c3d9080151868dc91cf0262516aa2fc5e50d49517631d865ca8b74404a2cc03100cd515e0178066a8ab00bc03453d988a24f62a29c2e10355510e1ec803b288550d642c94350e3d5146165834ea89f0b0c15b8376a74b05d49d2544d82a2028aa25c15127d151260a88168a88f092499f54458be217cc00f5401a8022162a21c49107fd123e24784850b1151062988588a87f054401b80a2a87b090c103807b03d550ee165834aa8731c842ff54378d9e0dda186c307061a0dda221c4430cbd4df641c88d08f0b1a4434a878526f950d644c88ce8f7b1ef442648c791ae231aa19c63d08864f62a18c50f05961c4aa17c151020950b600a80a8a857184432e53a58c6a4e92a14c6690d29509e18081b8a84b19a435254238c721a92a10c3bb0f31)) (q (ReplayFast.packedGroup 6 0x4bc09690fb1d1a4b0281bc0c926f2214c977939a824b011c029936b2726001c01081250a820b7481b81ad0c2608dc9c69034a07340a49b59139025e46d4a25812d21f940c6038844b00de1d8c8db80c920564daca25913b025a43fa763c6b700de43a48ce80712062476c211806f26f2216c406863700921cf49fd84231d8e4de442d880d009240e4a1e91baa0731d8489b4ec780921284029936b2726001c01a812505ba4f2c0e38ec7060603243a39038a06301c4037840508aa00d49c9875f228204bc8de80c9025a40c4a259104a1d301bc35b90e92396015ca6450e980de1d7c8e6805729791ade038842300de1adc225845121d2424484e9099212e3e1c31b919320f6148c207885325de04b4839803100ce003c09790952146512c7fe50a3804e11c42a083e7227a428a8c9c63700a64dac9c98ffd000e00840188471024a41cc16e84f707ce2114061938b035a4a7411593650c721a94a128293051e19c41e58226a1d301bc874919b221244cc0649023025e04b48c9944b21ed44269b594cca1d301c435b842300de51dc9bc885325de50bc87480c9205e00bca2b936b001a003c89f94b5221247860a88105014213c410c83e50c124772884d103294a00ac1e683e9052a1824a5950e980de01c4211942f26f2215c446885325de18dc250845123c20324874803100ce0034007910902a2040c08280a3014213c4236821907ca1824305914323c6148c3818e14a213405ca1a812f204e17442b184f109ea04241659036a1d301bc038842326f2214c9778857111a50bc22884a10c6e4784064939b024e148c09694a50ba2158c27a91090ede3852093d0e9005613dc1f3846d08de049c10c9142a73753149cd51e190b6203442992ef008e014c9b59393000e008401881250a820b740d682370192402481b903509ee184c9c683e70ede04c48f0539ba02e4e6c874542f80e2108c037937910ae223422891c5019240a4017945726d6003c89c852329b2158ca5784f1285d53662e891c4a9af184ca69c63b29831da432e547780e21adc22591cb29824dac89d9477236e0f34096944921fd530603886b7089601bc064902a8d6f01bc35b86bd213d51ae1dc83768d6f51aca60807100de1adc22a519d8d7a4672a63c14727ef17240b546b7806a476c033800d0d6e47749fb94c6a9170864147546ba98201c4211806f08aa00d4a359091213e4264a458f87272641ec291840f10b62034a1e909500ce003c26190990a46103c42b888d00de04b48398e150ba2158c278932f067e52ee5d681131b1951ae03894c108aa01bca35919d0d6e467c064902304321244093546b80e2530422a803500de52eca698067001a003c0299141019240c4096946b2209534e01a807100ce0034007805329a553562d28786a9a70f34211806f0192535ca69812d29b24de42918857111a158c27886b729aa0414997814102a20adc355829310a2093481a54d9a05651ac87f54d38d6e534aa6bc5d100dd535688393f72011534e80b93f7228552eea60807108aa00d4a6891bd00ce014ca5d54d18d7a01baa67c05320d553360649022a983015c03794c1213e1aac85094cb8c864bd2a64d457298f032481754c5825a4022a61c2cb0a214fe69fc81aca983015c03786bd297b515ca5e54bf90261f8aa5ec0c9206152ee0979140a9731d8c8d054b78b42144a9b7c04726dd52d6236846f014a52ce10c91dca9631d840d554a5a94a43ec09691baa95f43f409691c49d8f46f48138ec7236952b630583eaa95752a45cc81131af152a608b811516ed529e11781a8a94b04ac0979102a9430d8c18d548b8c5a18dc8e6548985360b4a330c63b0eda1982a3bc12f2395518e01a94a0a8c333f408c8cd0a8b7015403554538afa176299dd33b237a464c0e291a0a707501c2074ec7804e4e0c3158ec6a88f01549865435a02e148c81745dd82ea0b84a1e81c7035620242ee87b4a84f143c412541780ae106aa07c05711b950262e285d8a80b119c04054019d8a162296ec3b725b94ff6a2987bb10154fb623883e8a7bb032c0649024a3c346d42389026890b01e424293448d671b0435991e0a7974a74a009352a70711c49c153a58ef61b2c3bc539b804613dc23883e6a68f4d1c94e5391a3ae42929b7d3790c6e08bc9a353658942127c850534790b620340d4533ba67646ac0e1919ca677071c0e79190a61b092c956c645036d239e325841e91bb18f420f47858c321e1246ac641291523361dc936e91970e2495648bd806e502245ac62d274922ae317933a91530164986484d87b22132452c05100cd228e1ec93ec86330f4c18c48998e824e6a0b9c173268d225e9b29362829b04f40a6415d827e05720b1c13f02c51e0e3be8782830f05cc0c3418d82e606320c5c1730315053e09e814e829304f40a4414b827a052a1f2c3d107c90f9e1e883e687db0f441f64895863e22a20b2c13f02c9058609f816082bf04fc0af41ad82ea06b2207c3d3081d06a60ba81a8834f05d40d3440b87a6102a208c3d30821210e21a94268ff3210c3fc47ed90861fb23f0c8430fc11f5642187d49127229445147df914a1f7a3ddc8990f75216644c885890d722f44354861917a2182408c8bd10211f4645e87d090bf235442f482b91aa20aa407c8d5101d1ee646e87b886c323741b0486791ba) (ReplayFast.packedGroup 6 0x3fde02e931e8047008c7fb5097884a4dba848c02503e60622837c621033140e6016842903164c9c9e34ffd8aea14f2467c5e3263108561cb92d8808b185c0cb4023a536008c9218045119e4a1c7fe903923ca08540108035006200bc93f913120de109c27b81f30c5d41ce27b83eaa07300cc10a4ffd8046490c7fe91e500664e4a7fec1cb037a072494f9209239249ba467c04500a64a6c0119243042a008401a8033006200bc93f91e5226241bc27b81f3119e07cc7fe931f253d3ff60e584350c5d233e01192430846112c31781cb253d08569c98045808a4a1c02b82151ff90116467929b00e2463c29190e7008a008c921842320724a7c315840f10b620348399209038a529a839c423231e148c873804520724a7c315840f10a64bbc02a90732526113c93f884328b244c2839d0e70046032c9215039a1ce008c921845301964a4a467c21520de189e01788a48c07148c215840e842b463c94d860321ce189c10a47fd806601a210ac051042918be307818925d20faa313c60321ce01448c7929b0846008c92180cd252611243fe845328b24a1c93f929f2262013429180270c564e0c9f546038046031c92142298c46066210ac069006204b4898417386da0892011d46f0452439c301906f0c5e4a6c0b9920900aa1ff493f86272262180c83780230452439ca2392a3042a4a1c467885325de13dc9f583eb253e180431f903788a6197a3fec035089e01aa301c17324120154a2b45dd8c46065a10ac173241201547fe8215089201c210ac2290c5e439a0b9d29b28de189c898822921ce05cc94f821500a640dc93f802b09ee01c4229844b25264a1c9bc885325de0fac1f386010c1e11c48f2906f00660f0e1088196842b08548c7428d80ae107210ac627226204b494d4173a536189c8988173038247940199393025a463a06cc0d900e6008c1e994850a1905ce316929b28de08a487380470c4e44c40b991e500660854937876523b249fc3118197042241bc03980232726463c06c85dc842b08a48738627226251bc0b991e5006618b4326929b008e3c949aa92a50eb2180c8ec81ab24fe0b7431181970332083c10182b506ee0f0c3b8834c82e718b494d80470052181c3fe930502e649bc0f68215115a030c0d4822b079a0a323fec62d0ffa22bc10a50298066064a313d29b0062189c9c9918e8c4f00c41148627250e015c03484492051189e018949d241218dc31380710846143442d880d10ae2234033800f079a148c11490e7008a40e49fc85c900e2108c01882dd069a0d1439e82cb0ac64a9427884f5020a49fc0a8844f0c5e41ba81cc627205f0f340b7462f81924a4a313c12f24dd08a6028902f00a2019c313920900e2108c1148051000a0084019803123ca44c430781c1253e112c229929b250e4a4c27b83eb108a4e2c94e849f017e093c951462780a20924a48422980a24a6c313913104524a7c8dc9209206e49fc01584f7114a001401991e50c1e01c4028842308960fac3179286a06f00d4228806a84534a6c0288229205f525c93f42298c4e44c4114875f23b1189e02894588453189c3168229241118be3178844a05700540845029a526439c033802f019241ba7fed45720dd12760198066892f125c2bc849c8c5f18dc02780c3282206a2205c259255902be0578055081618bc97990988c5f102c057805500e2108c0378067004200d40178031212e3ff48398471019a424c98690a126ca18bc84e84f707ce21149c584090a1a14849c8907a8a1b013428648918dda17fa35bc6c70a821c7c448884a881702bc02a8071084601bc205844b08a2515c06493dd28b2019c8159029205e1adc8048021119e13dc42992ef099a0f9a81ac523226d049e33681268d831ee444e46ab8d821aac8d7503185360b42813c649036d405e0f385fe90ab149438f440b815e0154038840b10a93e1e28784029d8f17b434846b780aa4c34a2b9034881702bc02a92f2824f01dc0f540af824e02bc84986c300dd049e057806f024e102a1f2c7030a21049e03780cb00e23b1c2288423024e01bc9bc885325de02bc35b91a9234644d49ee812d025e00bca2b90f9234200340078151289a040c082846d059613c48d8860b07c93b1e03780cb00de02bc35e91aa8d6f4dac9ee440b81964642093c06f015e049c06591a4824f015ca2b93dc824b18e4a1540af80e21adc0579091024a42647c3909d00e2049484c8637084601bc3b19095024e114484b919320f6148c207885325de04b483980312896019c7fe800f2145049e3af909e824b112c02b909d213e1d3497b90a4815f01c4211806f1d8e112c22880af232e466c8ca84a10092442489985230816214c97780c9204600bca2b800d001e04b487b8151289a0414050846d09e208641f28609233d02be0388ec708a2112c35b842300de04948e591c507a618dc9bc885310b64bbc40680c9205e00bca2b936b001a003c89f94b5015e478488140afa5de011c0ba80d900561ed41f480af0c1206b48ee82e1043223648dd412580e2114439e842300de40c431b937910a6216c977880d019240e409281270062019c006800f00de4de442992ef0e7a405c0a8944d01420414236821909e20f943049143289604bc8df50179cb2405c09792c1204d049e39e863726f2214c977885b101a03240929037024e))) (q (q (ReplayFast.packedGroup 6 0x259e71e8e5d02f23afc012817b1da20da41ba821f11ea266c30486111cb621144b381bf1dca25a477390e70a823bac77a845327cd25a64cd857b0b0a4f64228876f0802519c28a49678b0e05042bd896111e2259c048845108a612544b44e5b82f63b44027863702f23afc0a180c327161434a06840f1d4a3bdc28e812906060b7477281bf26a526a64b0808b11e1266e0a18145288923d64d486090c22161c1ba83690af608cc33486391c7a00cc10f8695206e1252304c8f51336182455fcee7135300d471e46099336397477888f50c1207e44c1c9831d7d18264cd88f50c12260e0198e3c8c1315ec2c383e10936266c72e8ef108ea182447a836906ea089471e8ebf02822afc01080311d2203b40a0818d10064c8c4c183ec93371aec73480c725c63a1a4c1c0ef157d26069718e3292fb1e7c64f497592ea010401a8e3892eb39040198ec292130bfc9f248f591ea08ce2c0836f0f3108c61188233045e3b82118c5870b0215ec2c28e7304623a2247ac36906ea08942c381430af6051447a8ef11cba242475f81f912ea126424d83d9003e05ec76885f30bd625840e090a31ddd25d675f81f9028605144be847308ea3bac77383d9003e17ac1ff844f1c79242672e8ef106d20dd41128587028605042bd814502f24ca400f849b1dce11d44bf808b1211249e0a18145130123d64ba836906ea089447a8143028a249c0fa81f71cb205e400f81f7028a050c0fa8e59265215ec2c3849b1cb60dd41b792e304b6394c4c1822f0cfe266a4c1ce5b06ea0da41b7857b04b6394c117878d135126060cb81790bd2007a493c36906ea089447a89752a8215ec2c3849b25c6249a4bec143028a25f44bf801e92e725cc239846f1cbd25ce73184751e01249e1ba814306de051412d8973124e007c4c089252a9225f2493c98312fe249caa4c0b71cf211d47295547aa861144aa2ce39037a38eaaa1d5430396071475e55439d9606f476e5541828a050c1ec801f0bf217cc1b792e32a561a92a9fc37506de1a94a9ed2e304b525d61b48375044a23d40a181451cd23b7c4ba801f02f23b340f981bd12c1529e393879692eb0da41ba822511ea3b7c734814507b20f6c7838f0f004e18dc02794a71d9a07cc30781bd031225d43fd54a78bd2065a4bac0c3294e06a4a088e8691eb161c0a1857b028a05ec00f83d90bd2126c35d8e6911ea065c76648f5828207cc4bf808d11e925ce0a1814512ea25cc00f553b822a057a055c5ab073602aaa9cc0ff068954de1648194aa6b02440a75533896a163c048814f27d65492a98c61b0c321442a97c831107d54b63378588aa5705f40bd825aaa53164ca17552789ca144aa87c2cf2a1d54962c794e0aa471bd438385feaa4309e406b551f8bde178c389551d8b26545a453c7d5114d546e30f91090802546604d815a8403160c2bf853c83fb08041aa81fcaa2f0e24045814eaa2b16b437d951291bf165c370878311be1402a89c3a10f15140627185470a01538e2d994e2aa23186434985f50e29543e310819aaa1b0eeca85c72704c7171c3cb425f84c60db412f55098b2a4412a83c5c52841541643587f4aa0716943c655018c9206d2073c4ed01cd53fe1ca878ca9fb016c0d954fb8b8e4d7aa7cc61d032d4fce11e93f3095d49fe30c927f0d294b8613d92e0a9ef1b4427754f58da64a8aa79d4ed047953c630e8194a9df1ca43cb54ed8fee208aa75c19529d3188430e878ea9cf075c13581fea9cb19fc2cd8782a9c70e843c654e188c611eaa6fc6fd0f15537630c9428a9b71c6418b54d98cd2186434854a58b4a0e7c2e283b90f1a1e5c3cc8685294953363e184aea993186c20054c5873e52f62d2878aa96b118c23b471b875a16fc08c871b02ca52ce17594af90621fcaa56c64503695296320810ca92f1fb443f54918b8202dc0b25485844a51de10f861d033151be272853a85d3067c174546b88c612baa26c05b003d4de61068377054a179c9bc4833847e2084419544b80c24c02a1ed30f095d50d63238418a85f03b40a6542786e20882a0dc4e50a21503e1b68220a7f715b423d451ba806190428d53f9a7d611e29f9c7c710e94fb69c88132a7d721ac3f453cb8c4206529cdc46b0b114e463e987d8a707186438793798bea1a429b9c03d03254d961a08662a64f1f0c25553058c2e065297bc06108354bce04780b104d2058c9b992c18fa21fd2956d2ad009e01347b252ad9f32012c7b644438896503a0acc6150885042e01b810b028205642c452a58c6e06a2951c0df05494a7e2e28796a53b01748ea529b89f652b2949c7c3106d102e02d840aa50f18b43b29376a4ff17d4389526f8bde146a921c039032d45063119140a20700f488152098c261dbc9c651e58d9e0a928f1c037283547864418528a39b00ec1fe50918c0e42428e5c6230082100a8e4c1eb06ed467633881eaa32f0a6ca35519581c213ba8c9c5f50bca1c4a8c7c03d059e41ba8a1c2c9033145060208400a27b11f42c4513b80ba4eaa89cc441109944ce03a805b017944c630a844d1099442601f9426909b00ec426510588f621ac41b46318c624fca881c61721ff0b1c0cc50e9855643a287ec061263d43de30783e8a1d318340c550e78c1e4fb2852c1a904560302851c44d0cbd42862328674a13f18f432f509d85360c5284cc0592755) (ReplayFast.packedGroup 6 0x24249c94605881a06a478b8e4b08923c3c2298f210c563c747318f07083a3b3430784230286181442292ef271622bc2868629278e3ad4792876500a63bf4181811e8c0b10347258f1d1cc63c1c20e8ecd0c1e00b4211814302820fac83984f11d3a00c4082441d883a00cc725441d881a06a478b841d1e42114c725441d9cc615ec2c28e670a2210740d48f17081a392c78e8e671e461d647318f0709ea16142bd851108923c3c315860502f2108c0a1836906e6051474e802b20e621149c5850d1d6a014c00f85e914c6066416a833f023d399e7258f1d26aa3bf473381311d39399e0a18141059e040a732c6212285398e0d48f17081a113c725494382824fa242dc03b09124eba406c37506d205040a280a3014e00e411041a9835210360388e4a8353399c7438e631e1e12842c08e4b1cfe3994766858508a23c8478e81a9272e01540298edf1d6a14ec0e08523187506a62118e671d0e398c78784a10092392c73f84511e4218ac206885b101a3994766817b12863b7c05881c10351398e73f8e631cd200ec725844500ae266c98c4e7f896615ec2c384931cc639fc7344e95805e028a73fd3af005e392a733ce6725c539ee12780c09ccb398c73484b30b0e050c2bd8145007239947318e691cce3a1c73d80cb1de139ee01c8141028a08440504e6780a2392a732d32909264eba731ce4b01923a1c02892e29cc33bac78c86311db1128e25184a11e2138c67198e310192391272fc5870b0215ec2c28e7f1d12127c73d4e59828205a272bc14102d52a7e3cc89838022004c31c90e692f704b471a49758c8650924b4c9831c9122c632294248f6b184432f4411894e33f20d6c7270a7101ce0398411035a031c71841ad882201cc012804306d205041b78e3300ba016c02c8e431c7638dc31b8169079e391c29188b110b62034852826d0f6a06b41728e50916338ec31b837506de103c211842f084e03047248e4104ba213e30a94748f6b104471d80732a8a071472486170c131db4a2e441180e60094029805700a218242088e61018e39ea304ce57018e39b2208c073004a01443da814102d20dbc1b48523079e01cc01280510f6a16040a0816b00aa000c2bd85d90c1210443dfc12d1d1d10460128003028205a40b5857b0b021764304807300a21ed4029858500ae14ec1b7837500aa096c208812d1cd51ed64bd8e648c13021c22780708823050c0a080c7045e2d6409681131caa334c19e810280e700940218375028216041b785851cba182473a8e3d00a6015402b8ea51da2096c7748eed0a7605d431b852300e604465ac80b5175901ce1e98073016602c42088ad310a6044404487b48cab3b44752836f06e63b9418882e116fe02c4669460980a238f2012c6090caa398c0f980248c0f1efc3038429086a3c2a3dfceff1e0a10bc7814607a7fa3c320f9c61b006a113c4b44025a1220da41ba8655282200cc10f8e67004a25d401880210282181c72a8e951d3207cc4588435153e200c046932321ed181e2c2857b0062144c30380330042050472c8e5f03e6399442184f7109e2abc3df80ed031539660a08bd101de2a7a4bac031006605042bd858512ea39647468ec90a2613dc5e8808b155d424632a9411006200cc7339091004a073c0e595431d823a347648909025a3a7aa08c0670ca94ff62138f1a9ccf4244733802525c6031c74250919cc61954304858106de1844229865f0c724242761c08d179d397e7618e5e91bf03c446f53e78cd2508a9cbc143028a0f6401a801e9cc7398c01292e3272e032c7295397a72e398a9ecc5d902d53b0e0f98ec29cc7398c01280c725c639fa493c033124d4e5e0668024a5f71db43cb51d38dda1b5a873c61106e6161433481250bfe1dbc3b686d6a1471bb43c550918c761e6a55fd2fb0d25195632a8abf00493bd619f82d4957f1ac472646558c1219a432a8611157e18e42c0836f0cba53bca0946558caa392272dc03d2a1d2afe31c953e94131d8c1df8a089307390c2148e4092f7031c74149398d5a3932475c58106de1e5a458c1cb2121201e01f87168cab1afc012441d8286050401e810485ff19a49cb4025804a06ae1b4814106de0f3c0b441a783823afa012ceed083a3bbc3048143004a048408f82dd05fe0c0c7688ef7034e2afc4c18e5b0c5222bc71e92ef2145069e2c285810a720f6c77b874d0c5a14740a1814527b2007c0bc8ebf0c0e07040d588b1008e203473a9411034d00967768143028a3a94873865507b2009400f817b1da1195632a8087828605042bd8585020a530c08140259d4a012c20e8eef0c5a182477690e727b239741ba814306d205141ec9329003e087c75f80250c0e07048e98ef7010e04b471e8e91088a50c47748ef50eb2201a043c04b02ea0504475890312f624e4043811102264ff29ecc423086a10dc7738eeb26a7186c4b450e7a1ce3bb255fc435157d474e3a691d2930707044c150e79d4a38f40188655825a3a42314c6290e9a1952851c03500623b9c4218e909cb718143038ee700823afa4b4c48707fd23d60338458883b39742c381430af6051447a841d003e0f6477389691dd612542388eed1dd616042bd85d90ba228d24b4c8f513361824308865f08a638f220ec41d1dd9259e37d878a883b38f44b3841d1dd1259e47a899b0c1218444b384230cbd)) (q (ReplayFast.packedGroup 6 0x39840658e7292873c040658e78924f01bc0658e70831300b4307818892130dd41b79384846305040a2823091d7004c9d14845810e06a40a081450146028423681ed043a3afc30783e987d24ba40c447b58a1a01ca3d9c44d26a51c7e9d580248d6f18dc9a346298c7a111c3da460982f200e400f440d86ea0dbca9e89748463087405041ab8c861a9206cc4872331021e0d48087035603640398e3d1c9207cc0e58e38835706ac11881f3004a16041b78a9e846f0cfc09141f3807207ca118c0d90b020dbc71e8e39046203640e48e3f0b020dbc97d4231824a1e620bad5451c79021e0d4840d0c22021c30488ea810f021c06c858106de05d471b805f23ae502c3cd417581b238fc0978e46810f036472380871c6e25ec06c80871c6e38ec72386110b020dbc1b98585083a1d94304853d0636394431a82e50a4a05d411b89830f3505d606c86110c1239447238021007e390411886b71b3e50ec9d3408781b238ec0ba80870eca107601e841c810f03647238611028616042c286092206394471c86350f660b743148e41010e08c401680030242147429c863d0cba1ade39e876f0d6e393a314c2dd01b218443048e510c6a440c71c8e470286050401f8629020a040c72793a709e20a9c30686c70dd22304463833f0e3e50cc2908e428f6716042c293010246199e030853882eb0364308858106de05d433387650c121e5a333c041083905d606c8e351c8e39040ba8629026238fa314c6110b020dbc304876f024a1e6a0bac23101b2391c71a84f700560f4471d81750c22393c3058541108a212c46189090c12394431a93a70d8e519437187b3055a1dfc33386291c71242606c836906e61d9416a8213260908c606c8e470846109c1188e42881b06a44a180d9121238fc2068e489213036420e803d1c7e38d40988e468f7f392471d81c71c7d1d9671c8e3b037e38fa253c4a71c911956322824b284918a61098692894f38ec0e08e38881b073471c41f38c3a08740cb40d9881a07cc02980d9028605042c0857b26d6009409084a302d6176431491d71cc507ce06c81f300621efc206c1410b0215ec733807083e7242449380d9028616042c281451c9607cc2298451089614ec206817b00aa007c4db84a700aa16142bd851301b23a2c7578eab09ee1954752802503921d9474f465586d20dcc32a49b780aa16142bd851301b20da41b98e971e163bfc27b89b70cab128c32a82d1055226ea4dbc5870b0215ec2c28ee9004a07243b29400894f05140a1805502f6007c2c2857b0a26036472f84a71dda00940e487651d91129e74c836906e6128ca2391b90caa0b4478f8e830552129c4db4e5f828a050c02a817b003e148c52d89511cd2511c8dc8a490166397a734c2871d2213dc7734655894646e4057440d9d0e10340e181bf025e3bb42518ec8846f050c0a289d913ba007a0f9c0d9124e392c30883690b020dcc2c2945b00d6014402b853b1d0e08dc7478edb1ce63b5c29181f3094651d41688ebd1dc20aa42538d4c83e7184476881c903e63af211bce870b02161429d80d906e60dbc1888375038606fc11b825b1cfe39a473a85230ca908de308837506de128ca3a8ec51ce2099411b8ece9d0f3a840e181bf1d4a128c74f4e7f9dda070c76d4e699dae070c774492781b239a44938e4a9cd318440a085810af618fc32f8e6788a64f62493c033124e3b240978e9e924f06fc2068ea09213036449389089cc7298c72ecefb1d9606fc76e4a6394c607340e38ebc94c73b040e08ed2924f249c5318e4b9d523a4c0968ef894c700cc0e68e9f02563a32493ceb31d3604ac77d490981b21efe4848efb0f7e128c76581bf293a3b723dfc0d91df61efc77781c31db9242606c89090f7e249c76881c71dc9249e0e781c51da51efe02a87be921303642518909039a0704a4e8ed292133b040e3949d1d79143624593ae846f08dc253946116a910462c0837506de09942c2853b1d5e39b47508ead1d6e3aec2908237082103661ba836f0af6161406c89431212000c028805500ae014c12d8ea11d4a39b475681c5037a08bc7598e9f1306440c9aa8eb70a1a3a2c75c8519094e3aac27d8cfa9213250c3dfd45700491d9610e89268c5316042c28071089214e2251c033083908c6308909e81b3036401780031cb20f3401241a7828605142fb85f9003d03664a1862901b208c4033805100aa015c0d384a3021e16042c2853b010e10340de80ae8947260c308805700aa014430488ae846318a406c823100da4e5c0bd87648463186c08783750b020dbc2c2805100aa015c12d8765034e260c3308543015e22bc0de82311db239cc76b8ee309461efa457c581021e16142a1836f06ea096c7758e751dd23b447798ef7094608dc3dfc52719f9069eaa181a68ecb1144aa381a79dde069c76846298c3a10740f9c1f3032d181632086a48a1b15ec2c284510a2a53220f9c21d00e503660f9807100ce108c22984490086014402a8087081a143430e841d032e087406c8e9b025a3c6a06cc1750c5a071473a8e5d1dda3ba406c8e908a1b14340968ec903823c6a286ce9b03823a3220ec21329f110363df8eda835306a478b840d0846398c783841d1d9a00b43078e4b08a6112478e8f211e1e18ac30281c1039a3b7c77e86291d6a143442992ef20e63a7401880868c53) (q (ReplayFast.packedGroup 6 0x49c61d48edaa4131c043bd51e3821e0c428dcc4752489450e1b582d0a263078c1bb5103904208fa77ec09f1df943de96787f4a1cf2ccc7628c4aa15b0ebc0b142f184720d741784dcf8f3a373a852c551212f138c9ae40fb81f65462848d0ad29fa479a762c0b1075e3b12839c81b0fd13c969588f24a07338a42a38e22a02f1c3416a4f87903e1f8a792cb811b1e17045c08ef902c53b362e0936c91eb0f6c47a467f8b3619fc7664f238bc6517a790c117026d3b6676c83769e3f130c06a4f1d86e20d9c1694f1b88ba121c22d4f199b3a04545c04f17994a02cc5a346d7853e1b5a788c2d305aa00f40cb498b9312262c2ff4f0f8cf63272378c29f0de24d3a786c29d003d3c2661e80b316653c1e1cb92bd25b60a7c2ff4f03833e429a780d325075e53ca77ec5b102b53b4639b8ed09deb097477a82609df74b6c80b83769df3363c0598b80808b00e40224ef780ba116a77ac05b28253bce14f83769de304640ae4eef9a2202c45e14eed8bce178c39d4ed7872e3b5a702ce190972381267fceed19fe02cc5ad4ee99a223ba470c4eed816202d45d74eeba79a30f2774d32517853b9e95983c09dcb00ec2014ee38da217fa770c48b09b53b7e22f845500ae4bd276ec1df072e010c961821e9db702cc2e081629db3078c3524ed784420ad41bb4ed581fe056a769c6a30bfd3b4639985fe9d9f02d425c80d49d9b023c765c4b929c13a9633f8ea49d93078c8504ec58b7e058a760c39d013e089275fc0b11d77044c0ae4eb98d4242821e1c03907853ade08c85bf02c13ad61cb80ff013e056a756c0ff1d593ace2cf95169d5b0fbc28b4eab8446089c0ef82929d4b023c0ff4ea18faa21d274ec08f2a413a6e1d792f29cc316bc73041f38b5a07ca74bc3892a653a4630790389c9f1c0c7274e378c3e38da46fc38711bd3a3625a95249d1316fca9d4e87870a50ba301c1c7250d0136026860283bb0164090402b805641ca0bbc17703b93a0e1c48e5e92870e6c4a148ab871a22aa314c0570c5139fe01690f69cf3013c9524e758c4254da0acc63d02b139ce015929a9ce30e2ca72474f8c2e066218cc04d06311d3693887410e9e1d34932462f857e18ba304c61f0c11177602085dc9cd30e54a814e678b66544a473c06311cd398e1da935f291a1e5a730c48708fa4e543c64e5f8b3a54d2728c59d0fca54d20f9c1f30c3a066407e815a9c9f0a6c07f8ef49c9b165c077838d029938e62e293d486fb0df413e83c09c6f0fec2d8951a953f1664a8b48458b3a2112504c3ad065a044c0ae87f50fe6208441892b693774d6c0b049b782c64b0406a49838b7e04540b0497b8502232a4a1c6fd0f1124e612e826100ea5132493c397284e0b4a455c59f029d1c7e1da88ab1b6236ac38f83b50776336c1368c0e8e3f0ed45c383bb19b64c943f988310fea20842e280b107720e8c607871f047e08e434d8793076a0d7438c83b91ace2e1c1d1811305e12426290908691af167404688b181a61f2c3e692b110ce4fec0b148af807e141ca6448ab876a2162347c68f26ad21662e4816e908b02340a7480b8b821e5c3c983a30d3650f40b147b58e4a50e216fc35d074a0f0416f82388e3f336c0cf8d66891b120c246858885df186417f42ed85de0d5c17646ad87760302318c5c12622057a0abc03702ae50b48f1462f81be4792314c44928a9182601f8f868c0f014c996450d9e863d140e28f4c883b3d0c0de8f408823045408b8b82881b43843a990dc87d3050c0a28608846318649f8422f80064c62085c1a90086084c30e836906e6107416a8194818b24f40598a1481871c9ca1a404780b20312021c043008e391471e80c3019638ca023c043043a06a4061837506de011c13086692a5608c402180730916391c71e80870b0e050c1b485810b0a051430881f322624c849fa86911c72390472181ed005a109c31784f109ea13dc7278e35241200dc0858e3f079e007c37e8a08808f08c4023933f008638f47248939008e22c40d440478462010c0618e331c8e38f404381a91c7608bc02383e91c864a944058859081a392421788ab281a39344688e50881b010c0d48e470462030c7198e3b008e0fa47218073010e44c4720842711564f9c72643e99c7a103472686ad0c523922118c0730352000c28640c380e606a438f80030a1a010c38f805d1c86391c02c8e370a4616042c2853b010e15ec72285d90ba2312a021c0c3004a4eac061802512f606a4118804308464ebc2488631028a050405081ed08da1434043894307d2249a061c043084625ec0d485810b0a015c02a805100a614ec03987b5275e08c42488845015d010e039897b035205042c08585028a1434050823111ae07b4484899b0086015c02a805100a614ec05788450c0e18e431d80c3115e1042422c145028202840f693af08da06a411880870c620fa44224909835225ec46b8983121201a21f4c60f07d124264bd93af035205140a080a10d0e07b4118850d0086015c02a80510c0e24240618630930706a44bd93af028a0504050868d0cbd25ee001802f0049211677f8f011daa4dbc73c46b7809e1ada1f4c02d07d118c675f8ee7005a211210ece490d7e38f2061c0870c6206a40a081450142087406146318b0e16042bd85851dc23c2478c8f11212e3a22061c927128606243fd80c30c62) (ReplayFast.packedGroup 6 0x4ee40378a7d1fc2072c7d64d0b8cd23b5a682c02b051608241a1802b03be05aca05814104b6238c02386a11a0a3b5c26d805100ba0494348861b08b24ee48738fe11f9610a47ea4d0583be0e5c05e92e32756006410f819127291c6e14d8310841300ac1458eb480573ba4015816f067a520ca568794805700ac0b741b78fb604e2015cee9036e011c1cb8343067a00ac0b5814104123c9438d8cd5170209b405883af0182363c1bb8f450b82075402b89b71e02127c858471b872e0504898800d063a1c6c79d8b5b02260eb467f815d0fe61f6c09c81330ab615440748d051a163bf42d684e50b8e4e6a79dc26d033e517c0288cff214d3c961a1833d04120e5c1b882b5043e020c79d8cd5170209b405883af1e4a033a7a7c4cd08f53cee3ce871a934709b40cf91f50eaa47ba38dcd111dde09b40cf945f00a2429a104c14100220c741cb8be918a230247758b330756044c75f87f30fb620c4104829722621c6a401c0e901fe4e0409b471b826604e4074855b0aa2311462585ad09ca171ca9385150f2e1cd445142098e360bac625871904c500ae02381b71dd2200c1cb833d02d6050401583430412268c1bb937513be33fc20e49df99fe3d124d1c39728b2515c16c822302b63b5430c85750e1a1b2c3cb480386860cf40b5802b02820c741cb8be918a230247758b330756044c75f87f30fb60ddc9ba88031e7e0cf409185c70f2e4d7c38c869b04ea2822401d45702723b549c0420982820e5c0c782c900ce200c881826d1a220ddc9ba82091daa341436d8f4f018e3cea401c2c902820e5c6288eeb06ee4dd41048ed5188a1b6c2ad90e080570e5c0f682a702fe0dc414e82b5043e024c04c801f1346277c4b6802184da067ca2f919128b201c4033910b0846008401a91e90c1e06344019323005647baa2fc26d033e3e4aa26c8e50f0551161058376a2070ddc105902f9f6e1e047d94ee982de06dc75ac397079d03267a28f2f01923eb2719c053023d142e19d8da286570dc410f430f867a05ba0dbd02f036d0b8e2d68eb4836f011c1cb816f05c60cac14d850b061e0c5432481b700b601543948e331dd21fda719c729288a440c71954458e520a6c1cb8377040641f4881c79d1ddd439e3ce8deca0fb3d047a381cd1e993ba60c8861305a50c3e171832b00be0c3c986934290671f443ee450b85360674133839717d23bac59983af234e439c3fa8821047e08e434d81d5288a4d7a195d43b05c7011c17182e928be0e5c171829b008e0ba40b581410622043c133837703aa39dc05883af02ba1fd4410823d0f3a1a7c70c42e38a160b8c023944d0656517a3fbc65d271a18ec3ca432b84ce067c73b80b10fee0cac41947f781620eac83e81191c52171c3cc869b047e208c3fb8ee8a0fb0eac0ae87f52206386273bc79d1785142e73b82e384ce0b8ca85812328ca33545c08d9d01820ebc05885bf022a42044db907d037e1ae4285907aa8cb51945ad80c10652044c67f9080a8cb542c0cf94650162044c060907ca8cb2ef41948117228d3b3e9f2939285c72fa47758c091666044c1d5950b02ba048c62587f502d61f44060907d21020b8c76780ff188a425e2a390969d9f0e5c77e8c331d9e30f2a30c4ef0b11440e34f9102a8bf1e74688545d8f023f1a9f6c38d27da4aeaa26c79d1b45504615d8376a12320bc3f14e77808e29f63ce8c5085d30a6c394831283a31a6c3cc404798a60a1c0e881df108e3744023833d079a05aca058da5178a0eb470d93b927a9081e017821e83a3211c6e88047067a0d0c7178c531b4a0c74689928704da0eac5e293af02261fd43f98811106207443a382ec808f2f144238dd1072e0ba41d883cf0516344c05883af04ce0a6c62991a71c563b143fa8821040e06741898729008d081e11f82390d4e07540438376808f314c7178651178a344c1d7829b14fa29e418983110e6e1ccc19d8207028a011c73b420784ce0e5c89883770bfe07541018207047a0b4c353861324d10ba65e28c53108e37441cb8da505d20f3c1d98d13250e02c4136832921210ba662988471ba2099c1459287076a2f146d283ad1a2602c4174835d0472208c3fb93ae85d302c41d682e91c5e51343fa8821282208faa26c0b11d8a058c71585b5294d20ce06090a885d30eb4195871b1c56171c3cb87990e321a6c41982e8a88b16041bb543ba95a54043ca543990f21f62a19c26104b61914a18c055282550be0598e1aa85b003405154278fa6052aa08c69f1c35503641787d6a72b0eec9ca540b872e3bf404f82c7043d500604c821ea58f151c96353fd8fea02c44108238a7eb044c17553f18ac215647114ed58b5a3b520ddd501037606cc02f853ea7b312f406a53d581664f362e089b6a5871e9496153c7a73e1ba29d7cd13178a3afc6d25287a50e36929d3c7390f354e8e76d8e18a5e70dfc979539786aa0f02974d2e909354e5635186a11e0d4e1639493d70f154dbe37e8e66a6d7020c047815b0b62381a9adc7cb0f9a21bc3e984af0ad2053a9aac79526a7171c39d534789863b6c99fc0b321ed22c6266859511613c9679287caa65b02cc4bd5329a83e2112873d0e717d14bee965810ca5e71f9442252e98106053a967c08d25554b0e3d58e2e8d3b076c34e823ca56f130c06952a586da089a94dc37f10894a1e629819f1a25))))) (q (q (q (ReplayFast.packedGroup 6 0x91c0b5878b0e360c4c73b86f50e0e1cdca7944a380420ecc067839b0156395c96d802b02d616cc9b794e31cce128c37a87070fee373c34a80fb17020dc415f815b09161244706845911ea1a8c8ce826491eb1c1c37a952311d623d222cd3ab00ba014422c4b81819e00841d9839b26de0f3c2518267291a02ac1bb824526be1e542e387190246365c5c08bb72a56156c8b24d978246414c6cb8d9d1df24292829d52b2a8a503c8b25039a0a21d7c8294eeb80060412752c8eb275539de0a892429c1b2ef465292569bbb022c66a4dcf876617dc2f686a126aa398a6c7c3b30aea15eca36935e87f30fe408092f8994b130c2688ddc977b4fc46f2855b1bd9142e9f2938689473bac2858c50819f05bc5de8bc50042128c1db829b019e00ac1c7833d1cae05ac7528e25048e469c1898e1b1c561c640599096977b05bc01080cf09460cf41c783b7053600ac0b581411d4a2ef473b91a706ee091c121871b194a03ec9c9879d1c4638a470c854701663d2a652d3150d2e136c33d879d277240e49454bbd82820cf41c783b70536091c17444a3894605ba04ac1e5012a50125d7c3a50781128e0678267175e05ac067826709460e3caa344a3819e099c2518baf9b4a2f14aa28e1a8947008406783b304ce128c5c08ef91b1e011c3e5950b2562373a251c267079a0084652838f02d619ec1d984a316662ebc194950b0986048ca958bbd22c645a426d848b22ca3b542a38bb68947099c01083b3079a0eb40899545187a542c19481231c260c3c9898f690fe6128c3ed9519027203a42a382d70e063832989cfc31d9e45a2652c02b03a12d6e30887f6861f3b3475b8e1283a32d1c63c93132a863292067cb5b061e05bc5ad831d068605ac9a995491b4a38bc5e28e1b02260eb476680b30fe6033c3ed81d0aa932d6c1e4816b26a60d0caa3c79d291955162e095438166130ca324f199e3254ae08b81131779549e9608e88a91b368c5e18c511c320eb40898ecd0b8202cc3f980cf28ca1f6c0418e052a3216c4074815a819f033ca1dd2c102b950be0598e18a6a700ac4d152ff8bea17b439d52c38fb61fca943c4e507de4be28ced4210f2a171c899c6490e752d6e5ad816e9e7705f40bd825c9dd7142c1968c089d4b0e6476a80ff248539c6130913304b9387e05e952a9ba30b44a9e81969b9f3a246ce4d8589ca16a41f7851099ab02cc26190f71d993186a178bc4974b238402f825a96b700844efc38f25fd268e143828117a92386130825b0c8a504a462c39b29bd20569618dcf1ba1200e2d488c480f701ec8ce4021804205ba11cc55b1c3d0086010839b1ce200ac1e28e5702d616cca718e6705960ae4a93815a83a300ac65b839901064dac76a80e9291a389207dc5b1073203ea03bd45928ae056a010c16b1ce200ac0b7833d078a0f34630943b13be00840eb8077178a0ebc943407783ae00ac738816f18c20f1419e834307320c741c580771702368c05881d10f961f5c40a80cf1d4a020c6c28ed50b62365c0ad855b2a8501de1c5877d03ae39c40b783c5067a50ec0158c6106860e640a0831d075608e44708eeb1666074409f8ebf02261f5c40a87f10fea200c7528361104230cc14b823d0b620ddc34d815b00ee07ac9af87950bea17b49a948e183ae05bc1e6819f1e763e4ca2c89a328ae019c36c815b27ca23842d8914502262e9211cc3ab1dde2f0c6288ebf033e08e2010c16f079a0cf41a182a7196a31e45ea8f3b0041277e6308cd516b6044c0608cff13be3b3c83f402193460b24010554381d204eaaa0c7f32a7f1f6c09b4a3582824b2c2d88a34a48754f492182d0a9df0ee4a77553d85a2188416a4e7182de05ac1cc802b076a39c2a9dc1d729c154de3a590c09a0b16fc2a38d04aa6b166c33c8782aa671fcc3ed8132a9e7056c475906aa7fb42e40fc9092a75f1a6ca795287978a4ebc94393fcaa4f049c1bb48b1816222c2a92d07303fd4b7e30e92deaa37016408f5519865204caa89c7290629543e26880d6aa071f9c3ed8134a9fb0cec09c54e5871e39c614783ce91c30e2c73888e11d49538634f8f00903f19dc9ab41d1875e4ac440f8163047a16d40e841fba0e607ea8f8c1cd23e151363f6944ca9930ed41e74239a9da08e2a61cf951efa07347cf54a78fd2206c0fe4c6198c209a41368bd498c32fa413c8c60a91b156c09d402b805605baa41c4b9016a034a4ddc5bf137551ee95480d6a7234e4409d545f8b32517aa16d457005e50b29c0d3811f6151961d689b6a8bf03bc0a6540f8ab63832991c05100aa096a78fd40f079d00ae9918f1f0056395c0b59445872e16cc73394e305960ae4a3d815aa8170b2c0ad5401872e0ad4a2253819efe07047c9537581de1402991c3c51e3d4aee1d9828b079d440e1cb818f2801081e1cb818f040d3c7e1cb83b51e3e0f3a873c00b003a0412792d4590062003c082450b8652142a78fc02b072e1a3c1e3816b028216cc73394e30d0a08643c282bf02b53c1e31f865c91af133446b4ee9811a052a75ac38d108906de0db87f2805700ac685c3b502dd05de1c692ba800305dc0004d0589c626ea104c5c7284100ae015816e808f02cc78f402b8056077c023828b1a0a08240b581412816342c32486450f29342e19e83430516077c1cb94131dea004c02a84db1a163c1c0c88221024a) (ReplayFast.packedGroup 6 0x2f0c71481151ed138ae44a816b29c63bbc71593a3277a31863ce8c609ddf4ee426d8eeea747431c35390c49c5705aca718a7d0afe15d42be889504860c1c33a805111d632943288fc10c2a184c2888e079c4a3f1a652ce2f196a19ec7e14a7d94fa314a183c7b70afe15d405e93ab000a4e8c0ad4247860e091a622c16b07260ed41e780e30516469c0a092db0e5253bc9e993d7017215fc35086a31cf6092c1bb83172a9e0a8409080130006014c475819320ee538c7159423188a1964acc84dd194a381c86c4c458ee641f43778c4b18a62fe45ea8c450cf6237aa11cef906663c2283bc6110c321dca715d4ef0afe1ca49eb816b29c638ac32c959909ba3294777ce0724b538ae394877881c705ac1c983b5079e469c0608cff051e038c44a95951a221a3c77e879d01d22f146898e2b075e0454abf40e382d60e4c8d383b5079e0a3c67f80c10e5253bc9e9857f1dde41dc18b831301c6048400180532ab219a4a118778aab305acaac93b909b63d22aacc09f1dfa4e8eaac8108a0ef0a3c98686550c8a000c02f86a50bca19c40cc8227013e05449dc84db20ee04ac8424eefa9de15fc39493d727a605ac1c983b5079e0a3c67f80c1234e565404f8efd1dde0c5ca678f469ddf4c3432a800f2ab24cbc24d4ed3a9ea0dda6d2c79d178a36945048d129b2f365c7694e0582824e8a44ac89517f20cd46284d119dde1b9c5e18d111c520ebc2df81152afe26dc0748efd1c0932c608a81b698f31e74ab14b478e320ed43db92df06ee094c0ef935f18f231b45a385c7053249046585563978a36946b18e1b075a559c76d45fb8bf6558aad4c0c121654e8e2d992fa9b4735845e18da32746569e1d69566ab4b0cb409c55a3996a2f0c70c953b1a2150be9658e62a79732dc5e28d132a76386a77ccef916dd4ef6a178bc2a1c318843874e25a1c238946b150e18dba4f2a864d0c90eae1d8c87050c9a1821d5486450c3a77a430c3af90c0a77b1d8c9de55a1877605041d08e670df21bb496d83770bf600aa916c6971c0e136c9dc922cab170c24ac5559f9f821ad47e152d380a24b4a05fc005017d42a685492d90c3a0664acec005000602f2854c0392756066400785e705493b8e9658ee30b11235e1d780b111ad425685490950382430aacdc17f00360044090831aab33196430a84dd0925565e34586f90f11565667f84db277242faac9c08b07524d1aac8d1a90ebe46aaac7c3b5072a1fdc30986110f1136761d6832105323672ac6c6830219562e07192df8da60a92920c3ad1b3920660c18818a3eb490491e91f525be07048d855898d6a1e0491e55879d964eecaa355858b561442ac1c6190e2956061ce8efca81f044ca07557f82664b0c0ae557d806255ee9c9913483fb060c143833303f955e6046947b108955de0ad918f043d55d60e08fe0aae702c44db5533a61e551a9e5c6db1aad4c569e594f10f112076a2c8031001e042240cc1fd18a5203ea9981608f8b1cbc09041fda62a07f440c881d101e1f140e986bd2a414c5635a86b903a64c54a905571872a55261d89548aadf0e544b342b186f60ac2ab6c03d043d55ae10c8290aad33ebc7d8842f1f5555460ad88292aa1559e3f9883127e955960eb838306c14fd614c832327e9049e30c81410e2617d4151812706ed40ae19182b0824f049c0f5815b000a40aa787c09902b5381e7878e070cfa32da787c6791e1d558e367802aa6534ca476d50a3873e428a70fc0170022387a60cc7a51831558623286048dff0c7c37f55598b52126caac8498aabf087c334861d0d2102ee00b8011017501f603e846aaabb1a143458ed0aab71c9c9f7555987de13729d1cbc31b460eb49d1555786460baaaaac5e50e1d389636f8e249e4315447904e0d870a03b47068e86aaa700dc081555181d20abaaa7c2a3062517ee2fd801d0549553600a80070145552e00a80a28d1f0e7c347554986820f3a4b3c5ab12cd551e23184b9095d550e1508314a89b4ac4a26553f90760c7c9a9552f802e002405054af8b5e52baa95c59d1d9553ce33b94fea9cf0e543c554af8d121be43c353a787724e9a448c5af26ae1e2c34186891121523634f84aea8db1bec3c340bf800602fa72fd4e720e6397aa26c83b06f9503e1d6882f25620b9c0ae819d015a096a9f8c0b31d114e1ea9f87e6a6ab13a427382a4a6a70e941be407b84a601ea55fc619157d4c4e30e93128483077c96c822100721d3a05cc24101714c5640787cea62700cc0cc52f983063c5a11fc0ed27d908ee11f83590475467630b8222912b0ccc19d8d608dff467444a46ef8dfe1bbc01552438b3e3a1a8ced52f0781429637f877a829b0e142cc80f30299425e01881029d6f0eb475b50538bc61c3a77cc0b31a9d3b4e5fc8323181139de02082289c1b1f9c41582ae9b9f5164018800f0205367608c85bf05d652bc0b04d9786520ccc6904d8f800e003c0334be98b3e0e34a2688aa91eb089411086eb807241ba373c275050e2fa22edc0170012028a251c57f0929033e37585db0dcd00ae3508ed2804305bc067839b004200ac1d984a3079a0d0c72b89a325b605ac2d994e31cce1c1c16582b902b6507434a80fb091612443fb88f517033eb435e8fb091eb01c4a2b805111ea0154351825e894700841d980cf073600ac72b83cf09460a6c8d38d8f283a)) (q (ReplayFast.packedGroup 6 0x5182604c08d150d2fe675b89fc97ab0a6c1dc8310978b16442c98ab4978716442c9858f161d2ef62af854d0aba37a25b7c10100cd2d6e8dc925a968f186c1fd4b338c363b9255fc03105b129f61dc87332a9d1ff602b87fc946b1fbc0b049c1811e022c54949a3934627047c081c1298527064d181c72985268e7c58fc1037e530a4c5cfe71f1207047ce470d8c3e1c324b6c37106ce0b6247acf931f62071c7d346618c2e19823a3c08d157909f613e874691d74ac49b648cd8732050444ad2db1e1a0dda40cc0cb1fbd1d1e3a3826d04d22f2a3a3cc5904f22f7239fd1ef05c2454a373c2d50d9615fea9e901688b315342af85571c4109f613e827105062f22187c5b70a5105561d7813f02a90c1e2d5946c85e7024433e94a71d0509661b187968487024433e8e5e8483399ca6e94e2846b186434a41f18af653cc04341d18b564d9c3c541b98aa20454aa0898282ab4ac4417883502ba08d41734127830634ba04dc16f012b00841da816b0726050404a809b063a049c1a5950b02463c640aa81d1050e07c483f8cff03be4d8412d81b91ecd07c60b58393012a026c09383b50696542c0aa81ed063a050406087b703be2d1c1bb87952152568410f8221013e4de20e8cf19076a0e4c5998c4b17f2302461e8f09075a0c3c2df829909861fd43f992410f861f6c38c87950d36551c2588c330a424ae477e41559e32048c0b589a302aa07440f88183226a39d4a7893d126e64c548ad915720321e049b541f19a422dbcaa28d4e82ab3a9c7518b3317f22f546048c3d075a0c3c14c838319aa1fc41b081f103de455ca789134824f0f3404dc095076a05ac1c98141079e099c6cb809b024e542c2e3935f0f2e1a6c38c8da302aa33fcaca828f0d1e36920aac3b507260f3c0a0809b024e542c2e387970e32368c9af864125b61a847028c78824f365c0918f19210233fc77c8f0905163c5c0c1913729e24c140c980332b3d026e0608e7b04861edc9da8794812b0ed40b583930282025404d86e702aa049c0ef837705e6096a093d1a7012a0d041da86e7048205540938b5b29e2096477c8f1725c23c2212cc3b5012a0d048d386e702d60e4c0aa8241024e2d6c4d1809b119a1a8c350814125b642dc328874712da225485e85b30219049e4d1816b29c622543288c61216e1e74093930527fa32da120d3bd04b105560b58393076a1b9c8d380950682026c0a092db015a05545ad824103be0ddc17982a305ee09749eb87970d361a8435185b504b20c1c1438651247e1cfc91e86191d4a55da183cb3312da312c61e85ff1d121a343fa8c330f86551a12ccc51050e0c1a120c3b5012a0d040aa8b5b015a05ac1c986e7234e026c0a092db134653c412086a10d460964129837705460bdc18384591cce1864015898b12da4b844e04459934619dc55f889523ea194439f923e860f2f0c70c8e292a4e011a120c15529e2268c1da809506822d6c0b583930dce026c0a092db26864d7c39b830105ee15d412e941d03ca02f40098051021a4e0453e415582d60e4c1da86e7012a0d0404d8141060e077c12092d906ee23d41108ec1013205440aa82f70332188c9dc84db0f2e11642be8519177a4a2435f9228860f05aca718393076a1b9c04a8341013605044d1922d0b6223ac35086a304b2094c1bb82a305ee1e5c2bf8819060d23ae0b586e71346538c04a8341245a16c41c983b5013605049a1935f0e6e1ccc18082f70afe0c1ca0e8819800601444758193103222549c081270c2a020c24d48958f3a314a40cce2f196a19ec7d946e7879a0252093c79d18a6358c0fe8cb6813702541a0831d234e0ed40b583930dce030467f83cd013634443ce812716b642dc3a386a9217a234485d412799fe0304a7190b9178a386c68986b901c70ebc9e6409b812a0d040b58393076a0f343738cff0182050496d95a30f3a4f2cac785b31cce538c85b81270c321d1c35486f3217a42ec3c8942e812b469c1da816b072605041e780e30516311444a809526864f5c05c87970d421a8c73d824b06ee15f418b954f05420484001805311d6064c04d81250c32399c53e9423277a425204dc89502d6538c6528a7d2846185430990c90a223be478b8e250306470204ad1a702d60e4c1da8c45112a0f3c071828b02824b6c39b8733048e38ac3508e7b048a1e441bb8e050542562c53e8095024a53c484a907d0ca24ef204ac16b07260ed41e7828b112a29f473d826702824b6c777846d012a28d4015809b0006064c652865120fa184c703861500ca4d0486484971df23c5c041879d1031381e0388453015e381c864507da12a46f4703d2f91df132969de8e2f196a19ec862409b82d6225477785b107260ed40a092db003e026c0ad945925fa329434c8e069c571ccc39b91a702d60e4c1da8c45112a0f3c071828b26be15d47158b5b20fa4e8c9dc84db24b21aa492e507d876a31140b58393079e038c14591a70e6e1ccc9af8e2b16b653c42ba8141048e4b6c132837103ce4efcaac81210026014c83e555982d60ed40a0839325b600746c7907d821a29f4a1193bd20f94e8e1da8b5b02d60e4c44a814125b61edc0ee9559002601449d1958d284555660b58393076a1edc0ee8b5b112a050496d80bd2756001400c815b00ce04249d194231cce1a0c9b35423912a29f43288fc0a747) (ReplayFast.packedGroup 6 0x60c26784d700dd049e09383e31a5236f40c1855323b9049e93d91c70aa6049a0abc0950c22185c32c87690a92181c6da8c0f29c6250c1838ed50f1252bc5788d271b5a31fc6d480f30306024433e910702ae40ca303c5490c2219643b4860718561e1c2d287af184d181e3b4876d0cb2185c30886150a92181c19786ff0f5e34ec6d7818318663b543c385a5192534ee3b486590c2215243d786ff18660c1c3c385a51bc930ce3948d7e8dff1da43b686590c2e184430a85490c0e1ebc19786ff060e3b543c385a51bca324c46fc1831b5d1bfe14283a506f61c643938deb022e1bfa303c7af0e5230cc69d894311be181c6154d3b9a7e535469d4607864a1c9c394894305ae37ac6bc86071bcd36be8e091b509ea46ea303c1170a8e45943038fbe9af303a419283a501fe4afc08b83c1107e1f6ca8c4c339afe250c68c4549812a184430b86590eda1da42a487a51a4e303c38c87290e4e359c6d78321053249045c3454985ae03a43d28c0f0e52359c3938daf18662bc407f8dad06521522619cb87075a04642df8f1691d31ca43938d7891bf099c13f8285124e2f322a4c54707d5137e925878124910fae46f926282973ee427a8fc6812b1db432c861702960a1c04a83eb09be01c47c48faf26c61ca40df8f9d049654021f5c63b0eda179432c86170c2a052c3b486110a9218041f5828711d202525f9cfc30d4e3f12474d3630e4e01c43714849837e3e6a371c6a5286a3c4c3d881bf0dc6092c7d484271f551ec67dc84271f751b8e7cc84271f2d02563b4876d0c02196430b86110c2a052c2a483eb09a20254371855d050e1ec426e806f251648a40df86a72402511c94647b189ba3f7a371c0950eda19642ae84df80e23efa1f5d017050e0fac6198bf3192e3c5469f43eb8e7a0f2c80b807107d60ccc1948d3f291235fa1f5c3bd1f7e3f0c7c08fb91f8e00b427a86b907d63ef4424884b116623a446186e3019e177c0c1868108da137c2e487b09e2b060c19991a09e273e0c2138f8491cf239c77581bf28b93bae3c08f8e91cf1e047e98fa3084e239c7ee4ddd8b0615e42884c4b8b8651ba621c65900e12fce1c78d11079d15260a586110c2e19643b6854917e601c45944bf38296184430b86590bca1db43b4863b17e530f62d4851097e72fcc61e4c1f8f021a9c7e38c1f1f1d30f60388287205e1e043538fc71f1e0a3c60fcff9037e092c7d14bf38f46307c04a4b299f1a3f0c0df8fa123ae04bc7ba4ab18e5e51a22a4c6110cb21da42a448df8f0249920a5c6150c22185c32c85e50eda1da431d814b11be2fcc2d190950966307c0388b2915620622610c00f1dd52ca65e68c2105021ca46008167165237745544ab18ab2153c61e851102ce13945988bd318762ac4059859f12f530f63938c4298670e4478f4c1f87220ed49b183cf05161a925f9c14b0f46025246fc8df17e619e43d18c27098a1c9c62584d7286a30f4203928297e71e8c61948df9e26307c33c8f151846237c3938c2491bf151c46f8bf3071e0b4c14d8c01022e0b6c8c14f158b4214442be84d90bb13c4e0388f13031215642a78c2f0d8230c2789cf130cf2131426c92769e271524218867900e213647f1454980e206267f487811fd5052e3b48611202e185430b86590eda1cf4615814b186e152478980711f123fa47df8feb03123f32789d0170ab2153c6248c4f0d831684a0d4549a02e30ac62986c10a921c9c62746c1a02e30dc615873d09ae1b025e2c67d17b11b06262806f25164a3c93a9257031319f415583e3031213ce9cf80ce829719643b48611202e30ac30a90a118a6133c83e84f3189216a428b851101d2160c272849b189e020c2db8151156a2f140a588730ba513ce80b84f30b622ad4629858d185641f42678c4109ba16e424b928f24ea174c04184fb284e2272279d0171856314c83e858d099e310426e85b91e26124c9478f1524ea174c23084f30d81428632c87690c22405c61586150e32168c84a8c41096642846248c411856059c59b8071156a02cc2ac85991e963fa44bd80c10d762f641458faea143144427084e5189e2cdc059854f26b942562d193ff0bb141f62a48553189e31242d4941aa02f0e543c44f3b8b1a16dca0a85009e67169c0ad4f278b424ad278cd53128fa1a4278bc177283e0582786ce87283e260a784c3bb0f293bf631e84189df31a0c8504ef1816e50f2777c0b729c13ba60a0940085d30cfc1744ee58b3a3ba2756c7031d593b561cf95969d830eb47784eb983ce3ae2727c3991c9d3a9e1c295289d4b0dd4021867706d2089249ccf3b127139461c48e509d47072c0de92029ceb3f7c7e684331fcd397e00a8104829f0e240a74e2b87460dda70dc61f080538661d489829c0f017c8354da5816242b26d1c0c9018e032c7994d97819a3c9a6b1c00d00060282690cfaf1a423d2a599c4911665353e8eb85388ceb163c2c68c2e83d307a433a481990323d2a65acfcd196a3f9a697cfe7038a3e72690c0c71e69344e1cd878e9a230dac1b182d2814b005400380a499ff03840824cb78b661e3a47ac3991da9232e2c988ca839f073c47a4cb588523f5a652c6130c2e0b4a63cc0cd1e69318630a840098b33cc47d380cd1f7931461c482771ca131161cd95230f1d073e62281c5039e3e52622cf9f03863f0214ec29d053e))) (q (q (ReplayFast.packedGroup 6 0x3832493c33d124d309e0768136947b4c9423180b7096a50f2514c3af2ae5288e1da837694370a1c9c04a19a2860f3a50ac55f0a9a29b2507ce19022a55024f8c0b71e0127ae1ca94c88f0740348059009055607d43c14981876a542a4bfc3a102b5213e1c7884e924316bc462490585360ee4a8948df828216cc965484f85360cf416a47b185360cf41d8831087bb551c43787e285d30ee417440c5909e1ec406285a50be217a41ee836f0b020da43c594c10f2d213e60f87b19166031446f87b10b8a17dc2f4800b003217642d186910146213c50a8a23141e24142618679011a4182427c8b3018a213c46fc7b10b8a17dc2f885e900260f741b792e30f321a9446f8a1514aa13543488a290cf206a246fc5f10bd2197c2fb85e90026002c00c84d50d22028c0d4802511be257c51e80b31ca6023449048df92fe19e414588de8f6305042d387b0927b0a2c973484f87b6004c00583d9109d03161ec83db018a116c009800b00cd237e3d289f0818b260406285d91166309c4f58167120a002c0098069003216842d18a1921ce283c05180ef011a3ca2062c0c5116624f4005801300d200742e188df1436048408a8f3e93030f74062800b002601a40098980818b22cc0624c27984e0f740a094709857170c29c4c2791661e945118c1f8b4a50225f9c7150ef525fe33c867b12fd2ca60e581bd24091c6e38d922095ef170c29d4ab187664e3a46fc013003202f2459c8df084622ca551c5c70b1129ce213842f1f9d239e37d88e6924f0e3ca6441ad8f4606b453948e787b20f7cac248df91ce108c46f84dd124d237e21188de835b171c0d648df91be1374473c3d911ce237c55184271c820f72557c4351fb12a8e47388df07b6390c1ee48e79c8e249c1eec3dd07be239a493c3db07b23f347eb84251fbd239e2eb85d50b11237e1ed83d911863f242158fca918710c42138fd4916b200475a48b38026002c034484f80ce115a0d6c3db07be06b2400c08d27f11ffe07481768f7b21ac23b47b18b8a4b2a3c4c7690f251c6e91b852722a51bfe229866285f30be4a4c46eb8bc617b434a46e581e203b455746e397ee03bc5514681966618240ad4629806a2092303c451109d15062d294e68a6b150497285348c0311243fe45dfa5d6174a2a9c04f1169152601e90fe8a6b1d649bb44f38f6e077226fcd7d064e36ca26bd14109aa472a267c61f1e4d110e43687ed1d050aee15d92a287d71da49e1415587520dec14c83c102aa20ea190c0ef270e517a179c0b72a75055e33181570c76197a142c39b0b4a537a0ddc3b50f2d0626089936d064655020c3c2c90dd506161cb92bd1db1049e29a9434819f1cbc08f404584220112061c6372741025632c807100db18540618fcd0c22030c7f4876d0c22055c0618fbf00da025430b86010ed21cf40c48feb1f120aac01686bb03163ebc3ff88011166230c06786e507c6177c0dd8680818701b40ab80950c2a184430b86590eda1da439e8127030a109c14282f3030e030c3d842f381863c4a142c0c31fb9061e01684f5055613cc87441858ed21db430086590c2e185404a815700da1844093873d030a3ee47c18fd30d760aac7d481871002230c2ac80ce830f061c0ddc1ed052906167e18ff51f1a3f4427a82ab005a033c9cf818a824f049c7e18fd10f4a109c7ed8729239e2ffca348f7505c23e82093c7811fa61c9c21394351fb901b60ab86150c22185c32c876d0ed201b40938c4303122ca44738eeb0e5e07240df902f0f02307c0dd8fa2824f1da43b686590c2e184430a806d07d6055c26f8127084e10c431d8185288649420c2c78124be133c9294127a8ba2ca2036c1570c2a184430b86590eda18ec0368c43024e099c26b412798860bcc0938157012a19640c287271b9a030c7eb84071b910616194854f1b9a1cbc6b9406d82ae1854308876d00da0a1c2a4406d850e0bcc09380950c22185c3b6876900da323449383331a6501b630b861502ae1da43b686590c22025409382f30aa606140368d3303060c848d18d73084e1cbc22191a4830b185430b87691efe0a140c2406d8eda1da430b8d111e3a0b5c179812702ae025430a8659006201b4028805700a6015412d871b19ce35cc0cf91eb084e47a22a9d1a91f5e48cc91a81bf055647bc6998055124e515464681f9208515267d3920b2422152421384cf2419152690a86b9241d0bce3b686590c2a055c62180c3066e0bca26bc5e51f7e2fcc39386e285e71ec47df418d805a06320c2c1570c2a184432c86010eda1da439e81852466487c90a8427037e3ecc91191f31562110a0c2c185030619f40fc854905e61ae491784d7243515267d48fb709af0fb43de80ce85e70bcc1f684d7109648d446180ce85e7482c81f81bf005e0bca26bc42707da212c46180cf244a18a482444cf80ae4c82179d45b23d10a167d484f51f6d09ee90b84f52415049e0ab80950c2a184430b86590eda1da4a718943060e3b54a5787870b4a049c142827b05e61ebc267832f11bd133e6a283e30cfa0a5490f42f385e61ebc6ab42f3865e060c8df867d0f5e37f213dc27b0f5e32b213dc27b0f5e327213dc27b065e1ebc636427b87c6131426b9244824f049c6328c85191232042a983e324fa491c15591c4824f09ec0938d2d1b722bdc0c182f2824f049c33e8d291b7a) (ReplayFast.packedGroup 6 0x26bc2e185d909aa100c34a846b223207b42c4860f031a1fec9c580c3223614c4223877891ef002400d8363074223e408187b3137203bc88e85472a1626f23d9c5a5060e1bec28b877b0a2a1ecca2947c582d23c7447b87c500360aa40bd817d002205fc1bb83b3023e24ac4ca8113228e067c4b14e8b876a4b6a47bce8b0f8a006c154817b02fa00440bf83770776047c47688f70226451c0cf88f09d17006c0048f1d02061f14076817b221a004408f90ed0226045c1728e8b12993a3e2e3955a9d171c9c8904e4b86460c9c4d647c586463c74194896285530024008801b02823c7408187c5023e3d24154892b02263aa474581311d5d0aa600d80110f8a047c725817b02f23a3c1548e9f05c23af2747ce8f05c23a2a7a4c01b00221f1408f800902823c7408188fb135603b478fce931d1604bc74c47c586de05ec008801b02fe1f1278ec009003605fc0bc82d305a21c0c0824f1582820e8496d4f1392ee1b744c948f392ee03b4479490b921602cc47647c586221f141894f01938a0cc45054da38f5a282c3cf8a048f5b1e9c3d68a7e9b2f0a64aab4a4f98da4d0a39ac73512e509861db81df04c205041ce837705420a8c52780930132007a064c0c91b46365c7a44efb9ede3d740958fbc85ff098417f825a9df33b9c4704ef1850e55a2461ce7511863bae5398fc89dcf003400180a29db34e1c0bb4ed18efa165c3dc43dd87ba2112753c5bd097a101c25841e783ce3be274bcedb09824cfa74ac7251cc71a8c78448a7914e0352729cde50f2d383634d93629a0b1cd439885fe98a716ec6d2450181165494a8e42178a02085c4c14a4f83be096c96c8a4f043d27362e281ba900f1454403851092e7171c3c942358b66538c7338dfd0469181eaa081608b0f0e6c3c544a3816612ba249c5c50b4a1e5c6f28798849b3bc4992421b822a341210bc87b0fe5082e105821b06ed081610b86070c72005c0bc817f001217ac9c69037049a314c249820507960a541cf85870946125c059897314721e944f649738972436486684752005161e52887a513e508161b48205052a0e4c05044a392b61e9449a449382fa05fc00b826706ee15ec2c081410b0e06a4a7784931d2a25cc49f8a252a8a273210bc6070c72184481b8216849b09341da8292842f19a49f383bb024a184410b8e0d09461da437687970056160496d44a38f1615d42bd879725b61ed210bc6910d26085c10c938925b61ed43cb85750945383610b83950529314e028824f27ce0a3c14983912765306660c87af0f46307260ccc1918a537f61cf90a31daa1e3434285fe9bcb19043c68669021936f63948e389b5f017420d4d798cd2190c2ff4d5789c616dc2954c458166118c25c8630946b170c84d478f8b7628d42e9473ba32e1cea01dc03b1666100c30f878e8017002c622489580162252466c00b1199074600581d09a8b002caae489180162242015c00b00551bbe00586ee9a77002c9ca4d2d80163bea636c00b1da124e600589388f6b002c3da42ff80160bfa177c00b05dd31760058e629887002ca914b3980165292558c00b27512a0e0059366912f002c44b410d801604322ffc00b0bfd007e005801e94330e3c50c4a7da63217b42354a6d8b8e1c9c3c94a5b85523a4218ac03507f906ce81383150365295662e80b316710d9e1b8836705a108a602085dd042a08a2036c6630c7601b432f46e58dca0cd41988c1a8dcb2fc419c8bfa8dc71b943714a4f8016187417f43e980160fa40124a49800e4f8a521c00b14fa00aa50fca1f148641742379058948711cc23a9274943f4a2c832847124f521a643d8868942b17143c949f787721e624eec28701a925661d8895893a70cf4998499181da1e0a4acc33d213922ce13c89b683974cec45981c9039606f48fe48b3916606fc8f8491b876a1e5246fc1bd03963e7a459d1e70382484a2f8c5c10bd354cc99243dfaa663b6a1edce6707424dbc2d986fb0212056a1eccee71c31090e13c8183204903162dc85d2803b16ec2e940198712090a009c0b32a8d002e1ec88b307b6004c22a80c5013617c42f4800b0cb9004e06284b309b6031404d800b003a004c00c87a30f522a0c527868f017a25644c880b30502232c48d88df07be171c0908a6d022a421a4afd0f702c5254633e8e969167031404d800b1165252e1458ab087bf031404d800b07b60f7c50a85c70a72031404d800b07b6007400983df142a14ec39c811e9167031404d88b30f52287a499c28901a924b62c98c6c8bef0e3c62141ad8652458a005c1ad09a6474400585bb003a004c4fb83b52a16048452485f70a9a274c75b92b11136174c3d1858d14aa55bc52141ad8b92002c059816f0032004c05e800b003a0ed4a8581210bee24b408a81ac925b277408981ac8bef0ed43948341062a0d942fb41ada10e155c2a681ad2ade296a473c1152109002e2e4816f0b92002c0b545f78bee17c439493d30682552418b824b0d49002e1c983b52a1625442a6801d00260484005811712661ca49e983412a924c3418b400b803a002c3d1895f26de239c4968109129603c48784d11a8be03bc9c84cad873e1e3264ec38f06865322649c86f191b1a6c2574c8984da28a2642c36729910626078818898db174c4398ea698cb1fbc2e945a98b521462621c343079d30ce19481830532)) (q (ReplayFast.packedGroup 6 0x430a495c3cd1205244e05884cd259e4a6a487c3b70635242e14280a283eb05f40bc8267120607d41cf821e920705f40bc8395043e02a247dcc53016243da0d2c0ed06664fb2000c19f034a000247cd1a7069923ce19c832713c123c653287a114bd23b62dd936c91cb0ea41d2892e9163170c2ec47fb8ab60c823d9c7a513c91eb604581488bfb1e943d58a7e85570e6479942a98f5a29d43d08a78818b130406241f98b6625fa0fac289050225e2054c3b5001205f4008817f002e07d41ca8f1506ee010c012867726ae02a20fbc44f0a2d07d60fa817d002205fc1e481f683eb1ecc0fa8993071e07e44c680a30f4626220fcc993071e17ac2fe873d1e261c3c1c7897707261e7c4c482a911e60cd488f41f583ea1ecc155817b02f223940e583930cee54bc035845108a6125c33d867d147101ae004801100d507de1bb81412a5e00920fac2ab0f660f241c9838f0012005c0fa8961014222c43fd8f2e83eb0e4c004801711ca07dc05081f483ef05e40fc81f71efd07d60bd81791e5e07d47c081c3204523961c9838f06f2002400b88f112e2167c050951713521fb447288f10b3e258c004801b02f2040c4c847b382fa05fc3d983768f07466c0e291da8557010c96d8393071e0de4004801b02f2005c05082ab0f8a040c45889a911e2258c4b889611156167c07687ed11ca0f243c148b180360024081817b02f209e44798f53037a3d52155c3930012005c050838f02f605e43e283c90ff6409481d903d037e23c44b1897105562fa23fdc17b02f226a47d38f7f037e3e4a3e2c0090022019a3d9c0090022005c0a080a100490d7e2fc85f30f2e1ecc3c942a98012006c0b38102845b02cc95b40cf828e05a2051c0a3019e0f141e68e1f031b17e42f986a526c5033e2fc817d02fe0ed44e693630c0a387c1e582a906ed028e0c685c3014617ac008801b0bfa4cdc06787150bb236f4393811f0ee24c8429f40cf831a170c99b8169019e176427281410b8617e42f98011002e4c6426a939a819f170c008801b28de033c51a418d86be1fec4fe8169126a045409f80a30f8a0e1c3be85a70b8a36f42ec89c9031a12cc7258299075a1fc43fa87f324820d843e888310e320b9c3cb83bb132e02c411680d48ff7028c3d287c5938a3c04505895b14de0dec1d48e19256220ec1e0828312e11ece1dd86a486bf26b405187a51389030e2d085d88147028c78a83a32a2a538c73383a10282030c2d280090022006c084816702b6020c3d9835f126a03c42708275132e0edc08f89c90226392c876876f0d7e43ca270c083268e27ca1afc6d907460dec1af80f106620a241e0883d10520ac414c8dbd125d0d7e36c85a5183e0cc4078837b010619dc1d185f9002e12cc2ea848b08d6162427087c505620d7c5128289268d1f16414883d05120f021afc59507460d7c14c87c5139e0edc14488b113391f1609f85c10ff51ece4a389f905124d1c51f40a38186002400d810311da1ecc47c80a301da05f40bf85db11f639540b4839506ee0ec41e287c513a923ee045808d130a1a3c51540a3870a05f40bf80f301463a640b483951445028e2ed85a528be15642a387e3256205a41ca8e691206170c2ec80a30022005c05e88fb1421028e0b485f90bd605f40bc84d50d2a087c05183c705524b6a47dc17d02fe23ea481c17d002205fc00b80bd148a23ee0598edb1cd638aa3d9c5a50df614543d9945291f3006c0048103018616942fc85eb02fa00440bf8179002e176c47d890f01e223e42ac85471206244c2e180bd121617640b48e6b09aa0e547348695124b0ddc1e3821e91f755bc0b448f982fa05fc74c8169072a0ddc1d883c50f8a23ea476c8f911d91ece49587b291f3006c0048103018623e4199892291f3176c47c80ed201a022c046893f0d1e24924d5c4d50bb123e647c89ab011a24fa4d5c0090022019c2ed80ed1e5123e62ed868f11f126562ac8d1092570c1c37d84870a2d23e649280ed01160a049f4900a8bb7002400b80a10d1e176a47bd44d1db51ece2fc85eb12ce0c1c1cf8694831b2fe44e440c3818606343d9831d02f605fc47c872f11ee0c4a47cc31d13561f141ca8e4a91ef030c3d9831d06c636f44d747b382ce392c4ca418d8f6626e4061831d02f6004400d89bd1256063478a816707460484725821b29b626aa0c6c8f90f6626e4061831d125623dc0c687e325623adc4cacdbd1355063647c87b31372030c18e817d02fe26541bb818d135a0ec44d7c7c513552656061831d0551063654f929b031923de2cc8363073e0e544bb89ad075223dc3f887d32a2d23de2df817b02fe3adc0b091e313551ece061831d0012006ca8a81030f651fee23191048187307c49580c3137a04542df801b0022048409f85a5001217f425988f70baa1bec4dc810909de138c2a38eb121e23abc077858911f211841d094e302b619dc23f80832a1226c2061c009003623dc06186fb0211030e2d2892b01860e8478a816702b60e8c4d6808305124d1c4d940c38b4a1fec4dc88f901de030c4ca868f073e028e004817d02f2005c0b480a3079a087a4cac8f901de002400b897702d2028404583c5072a395496d48f79cce15040b447fb8df64ad20c6c9770d1e26c2061d11d02f644340bc90fb1d26169447b878d00121ecc4dc85f90bd6005c2a38559137a) (q (ReplayFast.packedGroup 6 0x7260048d44837b0024448402b801200aa0c6c0090ddd05fe0048c6c82fb002497d417b80121ed20bcc00918b904a60048c42821b002459c40bb80122352054c0091145028e0048a8280d7002444b404b80120432012c0090bfd007e004801e8037012ca0c4017a86e1e2a004c0bb031a02a40044011a1f2442c0e091148013009400b81c90bf2002400883bf1245005e4ea80170bfa0094008801b01460cfc4e48935023e044c2fc817b001200440bc80671eca06f47b1401780d617f44ea80a328e200240be8011002e0eec466406b804a17e414180250bf209b44cb4025804a04a403588f882531a4c035c0250b8e1c9c1af402580d605fc094834f05860d342fc818d02f600440bc89d3004a515c0ba412980d60c744ea80a3067e04a44a68a6f148a27644fe83810b820eb41e092b326d904a603589d5014605fc19f831d01d204a4a3888e501fe09ec1c083c1107620fc95887db1c3224bc4a381170a8e04da13dc95b14ca151c507412993e624d44e485c1075a0464407406b8be6004497a82a900d61a4c4ea85f9031a05ec008801b02f236f409487b30e7e0c944fe8523226a06fc8a2406b831a05ec2fc8179039617cc2f5865d031a05fc2fc84e1299e452c2f9801125ea0aa44ea92110a4606340bd85f902f2072c270806b2422114422985c506be17643b485a104f6295a154c5f9031a05ec0bc91a523d606fc906417f82fe0aa419780110036047a154c17f0bf206342f985eb02f605e415483190cba072a349c5f9031a05ec0bc876503950c661a683031c7105fe2fc818d02f605e40bf87c5270105fe2fc818d02f605e40bf9113235247bc8a981bf1f5e4844035891d0846114422592350a2e487491084fb13f20c64478876d246d05fe2fc818d02f605e434990f9221606fc887891d0bfa1db40bf46938d2623fa48ec76f0ec923fe0bc818d025a44d2349c18d0d2623ce096813122951d962f985eb0cb91a4e0c6869304b304b47b3417f82fe05e44ea80a30b8a096416c469382fe05e403584510d261b6415684f90a2e26e44fc82d9073251c2349c5f30bd619740c6876f025a456a2fcc0bb0bf10cbe1dc832e8bf317e447989648bf30634054c17d02f202a41c882210cee010c74543c79f1a3fbc0e08fa0865f469c394892a840b0cbc628418d817608141e38205017617e4269818d0516264c4e7891d14a2256c2c9932c8bf31e8c102c18d017617e42f5817b001200440bc809b040a0f341e58e8b0516019c3498765035225c433d8960840b0634a83824f077602ec2f5800902fa004400d80170bfa36f4051950b0f662334a3888ff141627cc4fe859f098604a449a80b3023239b44bd8d3b12f10636149818d040a02ec4eac09b078f1e8c3d78a0a840b02ec0bd8179079a0f1c1e58e8b013616043cc89d50eca298c1028e5c93ab1e8c4b849d387724b6a2fec5fd14161e7450249cf82820e4c74542a99b460aa450044e189c23e9a4e2d4691a9d0c2ea5695010f250c16185830506ed039e15080e6937b188c2a449b388824d424d8c63927b526be04a90a4935b01e42409344934b16ac4d249a9874232da4d2c6130c221e1a18cc319280e39ca4cec63926911e162608784932315146ab42f384d60bca458c5a1116126361c892ba93130ec44e94905867e24121f5c61307d526163438ec886a711249f042f187560bc216fc35305bd17ee0bf85fa86e70e74abb429d86e60a724bfc6bb2b1125de1968f2092df0504a22496b875a4fd23cac5c7269a079c68246758b8e34143cb45cd8946162c05d885912c619d4251858b10b253fc3448683072a1a3c2e680bb0b1a159c3d4896b17a2311c14083b511221ed461c879505e61a8c5f2496b872a1e2c05d956f150631345eb8281187e02cc179935d17d61c6473149638b8e25561ca83b5127d19d6251858f0b262aac1d0867512ce1ea461a493f9ca64d7a251c59109461ea462a44a38b9230642e685cf0b22159c2b28569166e0ed4a858c4f022a128c60693d30d36310405984af261e057a251c3b52a16313c1d68eb713761fd438c87c30f2a1a6c2518c40925705ecacd41c98392002400889651247019c27041c982f60024008817912ca070c0e480671ef9242e1dd837691e71e944b847b38f662722465c8671d9513860bd81791f0206f47ca42b1863e0a6415840bb8176342c05d84e08f0b09a405a88ca89c33c540b541f58b763a6a05dc1f51e2a0eec00d801103ea3c541dc811f09c2242c47994e301761e141de83a10b4a0a243d589e112aa269408980b1210241fc1a4956b28151e1673381f489c307d478a83bb09c21e1449a890b140a07d4a718e6707423c542d28011132e0a4405d80b10432056c1dc89c926020cb4089908112070b2c1a4478582ce07d2270c1f502ce07d473387851e2a0e8c27082750776265a270c4e112691e160fa83a112161694004817d002205e40ad8167043e28144bc806712ca0cec13c94511f4d176e82086b9208d07d6a38890311fe24ac4858a050bb607d43c289229257022c04689790d1e27b2491c5eb20861d243aa875f20964124a6990448f0b51c448185db0b4a17e40be817f02f20a4c4b28295073e1a3c113878b0cee021c1dd87849207176c48585f30bd605f4008817f002e0e54481892b078e0ddc0f8865d12de248c4b580bd0166) (ReplayFast.packedGroup 6 0xf441ea88b486a70d4c035898114761e7451b43538b86168c2ec84b306a6196c318853b021e27542d183d107a639a4730847f1dfe1622318c4ab0966059c27284ed136212ac03589810c62258c3ce8a60936304b403883d107a63d6c9cc8fc88cb727242558071136212ac2e185a30bb2196c23f898107a2276435a86631f9d27661e88fd08cb712ac32d91cf1399196e4d884ab260e170c2d183530a7a191c9a893190cb62604398817912c654c45308561142d275e1ca86830095196e25585a302ce0f4424d8d631296170c9b189810b121a940d485e50d6a196c78249b18956170c2d185d908fa121ca3189cd0a6226c24eac6310f3a26048d3895713c626e452649b18b864d8c4c08589136206a44e9c6b51c9118c61e983d514a618c44ae49cf88ca00921a9c5c30b46176425583d306a6273429880711fad0d4e1e889cf13a60d4c9af49d39f9a391c89e49cf87a20f4c785913d24e5272629889cc93730eb40b1497182ee167ca5f494d810624f247fc8ff123e167451d481387ae0f4c40949418736228a3f0c7ab0fc110e61e883d30c9e12ec21c49338b864fba498c709220124a6538854f14411f8625589b9139e36f449884ab137227241e983d5064e1f844a08971129e542c53683bb0d3624a405a89331d4212b24a0c3a5128a291c089950b077625044cf47e18a9e045c4a681390fc2218a4e7c9cf12ad24c6498897113a1273e4b88a4c939324ec4b88a12937313442618a12932f50ec06a441b8832106c2f1800307fd264e97691cd1e6525e64ae816314a525c61d4816292cb191c9a848cf87fa0fec00188ce92c715642ad8a1c82c702cc0b14961816a4fca4adc7b523c125361e883d30875251e1fd8b470c3e1e1a4a0c0b1287624ca491c5bf112e4d6470c47e586fe0cc43f28e86900302dc0b144c5898a12dc509459787760c62255c92309aa12cc2cb84ab1282251440087a512b920062558597100223bc1e883d307aa0e84a7183190cee0eec49480b50d3e12b4438886708ee16543d5894912ce255a49fc3bd019d24be2d285d8924724bc49f8597095625044918800927f168ca04492f895617142ec85a711dd204e3da88830a55165e2558597126e12ac3d085c509560f441ea88130b3e17642d18941011a3ad43f4886b08f2248e25c8944923b525ca2f481380d612ac4ae45978956165c49b894509aa12ac4a093630d360ed425984ab07a20f4c1ea88130b3a023423c886510de12a42de894f12ba542c47cc79d12ad204e25587a182ce23ba2cbc06b126d12ae09f8597102623e425984d500d627bc4fa85c1095602cc4cc816307760d6c18c87a10742240247ccc1f0b2d204e2cb8c1f0966135440980b30162289c4cf880107762434466c3a10631204e1d483d107aa058c5138801121a0e84a7188a30cee2744089815d0fe2219c23b85950f562904a8a8a4c90030f441ea929b0b3a20020b1c3d307aa170498881628f430f441eb83d50b3a02344098865099a11e22cbc59709aa12cc46687a1144e17043d288f913dd1e862cb84b3119a0f441ea859b123a17042df8a47124619e41d6811308ee219443692b10fda057475a80b1121a267c0b383bb13ea542c3d04597919a251c2cb85a12811165e3be813f07ae0f544ad892f14b224542cb8e4d0fc6204c49ac5c1148d24be3be813f07ae0f542df8115125e24442cf8935102624fc53087e3075a36f44a6492f8b7e04fc1eb83d50a8e3b44497495b8b4e50224aac05728ad251e2e185d90b4e162c2bb88b10a3a23344a389550b8224345208a4d124603bc2ad832d02263b624aac77d027e0f5c1ea88130ae61f8c3fc936d234e253647e8e4d13ad251e2e188cd0efa2604a858727074614f4087893f0b821e944fa493f827e0f5c1ea85730ff20582466c8cd14e2170c49f85d91162168c2d38a671476247c077858b07a20f540468ee50fd221ac23c84b914a524fe4668a7107a6135451d8a53188a044c8d389e6919b0f4c1ea81150b8a23342ec8a53096618c60598630919b16fc2c585a114ce151c44b88cd110524d609f83d707aa16fc2a887b9125f220c44b492b81662432491ca47234e27423d0c7a1149924763be813f07a20f5c1ea859b1026219433c847691f3059c47c49078b4626aa47cc8f911ff167c2cd890691f31df409f83d707aa15cc41b87ed0f8623e45138eb5121923e61e983d51c1a12a2478d327106d23961eb83d3023214ac44487f91d6d23560598a52919b16fc44b88890ff204fc3da835b1305228e1dc8318912f0f5c1e981150a5512ae2e080b707a60f5425984ab10ea1fe49924891871e4e7242ac1512ada04223c1cb290f0520ce09c883301ad203e0468da5016209d487b47c59d0e42446cb47b587aa0f5c3dc47b386460c9c69847959c4a358471186e11c5d1da601b954b02091d962438b468e870ed41ca85af00111cfe292852122c11bbe01e874e8d27077c1324675a2c245b429091648bff17fc07680f115fd17fe56d80ef1a71062e156818a8bfb1b1c3a1885483174f1c0c54009801224fa2fcc00912a917ce00489628bd7002433a44e180121e52249c009149d0e060048d7886bf0024682433f80123792197c0091bf908d6004823486330024249426180120982161c0091485002e004800a8553002477141d18012074213dc0091c09)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e84187801d0b2604f41eb83d307aa2a04262877d0b2a20dc07487c309521a6c9af891b0afa15d42e384ff0a2602a428a40f38bca178c3d0830f0a560e540e884fd14c210e480b812901e6270a21cc5e50a56178c3d0839503a20c3c27e8a61095600743458689131e28dc04880ef087114ae295848c89571234255852b8f520c3c24687a3150112ae3d0830f091a0e5427e84c9095628da27ec7a909191316529830f091a1e7c52644ab8b5e1a243c640a38b56028c3c344778e06213a187c7b5061e2604a85881307460eec2b98999100227d2187c48d0f461ed400e87a1076a0c3c27e956f14b211dc3d388c512860d0c37e86f10aea16bc0bc861d14623b5416b84c9130e03a4048843888ef1234187894f003a164c09e85d1098a291a187c7b5091a1e8c3d0801d0b2604f418785d108ee55bc25584c50b5911de00e848d0b2604f44ae84c514a50c3e3d0848d061e132425f8a532ade289c52085af01e623144da430f8f42201c00e848d0b260f5c1e9830f0ba61c6444d891b037621bc440869b0afa15d4318852b0fc2294c08789d10f7a53fca73834105de0c5a221c44308ed15ce2b9848c861f0074246859307ae0f4c2ef830e900f201c2464813930224da403c5b70b7624dc4c0894e8fc312344fa8a47128a294c472956f0b5911e624685b707ae0f4c23c47bd8546474a3dac7af09191e9e52c80f3137d05860bd879681e7123400e814d01e61f9c43d81608daf1cac39180248b2b007409e83d707aa25c22aac5ab0f161e1c1b286890d0605fc24993ad0055140e281887f0fda05322a5c4eb0dad05f63cc823306c605f42c4866b0f19140e00e83d107ae03cc281452f810603a40fc416386620ea447b401d82c6007404d41e183c607849cd447982323adc9ac852e803b11e400e85570abe15344888919122a13944c08e8f1202152c3d3891e8a9716ac37d88c5100d11e600e854b08f216542aa423594da538c32182348b5b291c2a28a40846b0e8453681bd0cd208d20d5c35f0bd625cc1dd81aa8b2b058c2d684ff0b2a05ba2d6c5b30be61e822aaca670aaa15142d68a8088f3152c00e84792a2a15342d6c7af09f911e600e854b0abe1534540847914d516562ab854d130229622a5c01d0a96157c2a68957129e26042ca454b8b221e7c2e8813f02c613140b78a4d0a9a260452344ff89fe29ac2aa8a5889ff152c2a28a608957253c2a2894882c30f441eb858d09fd00763f0816102c6007425585ad14f629a40b185b30be6280c3d58a768b5b05843f0801d09561ed43d48a810b6617cc3d78a06897700ac4d38a4d097e12ea23cc5ad0be611e23dac161003a1ea453544ab895629ac0b1879f14d112ae25588f90b761df42c8813f0f6a1fc43cf91a726da278a255c1630f3a29da00ec7e102c2058c00e84ab09fa1e8c5348981140513f65388981141912ae25581630f5e29ea255c7a7091b058c04d401d82c6007424687af14d1123673394e30742259c2d988c50282204c2e3803b166612340fc84ed265d00761d089670f7a058c441801d0b1a12ac534887d140500761d089671106399c36c816307a20f5c27e887710de0074536898110d21a6c50185b90c61007673386d907ae0f441d08967110613f443c889d02c629a4269801c910728b452c89fb10fb171c3a14869930227d200ec01d129d1ef61d085b302c60f441eb83d508da538c73389670cee1b6434084ab102629a452c84fd09921ef443e48138dda18641e883d314da0e0493947e182c6245c3f087af12011f860b1891702c224544c087e08c630f4c1ea84bf095116563d389368957058c2558a5d0b2a28ca255c58d0b1e28b223cc7af0c61058623c84ab02c21e8408a881282c312ac23c81610f42204e4a488130f462572409d56f0f52255a3d0c16302dd0b7e16f82ea82c30f4c1eb85b70a5622243fc813f1246058475b835b1026162c2c785910f422444480891f2ade1f863d489188f43057c3d080b314811e860b083af02be1e840598a530726399c3c687050de62744513899f00561a0c24947a1941a0e844b386318f52281a2b9c4bf13e912ae0b1895302c616fc44b88890ff23a240598a4a80770e842d9803b03f200fc30484030c3626a223cc479095611e447744ab895625740b187a312a512ae255858d0b6e0f441eb8e670db213f443c889d0ba612fc4a244ab82c6254a23cc16307ae0f5409f85bf022a225c44488850ff205841ad888f0b1a026a21cc3d107ae0f5423c41638fc215cc49b81630fc215cc4ff85bf095627a42a78897110e222443087f926da272c6de8a07087227d22b9c167139a1c640358163095615cc4a7893b0f4225742a7813d0b3e1df431885bd128918c61eb83d312b515ce4e6871900d6058c25583d70ae629c449488d526b915ce0b1877d0c6224542cf8935027e0f5c1ea85730ff21fb49b68da51d0e545c4ed89a1137e261c32dc28b124d18c64e687190b7e1df409f83d707a60f5408a852f110622243dc87f90b3e24ac74444798b2a11e443484fe89770ebc40043538756044c058899682c712ec1a987e1126e27d40b183ad234e272a262c3d707a60f540b180b30b820d6c47844bb86a61f8425589e9097627d21a9c353095601ac4c091a702ce131423688ff0c6225744bc83ad13cd18c63ce89570c6224344dc88fc8c63) (ReplayFast.packedGroup 6 0x15f61d3857c8f7b1b8471044c58b761ef200ec4c500391ef62dc8bac85e3067c11d82f10d3617a638c891a822317a408847bb8406083c1bb47a18f42023c0468ac28f43326c0458b0a891b1e8c04d400180020f7c1438c4e87bf00045e087bb1b9a12341ef87a10f5638b23d0c73b1c2e140c05985c10f411eee246800107be2f042d185c526c6059c34d8b1d1c2e02cc2e084c30f4238b43dd89ab1bd51eee26185c1016615849ec864f136e1f2c3e687cf0faa0d4443787d310be22fc257843f0d8a11842b483e10cee4ba23d0cdbd28ca36822f8c4c3136d0f7e00087a11b9a0f7c1418c4e87bf00043d08dcd1c0612345e083a90be2343c2e294211c2e1a6c05985c107bd17c60008bc10f423734701848d01620ea42f883b91b420c9c08987a785be057438c87f525622854410883b0ae71a6c2b945f18b8a02c43cc869b0be2385a16fc3a9064e044c0ae87f50fe64ac4410883110760b7a3d0c0011c0612343d08bc10f4e2c74046859d26c61a6c70b86bb01661704ac347b5a7763b2a3d0c0011c0612343d08bc08f4f059c24647a1a6c6059c34d8b1d011a385c05980eb06a24d1a34ec08d0de119fe0598bb48c633b6c65145e186720cc46ae45d195323b6c58845958776077cac0809f073a050415d82270bce3bcc01e8198857705041ce809f2b020ddc15d822689ff0ea427f450389a2130c6ed43d387a6100200ec01d0bc1131600e87ba86a7541433f423d86720c9c6cf40018f4a0002071c3a9074e2d62032c08d0b29000631885d1091a00042d187bd00ca038c2e29363139a1a8c35089ab286a1c641d9838d0b3e1e7470a8de9177e170405984c312f632cc1c8898d0516077c18e89951c4208f426293c102fe4d9403883f712d108f6295892700864f7c331897e81c71cec07141a7850e5512071c5c526d24d8c01589cd012a50d4a7783b30b460e342cf80e3034e06341fb877b281230f428b83c9068612cc2c2935501d20ddc0bb81df0fc6140c95880b31d9a25ec63b41a785b6069ca558ddb11d2378c2e083ad0f4d069e0d387a1194632ac63b85c10f69069e04a838d131a0a2c346831d0ed625fc03889951eea044c6ca40e3812a2e645bf80e3132a2ed44d783cd166201c477840e386522cc2032c0010f7a123403281a70f3a385426185e91a1a385413a80e2811334340448d9e834f1e745df40658b4617149b189cd29de1cec16d86410c0a50d4a1286710cde019445587e30fd24ac43e88085047901962f280c129de020c045808109361a740328c5f18ee0d4c6484065a9de0ed41c88227061601c473b804100ca069c44a469d81822d645cc8bad016a2cc432f80710ca63d3211ecb59173209d4a8740eb8b820f72044c3ad1d7d02162f488070b8233f46c683af1d7500063de859f0002021475a808d0fd221ac33c879d1d963852000c0010f7a167c2468089174617144e694ef0e32360c6f983ad0226130c05987c512f62002044ceb50fd221ac3f192b1011a167c2e294ef0cf2204c765856d175a4db46c640018f7a00040428eb50fd221ac046859f099a1e744098d0d177e15b440740858f3a3802000c7bd091a00742e2936329de1a6c41b8a2f19ea2e8c6c18275075e02c4089815d0fe21fd43e988211d6622ac0bb823b047a1a74042808901d6000461848378b8a53bc2cf8eb5011a1f8c3f492b10fa221ac4348b5904ea20da434c8070ada204a41bcb5929062eb2409c6791e9d201e6d2936d19a5200664d83d11a851f862e080b307b91ef6246879d163617144e694ef0e322bac4008b0b15321ef45698b110b8255143f08281158520062e294ef15d64d8c34d8a991622170405995331d991f86a7783d115d60f5456f47bda9de1cec575835316011ed61d681130f4f03bc78b473b8b461cea3d0ceb301160a043f487d12a1d1cee26a94088de34aac4554631891a059c2e845e9816202cc67e45dfa58203422e8cb8f091a1e746e58dbd1b8a35bc2e0936d0fea1f440238287182d172e22a86471dbd0d4e13a84d106a516b61eb8dc48b2b02c406987cb0f9a4ac443393fb1b4915f61d28cd28ae74e5c11e43d185160f42295cef30e75140e6a68d8d194630cc61d448d891a05ba27fc3a516fd123604d816b091a1e8c5e085bb09fe099c1e68e17008e02ccaa287cb1b424ac40af87a9021e38b49e9872904960c5a27fc393189e0a1c27f95491b42551470b44ff8f5238b2246c7a31782343c2dd84d3091913f6089878e898b367c1ea8d5c89771c644b544ab84da3c0a246cc89189d11e60898d9e88872564703898887af17041eb4439873e0c621ebc69f016e17a21ead5a726d90f4e00384ee87a30d0c4ef430f867e0e0429c413d8b8e13942d587870f1a1c141b183690bd654b43cc40f38c3e0fea00ec7a1076a13f400e852b01e60c3c24689570b7612ec2f785f507a217ac53084ff14d60f4c47294e713c605fc9eb401d81e61e84187848d003a0ed448d85eb09261c643d4895714d611e44f1401d8a561e84187848d003a4d7c48d85750b8e4bfca7f81c90d061ea451b8a4d12a2263a079c48d01e6157c09e43d1872a074209ec48d01e617442f285e30f420c3c00e859307a20f5409e839503a229841e990170cee1a2c344898f088628da1e9c01d091a164c36c81290a06270a09ec48d01e617442e585e50bc6)) (q (ReplayFast.packedGroup 6 0x2e2a47fc0b3016a2d4247ec397258904762e386850d1634ec1af934c812f047408d809691f30d7c4b945038e16140a47bc4e50a7201849f7400b8b5e002a478c02b09c1238e39c8316918b02c466f48c3a22613ec90e48afa5be223a27fc1c123b1025e27f8097003d225e22e84570c2a100a44ac1e30449223e0ef890a8fcb178c2f385e5054a4dfa3d9c059260119be05880b319f501f6337807c8cff1f9433f87b31ae108361068bb890d318143cc47e58cfe1f9241bc11d0236007a403c5bb173d200668180b316bd1f9619c83311a451ece19a8d168f430cb45ff46cf8aee3ff233fc32d0f6518c63468687004913fe27f801e8bc31d3c73b845a892b125445784988ba31dc416587788b5b4cbc018845a8afb13ac29e45739cee41bc2884553868a1dd2281c3f7187913fe558940488534c1c94e88e285cf0054276939a85bf024c46242bf8b1a163c5d04239833e0b9a106c6e10db62dc20ffc7a30f522f1a075c5c9001205aa071c00f00060422004c08502ce038c00080850b6653fc733861901d600240fc8141072a07fc4348837041a0ecc00b83b3005639c20ffc001010a03ac0ff85b329fe00240fc816701363b841588239016642cc9d580511f5907fe000808502ce03ac00481f9000202142d994ff014a3b8408895a882c31c641ea40eb800200240fc80850b6653fc10c828f0cee059c04d8267010602940718239056202cc74b80d306b20d443e6881703fe037e3d48cb280130214075815102ce00042d994e729fe186405281eb01be1a0c00489eb05960584379802b09260d2a0b0c0010b660214a7389eb059607ac06f80a529fe18641d98141072a0584a8f871313ae1b3c00b8f0904a6094469094cf06360d2a004c5b3076653fca738619079a0afc0b3809b01c608e43fb800901660ac215fc4930caa0b0a004c267076616cc1ca80090b6a53fca7381410c5e0ddc8e194652186367a158c7a91c2908e63d48bbe81bf00042d9808529ce396c05283b301c653fc30c809b02820e5430484db0dd61a5403786a10cda507448d82bf01be4794184830d05ee49fc16e826501fa1fdc76f8bbd0832525493a928924ae48044c588c3255a183ca5841eb8b66539c14581df047102962d980a481d702141da82df03d602140b380010d1e026c3d480ea83d700042d98141010a0e54ab7936f29fe1a3c73386830562042400281eb06ee47941bcc28f2ae10b7e0608111010a059c00084db05be026c3d48e01177e34341eb8e1485bf059c071956f0076433473386f90b6653fc9b78141072a0b7c3758695284a19b448d93d31da50b7ea7f832f106e463c39290b300de246c86d83cd0c1e19544ba93e7217e42ac86790d70852154a158c01501be472211cc5b306e5058622c82391c51038e269888e811306c4487408581c60224042816f00021a3c0b085730f560a2470a8bbf2b2632ca11ec08b268d058634785c505120a14a57873b1b7a225c28184ff047a0b7c1e082b112ce0c1c1b1868302c10b7e27f828905be022c1bc934716da0c7c5bf43799a9a0c7c6c642df98d60c7c63b42b1907620f442092b10fa61f44158808b153e034c33f8e0a856318c45a2423d89fe2b0c2e88adf15d64ac4a9f40e381120a2400083a1010a05bc2cb868f0f56038c075ce15177e32cc1798d0c81c7399c36c83a10b2e0a14a8a80e28113022457c808502de00042e2868f100e321c0458dc509862e3c9a385c1016608b41d1897b0f961e642b48c92811300041d0808502de165c3478b8f19c62254643408581d60214158800102de02240758085047a165c1bc839b073e15f42f0828907820d643d58b1b05be32ca2bec83d0fa64a6c2b9c7ab16350ac63d58e00811300041d080eb051202140b785c50b2e1eac0444085800205bc07582b1051236f40428d83074a16b2042c16f000203ac15880850b4a22d46de8285112e15f46de8897051215cc1e0883b107a4ac43e9929b0ba115f61448359074a2bac63b82dfa53641cc4414085851236f42be85ad1b7a0a24142857d112e15cc1e0883b107a4ac43e9808525362a62158c00102de0e842cb800102de545473386d901d60a1414480e381c604442e28dbd0ae60b7c1bd83c1107620f49588829010a2ed45bf80f105610b7e2b98cc516da0b7c68f4573864e0cc468f43a7873e259a16fc3a702260b7c2b9815c8b5b0a146a18b0b06fe1f9407683310b320f046fd883d0df61f4ca6287a1029108f640080eb0f562c6c6868913177d022607183a111462efc68680b11b3e022411e82df0ae71fd49588719104220ec2b9879281d705bc0008dbb0b5a2e3c6e280b30b8a165ca10837907421a6c0758af88b5b338c6dd85ad171d23be2dc846312c1239676a817a91ab05ec78448c58132007a44bc37f06f62b7a052c8b507760e840a0936f112e399ca7186ed0df21bac0158d2d27a618bc15280a503f1225e1d08e67295e06f43768896916b3b5419790a3112f00ac3928f08912b0bcc6e2488f8986384a444c7210055221e1d0936f12ce0422441c08f0cfa07fa43fc69f278921f6199813890f31a2c342802490ef16e405a869f2a8d201e140880690d30a1c1408bd290bf26bc0bd483784ea0a1c5f34813861a1b4c89948078512321a400c2750512338a3e2cee727551ef63e286dd0f791f166aa86db1ab9) (ReplayFast.packedGroup 6 0x163c00985c90b7613243d180090a9a04542e9878f113622741ac8351075e0eb495888171d1227f450e8a21110631f2510c39302825524394834127a6136c51080b90496224418b8a492726064c424888317b128864418a54943b220c4f349fd93fa4fc46c949fd9d1202b413089fc942f0e54a77938527a615d437c942929fd284e3d18bc0922b15342db85d311364ac448a479f9b261e7c6c84a11822e04545ba4a0f822e0ca44194a0d8e061dea505d2ff1e11281e1408c8a940b181435286451311280e08b917894030cf481849ff96be21dc5d949fda7e2340a4fdcb2d12a22dea48acec527e224524fcc351108908e61d582388a57190429549f3a76e550c08449ed900a042211cc3290471254608b89d883eb2d345ab81e981e226d2009c95103ea004ca8681e8900f16e440341e98f5e07a24efc7a31b812766194813892a326040fa85ab13b216ec9b687f10fa6277c3d4895093bf04744ef89ed0f52545c64f49518f46278470445ab8f522e9a275c5ab2a6204f225ac4eb23a507d600985c903ea171c1dd950d04121e5c0ff86a10d4609ec0b541f5823a004c2e485c70776543410487970d421a8c0fa881504f625420fac0130b92134c104869b2a1a469c4fc89f303ea3a744cc41f58b76163c3e587d1256221bc450936d096a07d42e949f980261724a86811d13e6279a4fad33d2a9127ce4f0816a896b02cc25a49f1864e2e0a4f2c5b329c61bac4d349518f5e1ea46e38c8b12a22bea372c6e506664f3a4edcb49176219f474641898b7606220fac55f1b21004e42c81f51302004c4d4c7a919ed25f63d48ad48b9f1ea45ae401380260d4e4778858802721642e3935f0d36469c4c081f5023a173c265858f0026157c4d48d151a020d4c63145cf96be1e7c5ae41f590b207d42b4858b0aca163c2c885cf0b8e4d7c2f9869b17521e161268df883eb216408e89810b8e4d7c34d81f512fa17cc2d989e513da1e144ed49ef8f52351a4f2c7a9193d25f64be826903ae27944f88ba90f3e2e9a4f2cdf90f3e37da4bec97d194107d642c88ef03e9278e3d48b1292e71ea45a448ef8be616cc9fb41f590b2171c9af869b130204744b9826903ea075c26585c726be1a6c8d3898113ca0eac4778bb30f3e2ec24b9c973194e278c5a4497389961e7c2af8ca90b7225ca4f6c7a9161927663d489d88c0f044c196860693d31e8c3d48e0893cf1e8c3d48cb893cb2e0c3cf8b8493c716ec51e41898aae06224f0c5b30be5275e4eb8df893bf162c2f98bc293b71ea46fb49d9a34e361a4ebd56f1be127560478c0893a3155c2af8d06935316ec2af89a8870f0e341c346738ce611aa1c3c3871515272e33c867d169526fe19a8c2692c302340478ab68ce719cc1bb4125873a0492040cab10101220e1408882883b10747a244b5896a26fa488c9610cc524061c28910859b0b34a0848918762224240ac901102903ae08e80ea888b1114a3149c98516277a0aac31f02a926d62a68f3a8a030e2428045938b26174a29ac4350a6909ee1d0827a934f0e6c094878a92e7174c44d886f016a26fa234c7a919c907a63d48dbe833711a40f44039833600f401c81f8901b010c4068ea4840f00cc10349718e9a4a5a103c03106ce081a27ec55709f9080e101819127691526485897300cd047642c89a7131a0a2c0ef83910b9204740b58125ab02027c2a4411d8b9205ac42c89a7131a25c44e48859134e0a2c1c883b3131a24644e58971132e077c4da8ee90412047420581251436266248cc1df264624624e5c859134e0ecc4a593610c8a134c2e484db0516265c4b8839103be17240b580171332253e1438fac9233077c48c894e802f538c2d980169393469c1a549a790b2269ca7d49a18f5226824e1c9131a0202cc5ae4017802e21e24dfc5b928d526c675189b093731e8c6f749b587223b5c1e749ab876a17aa009c5bb0ba624dc44d92b110de4db44d5801319a126c68f681c1245526ae2dd8c5326da333a4d4d36d19ad269e42c89710b92171c1da879711a205aca7189a6933f1ea44cf42638c0a098a4d3c99903fe134c2dd87a9191226863d18d14933f1e8c71349998f521e8c62a42618516252c0d78260932f010c039880d8cee20324cac6df1775263e05a8b2c930f1ce44c4497f8c22467244ad425112925e62e393a680d313944b9890b00d125ce01a80310a25225644a86a49217014c02b946e8237242c0fc40e785be054408d80e692d74f94773896a92e3260442c47838f0646a48f781c12461250e058894292d7552c08f48c3918648d24b4c45512ba117236bc7790dae1dea424c06f10923ef24b1c7a319f1258639580950cbd257601a8e1a92b701bc4abc957039a06fc9014957a4b207048fc4539a1fa14e24a9c28b03be0e44a3b893c929f127410f49498bc63b1a4a2d09f0a7d1dde8f292df0eed250e0598d02900b050c402493b816a2eaa49bc5bb18ca314a49ad3a517e524ae79b81c51e5924a688992110256454a36bc6210dad248e0f1801f08d2020248fcfad1f3607147f04549843e08942a44919a646515a112c2250c3a087a48bd3350c61020600f82df010124569b68cd0922702d40588bb092230a64076902a921f10d47e5490d88c602dc40549018f5e2402485c0e3260124063d487a31ba523fe6b68d6907c6359a462c8ff118a))) (q (q (ReplayFast.packedGroup 6 0x5602252c3b510fd0ba61da85f70dfa064c2e4816b05d20b8c14742e98a9a0ba43d184a48b031e8c5c2446981be21640228469075e164408a854d0a3a13f438c89bb0ace134c3c744fd924e0cf414d83b1071e1e5c4ac84430b02292427e459181be011442c84690a3a048c08a854d018202c484344698392164423481fe894b2ecc2528b36839307242d545918a3a048c2a680c10a02421c3d489128a031ea420840b9871e02e227ec2d10f763742234c3b5071e16bc0b294ff10ce076448d42b18f5e4c2206fc0eb01be075e23681c881bf011442c81d708d2000406f86fd13b5037e49080df05e60ac2234c38f0012000454c827501d62d1400c8501103e2e8a0ebc1d708d112fe3d1887083af21640eb804484d309a49e241d78026171c3a18981023a0ebc2dd89e729f6369405881d704d24eba234c859130211a442c44a584da1f1a234c8ef03fd0c162c684fc85d316442c68bba81732414a7782e9017216041824045808a2d3423487a9198e129466485911302331466080c58a9a0312252c0450f52331c2348b4d2ade330c4c08cc519820d6e27181150aae16342dd813f097e174c3c7889b113a0d6c95888810f7212947444469808a1ebc65e40c5818a4fc2022c85908d21e8c37e85cf13021724687854d022a05ac4c08d0f076a17dc1a1838f0282134c02283ad19b202e48cb40458f1e159c45389bb0e0623d407f87190ee6011416b45cf8f462d7a234c4690b9e07244d445cf934202ac4e885cf0b9216bc2f9816b00121ea46838d01102e1634062c7ef0189229e2c8858d1a1106ce0d987b088d31ebc234427f84fe2ada43fc34329c921ce439951c84d709ac43f46d58bde414a152c6d50549224e44987a91ac9224e2e4848c91231b6c56e41f583ea517a438c7a9163d130626080b5095d208e1d5882290cf28143388890904709a40eb85b9016a13049e293f3104615a444980c48f431e8460d44a5894a26423fdc4210ef11f1e26080b5114e0312280c1d70a011bf637e8e6727ed1c1e8b594ad228d0f661d483d88d930ebca484497892e4ccc1fb89ce8af715ec73a465d86ca52820e3c65d038e07340df9206838f477c0e3919e8cbb49a48df81c123fd182e7e18fef038e3e822bdc57b121e3f822bdc431086e3f3a2b7cfe11fbe10bc7ea4555807e0ffa2a5c061024113869378f230e2909667d782591ead08ce320802482cb15ec2c08165046512de1d68f0c85ff000c081426f859607e2128c33d0536329432e8f070c7626220f3c113065a1fea051c0a30aaa1a0c34486f30056124a094c39b07761c1c09440a39d72155405187050d46124a005c00b0d061a24478835f0dea152a005c5af1a263ae400587070d4613820edd4ed278904a637a81db00564cc40f381b1025108ee35086a303a1076e2d7833f03ce05fa0dec3bb295e076c0de8365047600ac0f3802484771bb49a741db8bda1a8c46a41d98d061a240bf41a386ee094418d41a1907615bc4754165867e1e5a01cc3a10b6653a401c40db86d60dc414f82fe803b09bc34f84b708c619e42cd877d027e17041d7954727e621c443a835503b2076c43388db0f721fe43e38ecb296a54d40b2823b004e182c36480db0342068c00e48b58a7e1b3c1c0878c8fd70eec45a857528421e5c35088e489d713942754515871a1b840a687eb2a6904f61cf813d0d0a074218cc39b063107ee2d08514812302440fd8e829093167433e80911d064fac765480782fe1e6a3c2ceeb1969185e22f863d08ad01962ce80648bf3185c16c45b582820e7444741ad8e4e28520c9d3f70392004c2e489e913be27fc0c989150246044c3c285b50686136c26981ad0bf11e164ff88ed0fe61f6c08983230012153409c41938392277c9fb89e913fe0e4c00985c9068255249e98729100e099c34d83df09b6134c2a681150f0a258c125898d062e29249c985f91312064c4244785875e1e3c2b485910f0927fe3d18ba893fb4b0c4a849fb90fa4b0c9f849df8f5e277a4edc7a91c0124563d18d888bf31e8c61b45b58f4635220c5c60d0315132608b811516f102e619e87292a924f4c05c8671140911eea0689d883eb07d43f143a786620dec1e041f591024b1a0e4d3f70992216400980090a9a134c2e484db0b6617e42da94e31cce186436c858f0ba6226c44e886f10ce07241d386950cd2246c23d936f2ade285c05282db03ea280c4fe447b8f5225cc04789da874f00242a6858f0b6617e42da85d3113e1f6c44e8867113621bc73386d929c61a1423d936f074e428c05288e503ea246c177891510ee27ea4fec87716f524569b795710682522c18b81f914924eda23dc7a929c619dc5d88e8d10ee020c0f585ce8393004c004854d0b1e16cc2fc85b509a6174c44f87db113a219c44d888129c6399c30c8677022a1ea40e486950cd2246c38c852d0ae211ec04181f904c303a409a41c9801215342d985f90b6a174c44d92b11d1202b408a878f075e0ed4a718e670c320e843428261122a205c0e4849326de0e9c851957106820bbca45831703f229244f942618282098444793611a7617ea40bd3f11a0113269fb88590b1e004c40b8a130b6e153426487a30ba6227443389fd13962d2c5d9808f1d1927f62a6858f0b6e13242e9889f0fb622843e8889b10de2cdc4ee8951015a2e1413089fe902f) (ReplayFast.packedGroup 6 0xf540c4871903a632ba062c0c503ae361a0f7c2810706399c36c82991d6e33543f88083105207e4074902a818b02cc73386d90a9a07a40628d990ace09fc9ae86a30bd100e605194c702c200e42c089730b5a2784004854d0f522ec45ae81658d3e208a01cc0a3298e0584153813f0f5208ec01c89e10182002409181651b2234046538299075a3adc08c80b10b721fc20b2c4d302ca09346314165816604fc1c1828105e6335c14c83ad1d6e046466a87f11cde41ec0f783608147531c0b082a7234e0acc151858109a6399c00486d903d21ea40b280a317710a8e15991a702c20e541da82a70f52134c9fb8e6700121b640b280a300f602cc0f48e0e82cb399ca7186190072469c1da8165072a172426d824124fe1bac037891b0de634b417b82e72b1e255c0ecc1d7186901ee8d385c90146116473394e30c32469c0b280a30d060764389849305464cd40d1807b14924edc86a8ee103f10ace8d394c7056616044b984d300121ea45d88b5d050202d434f83570ad2130443a84918faa03521abc54d0f8d0ace8d384c5298e05843d4823b1cce538c30c800909a60acc6318ca7049b1a7c12642b389a60acc68081150a9a32241d785008567134c17980b303ae03149f88cf70ad21fd434187c3191a124a11dc9e30b1a25f20ffceb71b21074e11d891a82c307fc0b084d301d615340c985bb125a12fc4cc8c8913422634145859082c307fc1da89e70b2612fc1c981610012074c4cc41618b76469c2e381610921074e0c182790666134c0c985b1022a153409c87730fae1f643ee8083256220a4408815b13064fc40e980e906ae17ac3a982b28b2716eca8e87e325624db424891a709a6164c00045eb8f46387211cc1170471164e2a685928b9b333c3f08cd082c305843cb45b99cde5592255c0b5095511ee3bc877b0c4205ea11cc47b04710936126856901890dee1bd8bae84ef1ea45b84205aa160dac15283630e4e29b445a86cf0df21e2a048c277040a060c1ac809086b71e8c5b98d5b06b6354a2d7c7a915c116b63d48b828b1b0bcc56345818f522a6a2afc7a317f915763d18b728a3f147c3dc4557957a2b640c18aa6895315c4254420984121a842f544fd875a0ea46b844c18b721302128c38f04a102461c48090849b17041264017873a005a26ec4cd101d12d62cc937482cb0da40b242a58e4612d2072c0e505490c3e187878c87f3215408343df8b5a042200bc141002d0b9e1b888128317050c173417d82fa1e4a014c029031502e602d80b8860b186438742b196e6060c59b427f8742538c34181d084e745fc9488523250906fe139827e82530e945c240df93aa27045a040b9a8d2504c31f845c8027216400982a701be17241d989c90172064c4b793f681732724145859102d5011e2b3935c8027011c0c985c902de1e8c00993f713020d0c2e480b901fe393c756812309a601c426e40b9a7ee004c0238981001204a405c84d3037e364c1ad8d9a837f15342e488ed0fe61f6c1828743189104a615883430172260400481230b02153408b81290f462cda094c32922c9011e37e8013808e064c02382a701be0e6c009829b07760594a0e89e527ed004e0238013054e037c9fb89e50482282a023c129008e0a9c06f85c9102a26641c781ff04ce0f340b58e5701f606fc1ef854d022a0d4c248829b09fa374438c80e907f204d21a9c54d13fa23b20dfc5c9102a26641d9838f2616171c3c282450f2e12441bb8719075a0ca408988ed052e52ca094c5c902de16bc1cd878b054e037c30b80470b920f340b581bf00e20d4c00481290b1914062e6878e837f0e6c9ab82a701be1724023816b01f653e41e683b30c2e1a0c2d789a708da0d4c00481bf04a206c43d893312726191c78d41bf884608ac091850122ca44fc7b8949d114a019c02b9149210e45dc0df8e790d6e202425092ef22f239fc227916e86a70a9c00580de808f0a9c06f80470b92185c40a838f07660f3c2a6855f0aae15744cf83530f5e1e8c71646178156002c22c4047854e037c2e4804703fe20541c783b3079e249c18e8491022606dc47643538f5226e2023c0470b9205bc0b5892700e20d4c004858d824614047b844918f521e8c6d3426f871254940a74047854e037c2e4816f02d60e3c1d983cf124e0c7402380ab0f5e23d44f389990002020c269850104f21dca023c5c902d605bc13780fb054e037c45289271d9e0e3c1d983cf008e12440ff899909a60a1c8a890b3022602cc3cf4491854e037c1c783b30dea0f3a137c38f054e037c1d983cf124e011c2d8826f26ae399c34182cb134e07e4248861684df2664269894e808f12cc13781ff133e26642dd82870b1a174c44d88a125621f4447680470f3d09be9ab8e67091609ba262c5b7098914fea3494310c9214fa3d7cd8505964a1a37ac38f07764d5c4f08e670d121bd416587f7005607e4784848b0922172a3c2c9790496261a182c3ad0609164e43985928ee71534419474392a212346cd45f3996a1e145398aae89bb137477d45cf9fda3dc42938fd68b5720647d7459183be0492296c033157d129638582b91a5911a68bc852725010fe62db87d70fb6220444f852d0ace134c2e942e9a50e098407c801e84c313941fc40df90b211a402280df05d21bf40c985c902d60ebc4c187f30fb604542a684a504c2)) (q (ReplayFast.packedGroup 6 0x2c413a83ab018209349b189810d3600042df8ec10fea1fcc41087c31062092c13585f1185909ae058954709ba2ab2126c0b104ea0a4c853819f182230746098aa7071a1a7c3f0409184ea005c32c81db02ce169c149940908a603044628f44803b005c32c81db1b7a1cec04881671ae62dd44e38ccb17fe35a4058801d1ad5024632c873b002e076c6de8091199633645669363071a1a6c2e68b4e8123005c39d864d04ea36f40488d8115d22dec6c984cd0cf20192048cdbd016a02441da8d7316ea271c5ff801d1ad102462618dbd2a1600042de8091180632245bc4091816a1a7c26182752a8e21bc45b86c50cf22bbc26e8b84802f1e94048824d002e1cec6de8d89170a0f5c6c94017849a02443d2865903b60a241de82931b7a195c0da873b0182005c853819f186e2cdc1eb8c40849b0ef432b873b048605a20f5c08b1d8502463d2865903b636f439d865703d62f6c66c8ccf050a08341218cbb18ae024456641eb8cb2076c3d282890e76195c0f5824316be551468142438b8a083473382410f1107ae32c81db0f4a0a241de82930e76195c1268285041a06540f58be117922a844248be283d7029c1d2832503d62b3c5658ab712c2090a0f5c37f078220f43e98845197e07ac62d424d874a2fb456b8cf9064a4bca0edc1db03dd08362d2832e83df0eec94f41db9112541a0b9c36302e5075e0eb8b6b0db62dca0ebc6dd1329074e0e989710e9a49ac3a892a083a71b6444c874d25321d7493641a38512281a0c9c489239906260c48c490dba2fda0c4c6db0dbe2ff20b2c20d178d04a63d28d64823b1e743d58c1c8043004c010409b8026026a08dc0b31b1503ae0a98804808b011454440a387761ce40d1897880f70ea4094404783be0a2c1c8893d1d4a245a022c0b5152900e64008017816a02c45d9401390b2004c00b80a3008e1a3c269811d0072172403d956f0fd60afc02280c116d2131426d8b6b16da2d9c05a846310ee138c73e8e812525028e023807b031201ec4c080472ade00e400b804516d62cec5b6854506f22da40b28b6080f700e400b8276808f00e400b855c807301ec0758039008e3b54347956f002e17243f580450182134c26d80b127ee16cca71832f21461c9413a891b21660e0432a948b03de028c08d407b80f600e40c4804680f700e49fb8e670db2005c0228c530fea208413a80b1075e011cab789810012134c47d808303f203a44da8c6904d6352a023c039002e011c34781d713dd011e02383b500720e549fb89e10012005c0eb89ef09a61ea46a88bfb01660d4c03d8d22808f00e400b8045008e1a3c07589ef0996163c2a68936808f005c0228c532562226c3fa88210fe21f4c05883af007216ec0c9951d04d216bc34d89e10012246c26987190a9a011a0c9c0170f5231ba01cc5c90072074c14581df131a05ac092819283a7005c2af85bb008a134c6444039802e224c4c0800103a6011426981db049a00e41ad424d802e1e8c69241d3802e224c4c08001049a15342dd8c53016209d495881d311361a6c48d84d30e32011e02385d2849b005c3d18c7084970464178423b8e8e320211cc0b30bbe3b320f5c08b048507a64c585251ec5076618f837a831302949fb401790b2005c4c093f7001217240c484d3091a07ac09181d92ade02942d98e6729c61a3c76a90a301821b6434284db02f6246c1c081ef03ae07a44eb80b519e507be86d90850a4e433a0ecc01713024fdc0f585c9091a134c0c48009047207645af8b85166e0a640f741eb802e06244c093f7001217241a093d30e5227d44c6926f1cf607ac2e4848d04762d7c59b8bb30a9a0ccc05a90c08477134c2db89430a9a3a243fa92b10fa2226c4ee84a30ba508e64c6828b0b22064a0f7c54d047107ae73394e305de028a0c4c01713024fdc004818903d6029473381ef29c507ce49d8b5683df1bb437c898102460a3c0e489eb0ed6246c1c0854d0e3507ae0c4801713024fdc0048393054e172424681eb170a2d2c59b82990a9a064c08b832307060ac44ec81fd0b621f64041955083d7134c0ecc1d903b704641d6854d06a6128c3c741d9981a364c2a6811513f5074e62980b1075e076a0e4c27505020a1c5e44189a7ee005c0c480a506f106262e4801727ee27d413394ef0aea0e4c39493d30682260400485b7076a0a9c269848d051e092c18b810f149203144f9815b010606240b08b4b03fa2cda0c4cca903fa31020afc94302bd0586059815f81a64b040af40c58d42063442f8774814726041da957106820c4c10c8317054207e4524888680730d049e98729031a1dd200bc85902c200e434783b5054e4fdc73394e30d16005c0e480a30516077c2da81eb0bf639c2051c161018200e408e80170246172434784db09a603ac3d480a311cd005e0b0803927ee538c342868b076a124c06281df0d46005a062c16100724fdcac794e30d0a1a2c24985c90d1e136c2698e67072a0a9ca12951f0c8a07cc03780c50f520762062c957079a26c2051c0b30162340201cc161298e028c01c80c50b0225cc2d684d31cce278436c80090246075c191811703d21ea41408ba7177209fc351891b0c760624354915911b245aa0c4d167079a4552062c039014605841ca85bb0f524fdc0628d9107aa062438c81d31c1d031626989e1001216ec1ca80c503de) (q (ReplayFast.packedGroup 6 0x13bc08f820487a30bc46de83d085e31e945ce42b185e22c1c158806b02d10bc62dc8adb0b6e2c043d28af1056217144e68719152216fc08a82f107aa3a240de87f329de1f6c582855110fa2aa22dcc7a515e216dc58085bb124e06f408b83b50bee2c1454885b925863ada2ddc2670b6e2c043d28af1056217144e68719152216fc08a82f11d121fcc3ed8885258e2bfc2dc8b051b7a030c0de84b328c916e62db8b010aa253f455445b78f4a2bc44c0879d160916ce8d381bc87a309c40de42f181662bf2136c39f0b2d06f60de8d6705e209b40358d7e84db06f46b382f104da059c572426d837a359c1e88ccd0f3a35f417889cd11d23004038826d05e227344c08b7705b652ac1d785bf1ece3c5c1e680e904990f460de8d670f3a35f42d98c75131a0f4418e8d1901da4fb44c094aa8b67167c759808b0cf60a043f1826f25620d646bb8edb16ed06f60de87a51afd06f62d98c750f5635f42db8ccd037a02946ba8ae5109235da2dbc5b318ea2ddc1798d768b672ddc17887ab1afa1a3c1068ed51aea13342e281db0e4a33344868d76899f0ffc26783fc8b5f051c2ff81771a7d16b6412861f0152141423283fe83670a6c1d881b282e751dc0b944a5858a1bdc252458d871e28022b7c7ff08ed09e602e94ca8253469c6d340139aca05940098ae1071a3564a2f87e3256235449f88ecd0f7a469c69140138252059c009407f80fe0dda0eac3ad027e20d40ea940e830707b413c818329d64682265d20d0a46452a216c56f099610b47eb41898312163462a45a98d62462a264c115022e2dea20ec41d0992360a2c9cb1f0dbe2c622c8c79d1565163e35591aa8b1b1dfc0c48c470dc22fea2c3c587178a30da2c3c67b0cf22f3a2c0cf29025a3caa2bacced0ab633aa2b3c92911e643ac097910e8ac7410c805812d203108ee29e823b01162bca2afc0ed01e22c5a2aec275051233822abcfd71f7604bc7b644df91a6137a2a6ca352b1651ba2a2c39d1e1d14f6046808f023114ee14992288a533c64113451b87ae2c4a280c7a51c11138e7f786b91fc1093609194ab0321047608e824d18a90fc634683f089b73d347a181c11e8110b6265842d1fcd0fc61f893c889a701bcaba8f9a899715bc21b842b1fb11316791938d0983005ca3a44bfaa5a06aa20cc4190f4112a639f925489470ee4403449386c64a921a9d1cb05b2186c1a9448d866e0cec1948d7088b3492492d847120a9107626481131745106619c8337064e302a1f4c6910e16186c28b43c18eea01b43bd43ab87ae36aa1d3c7ab0f4a2f1a1d2c79d1b7d0dd63ce8b90816f02dca1e86c883c30dd40f043939c66116a0f1c5c506da077c0f18869253d0e0e20c94350c862852159c7191399042627284ed021107662d28586837f1c0c79341bb8f4a1eac6f741a18c9e19446124155a6c6146c4e64119950e0acc0aa8abd02322b1c035879d159104660aa8abd1302046456141558f562b1c15985c529de06ec55d8ac32a1a2adc0df815515720a143d28ac882ab044c0ec81a102a906ee15985c529de2aec1d685bf1c324ac441d87a515920a1455c83d5074e1c640f781be82330acc2e294ef157616fc9b687f3110a04640dd9363076a1c6496383d515822ae41a185f7018a0a3a1bdc0e506ed0de606b92a902910da6266957886c33dd47e1812b1ec108868979189025649a20c8cf691ee204c47a84187978e19e45d3416583ae059204ec9cb168219ec5d4405b86c20da41d983cf06c2010c33b837502860da41d98379101a3a94110809d0c4e061c1f4893900b60dec1e88191271a08721bdcea5013a010c33b837506d208840a181410b0a39dc08181750b521b8c71a4379828a02f41b081411ac601ca1b0ce57049e4d8a0e2c6e31e3d05d60ba81c500060fa20e2c1750e9e392471d81c51c790d6e8d3808486af09d45144353807e100a195c36506550cbe05883af2a2e3e1c134401380261e52192c0131be90c4e009856285e3004c6bd42e780262eda15fc0131b610ace0098ac48563004c5814299802637b213fc3890f5909c61938113075209c405887a684ef09dc13f82990382459c291924e8547541c40a4299a3ee148c8a3427fa4c207048fd4129825234c213bd1bb206a46da135c0511ded09363d28c1a8487151c688421783be557c96c41eb895214a20dac53b294614f20cac21b042e1d140dc415f8ab6181a048c611205900763d28df8802f36f432b865903b606d439d8017003a0a14106806b183e090c14a827d014e065422988c50182424c7ff841d03d6155a00ec0170cb2076c39d864d012200745908b5f16a62d4414384cd0cf2166c9b181670d362a24362808d16aa232c45c401d8122007400b865903b61cec326824d26c6059c4c0869b0002057c5f081a719e1057e08c85bf04d6340c5f68ad709860a1c046815e84d709ac059867917c62b441438eb50fd222ec26686c484d716fc76087f10fea1f4c3e18eb52a8e2b42126c0c105262f744628cdd050e1334859824b88a63d12048c01d002e36f432b865903b606d439d82750122092c1269363139a260434d876d000209ac5428b2d16562cdc2cf808d016a16f4aa386790f6909ae4c0800126c61a6c4e68dbd033e0b6c08b83290e0d09360608293164e2314781424b8122007400b8dbd0cae19640ed81b50e76) (ReplayFast.packedGroup 6 0x32c0669000829b1174216804682930184a65410b88b24134237904e81c717cc02340b787c6011a02dc98102dd011e023816302d1011e0b5806b00b612540ab816b02c60ac407180b702160e149218e87029a03b419a856b0b3a379c0a48dd7010609fc64b839102ee33bc1d9828b03be24f4039821f0302082c14b82af104e20b40ea87df037a137c02385c3262e15320bbc15702c60ac408592431d0e05346f385650ad2038c05b833501da12540b583af016236940dc87f51bd61f0c45884b3291a3782085c05b1a7e11dc071c05b02ae05ac0b182b1021616bc69f85a1115605dc69b9409092a02cc2e0805b02c60ac40ab8eb51a6a319c455808302d6038c25985c5139a36f49b48725037a18c41d683d1136d05de0b1808b0561042e0b585b302c60ac40ab8e870aca12540b582b307a9016e0b5806b092a042c02d834302d6058c1588157030a05dc07489cd1b7a260416d94ab00e2064202dc1630562055c0c2817701d20e3c0b5805b037a0a6c19e86e71399016e1d680b702c60ac40ab8185071e05ac7268113065a27347598719191e06ec9b687f30fb620c417582ed052e067461189d9033e15d4447805b129506ee2e08dd8830b055c0b581630562379ca2f80ef153e0d541a88c97030a06f44e68719043637ac4c080b702be17046f041858cb633bc49382671dde3782085c38f030a0a6c19e810b0e061dd43bd82d30e5a4d22085c24d092a06140558927067a055c0b182b1016e042c2c680e904fe325c6f0828b0166030433190c2821702dc0c280ab049a249c19e829b0762055c0b182b1037603a4167827f192e1eec038866313a6042a0ddc185109e1bdc1c7833d053654f424a8927037605aa126c185124e0cf414d838f02ae058c15881770ade03a405b884f0b1a54f437b816b092a06ee9b1802b133a39ec0dd90c2830b058c1588157030a03a40bb81bd092a05ac05585c5076a4d8c15f87f50fe63b943e887db1bae09346f58977016e0d0c06185f7018a12cc133894301a9093605589cd26c619042e285a1130213943988503004a19946f08179005654b405981a901821ad47424185837a05ac2d085c5139a4d8c12680b7030a3c9c45884e500d21c2c289835f109a54b4196821d80e60f3471f4185939a17142d0838f28061bdc14f86d105b20b5428c8661079a46642ee8071030a0874247449582d6055c0b182b1092a2e749218b6502ee03a47268b97049a11de3ce80b6830b27349b18641076a0e3c37b829f05aa0f347528184849b1684381834308ee4ad4038824c892b055c0b182b1092a2d940558b9701de2a7c59f868f1dca2e5224ac15702c60ac41c28e8701da16740a48b950d1e022c59f415782d601ac0ab43ab84ea235a0abc157016e1f8c958879d057f2e746f085c126da4fc415f81bc82af05ac1d587e3256212542dd8b6502d61f8c95884950b761f9c43d857706861dd40ab877a8aef058c15886d90e0616c224ac98100010eae3f192b102d612542bb83ab0b7200042ddceb70b6516e62bb816b0fce12545cc8163056203b43ed8dbd037a52a419181328b6736f40de45b1896a2e5a2bbc49502d61f9c3ed80b70f3a01ac26fc163056237ac2a889bf022a2e7224ac16305621f9c41587e32562469c0de8981016e24040b586d90dba15045ce8ecd1bc10eae035816a857f469c6f542bb811a54aa0b5c16302d50a66aa6955284d30eb4994416386fa038c15f85c50e3e1e640718b8701c61c7c15f929f0e3236ac05982690532058c63f429981c60afc6d585c1053236d4140879d016e54346de8009037a0eb41ea8cd50436349c04188f51b59058e071871f253e19040b18141073a027c0ef888f0da600ac31882bb044a36f49e08e7b02ae430c05b426981c636ac05985c10e3e0afc94f86410d360a642e281630b62050466d83af0aee1fd441087c304d231fc1ce809f2b020eac25984af284a078c230849b044e141c8a043ab8b8a558424a437d82ce026a0b1c16301350d6e2728f188533038c14c416381c6059c6d48b870756038c0b38da9170e541c34d8dab01661704aa388750ff24db49f8816285331c7c46640e38f5602dc42380e328e1058e1ad81bc816f02dc15881631baa2e6c1be8298816f058c5cd829902ce02dc6d9437d816e36cc9b1806b0d3637bc1c687e11bbd058e2d98db302c61e946f741639736377c2d98db324e24ac441d83a905321a3c64a816306fa34f44a084de8b670a640358ddf173616cc76693f1037a16de8d380008b671fd43e88b9b1bbe02cc6ef84c313ba30a22bbc0b1075e3b140ae8001022616ca1d5c3ab19b5122e2a380ef2a06517a1ecc70307810f461438c0f179a09d449e8bde877b15dca29437f9f4a14947b242f18652345a0ddc0b1016633a20b8c47508e6448a08fd4e3202e53540b840b78752375405b82b106fe4ca46ef40b7823e375414c83bd037633b42e289f7234e1a6c0428ddf0b7e045423184b9016d06ee6ea8299075217140f794211bbe1cdc35081bb05124d1c13d810d0a79047e08f8ced053206ec1dd88cc823f06f4138829881c7169ca0484d901c20f446de81bd064e038ca8681db00120bc42ca811e85e30c9c346811fa59a0a241ec82f081c71e9467740e18b4e50240a08dbd0b8a0a14733951529c61bb426c847f091616240fc80e101c6))))) (q (q (q (ReplayFast.packedGroup 6 0xa241b1406f850e0a041448bca80a30a1c593404f980e0a0c6b6404d85120a1c60a4049890211aa017cfad08323eaa013cf7f00e2009c22891ab00925342013c071009a009c2259590804f01348d28027235218cc31b91b3232220e4a5c4027a34a00bc8d1804900de40942388027009a01c48d4804f10a64bbc2ad83e6809f09e4024806f00e2102420784a1093e013c2059092805f00bcabd8049235204b487c815128ae12ac3138235015e00842e1890a809b468c13c8071235201448128955234a0dac0268857111a0c4c27884f721f212ae0a88f24809b09e4024806f00e246a40268409226a128484c909286d701448128955234a00bc31b949d232101468d18279009201bc03891a9004e11c4255909300a20dac27b945921f10dae1b5831289570124037808327b90dae44583e684f3012428e80af00de01c425591a5089609e41b544ab8092147405784bf2351012603891a90892469425591a1026243e402485232af901268d4807108a646ac25591a1089e468c0248603232204c4a4f90f8809301c48d48453235612ac8d0813121f200c422491a50c5622b49c5840f0092229484944ab80e211248d28453095656440388449234a134487c8031293a46440278453235618ac2078857111a113c8d184c7235113460388453235611248d2844f234646a427b884310962234ac884ab0625131e18984f109ea131a255d1a90a3a148c26891a90a42148c25591b289a3523c89a44c7a3620b2c40e44c18b86200a25fc523267244d225ec3bd15ed12ae18191348533054414c401b80360b949be440ba35e102c8c844a982a23082246d17b0d72462221cc6750872493429392668873148c254438b884e173a19bd2d328650b9e08b84c9016a2d3a0fec3cd03a9060e802812f1ff5059e1688fe8821b059c5c6848d05ce17140c18b4302ce2cbc21c810d07761ab45be830b17562d5c14984aa8307059c0b482e70b4e059c5c68b2f066e07b414a87ab091a2ee410783a11b7a2dac1a2818282cf0b9c0b3806b1775059e0b3879d1771059e17384bd165e059c14381fd1776083c3478b6b17420da61c2836883fb2cbc14382e7071a0da44e68dbd00220b6c5d08b7d176a1cec08b843700e201b47b94167965e0a1c1738b4303fa2eec1c58167097e2a5c1b48ba083fb0b9c1078b6b097a022c0fe44bf850e0b9c0b38dbd00221cec54b8b7d176a10b4213808b141d12f60b38a968973060421390d0896301c40a642338d9608ca256d1a718f5125634486210f0d06860d084371899123e1b78437166912363d28bba88ef14ac3cc445f872e3aaa21ec08d016612e406887cb0f9a4ac43e9842393f23b6a1b6d01f20b6148c8314363850e09d45ee417386da0d8c0b943e788460f9a189c4230625103e211840e8813108c2044047887a011a21dc43b008d10fe21f8046886f194c0234435886a011a219c4c7008d10c625e8046885f1584023442d89a2011a215c433008d109e2a78046884b10bc02344198856011a1f1c427008d0e4e2128046870710dc023436f8c9e011a0b0c5c102c1056e0a0815a830b4c5c0c2436b8d66163a0d9c33d03650c66008838283b30764010428586320082107c2850041080e107820286630cdc17fc331064e2fba0b8d12902e24042152c6150aa908d600782fe840b292438b41ad810a55bc000405b810a01ac00040118e4e2604008805b1b7a06b4a8683e3040a1cec1b7926f1e46038438a8552840b016c1f185a72a160d8c1b5950d035a36f42e3841912ce399ca71820501c208d415286f9061e00ec9f384ed0725106602d950d035a00443938419008e005c3b8836f09c1106602d85c707c6169c2ec842309b1101e0988a1e87c726040b4436f80b6542c1b7950d035a171c39385a1146a139479184be85a310c402342c9896215b42564011802200820ddc1bb1f7906fe9f784e50a71004639380110ba2005c0d686392a1a51ca008c0110b8e168c2ec873b008e1c9c4c0950d2a160dac1b18293037e0dbc0d682d10ee205a403882ab2b0238dc240827d0be61624299825880231c9c4c0950d2a160dac1b1829306da06b4142801105a21dc43bc8701059240b4957827c85a3005c31c865f0e0217e2008c1bf2a160db41b1836b2a1a06b41428dbd0b8e1c9c39e83e305b20b44380876f205a0c2c957840712ba10642c380110b0e1e0c09686b51d9e455220cd117004648cc8f99239235a487c31a84fe880f4e042c38fb287c7542c1b1836b035a1c9c164953d09821de2164c2c90ee2005c4ce43d18ab2011a138c27101350dde04294ff00010d7e391857c86ab1c6c291852122b90c6e8a7871b0a4a489a176c3b306ed0b56339858885a71f243fd877b059b116c0a684d50c110afe15f898f16410afe05880b317c509fe753804683ab075413f415b87320b340ad42b381963cfa158c2b302620ac2159cf5d019a3ca20eac1d503210ac663c8fde855f3d5c7ae80cb1e790a7e83a812d21010a5e2c28583288214cc18d427f83223efc0968f58849b32f45b18d2b07ae34a2114cfdf1eba04b47b7420b8af6117c02341d5825604bc7af41bd88e62d6a0ddcfdf025e3dba0cfd199228211f4401419d833a1afc2d4419da2b21aa48aa4185a8f251fc12d4181880e011a0bbc0ed01de31a20b5c2290445058e246841882af) (ReplayFast.packedGroup 6 0x148c0c392508103026c127837d0dca0d3c1099383012240b430d86c1010a377404083e700ae09de13b811c87cf268c08e421f80e2136410f41dd876e0f9c331809b276e03743e4837d2892077c0a083ed20d6152c0ee800d029a038c13293450baa141a1f3d3b701ba1f241be9449076e077c1f681dd07ce09921f6c09b073a169c0a085c3021215cc29443e781360e740ef854b0bc2089c8168269061216d216cc38f05b108261dd820881733ebc05c8faa805f00bc7d7413ba87204ea1f1c42d01ad08e6261823880bb017498e43d98a3e1fc21e0d1510d7a45521dfd47b11550e661c18fac828705140a1801e85a310641688fc886e7391c72283831c910dae1a185c50e06030c3bd801709b10d8e46889cd05250d56610946686a70eb475d4327864e0ce46c84337822610bcad2414b8fb6052a0dbc5c1022606dc9b6433183be10a412d42d58a12465203fc07f05a90c6e1aa831a85e30cc4178433388fa00fc2838c6082433b9caa68120864b18e4331865f012a09a2191cd650f5634ca189c42f13850bfe01683ec8567369c3d28d70856342d485783e32161006e31a801a85073f2c7ea83e31fbd09cea20943484d328540f78f228307060c6fc867d195105ce2aa85070bc605cc006931884af38743d28dc6837f01b40df42559b8e156c6e1421f9f7a3ee42158fc0842b1a241fb84950e0a269431241ff83fe3852103d43526e24bdc96e41c3a6e250d43cd41bd8b262b8a0ddcfef1fb610947f4418f8b8651a44e28af6830b3fa47e884351fdd060e33d8679193101fe03f858882ff3f6c7f483e31fa105de3d58500821711640de810a82e717941fb846a82df11dc3cb416381de03c4545415d963203b40adcd5b01de2b8a08cc1770231055e00883468297109c09c40f59d72027c2ca83f102fd036e0ef83b704ae27b2068c3912a9102e61f18fa880f31a0ca6a40518a0a1c32027c3b703be4c8a026c84527d60aea010c021010602e402780af00de077c259826700a201e402680db1e7a03447a587cb025a4ac479f815d07462e9206dd449004101361dd9432804302e4010804f02de02bc03781df04ce01341a282ff00f209a47a3839d1e6650cc0188172809b0084027816f015e01bc0ef84d504ce0e5c10a821f044a063c06d807904d2169c1b98f3311ea399c16380f5009a0d4c10b89490d22097c491943100be3d1c690812f02c63de205cc16f015e01bc0ef826702960d141cb8157043e0b1c15580b882af013c010816f09aa099c03780af02960d141a689972756077c1dd81db002e3b5c30d826a829702e40ab80af00de077c13391030f6e546c45280d9009e05bc057806f03be099c88188a50f6e546c2d3839706e6087c47a84d702b6013412a814b03063de40978fea8307058c7b881c31f39058e09784f51ed5052e0a58fbe82af02bc03781df04ce56743db951b114a02e41ce80d9290902e6027802104d205ba027c04f02dd01d613984690a4a14848ba405980b201d4292852721a101d64849082809f0084133806f015e0eec0ef807501720614092834d009d049600b845c809f01d402781631f7902e603a82b304ce00441a6816318b2013c84c81ba80eb02bc03781df04ce0eec19b4059a1a6438c291908e809f12cc15980b9009e00840ab807527560164092415787de44ec22b4125a87e075206cc15103a9013e02780b984ce12cc62c82b3019a008405c8f2d03863cac3d982b0809f0d8c06580cd04ce013c17f80d900de081c03388a500a6060c7738125210e04c40a89070824b04bc095815120f1036602780cd09660acc09282b11e6a04bc3d98f2a809f12cc133804f01b20acc62c8125a7620cca06cc0cb019a03640ab88a5006240340968ecf20350366313945700a612a414f404f819603347df90c10c4e4142010c26700e20c4c06c812505660c8c0108c591f7a47347dc842b07263f047fb8fba804305a41a28021064601c409282b301b20e644c9832505060dac7e588a91ede0efc05b804f022604321dfcb2b0226300a1b5c32505060364219843118590c9603880d9024a0acc010834506460e644c983251f9622a42198f6b1ad2044c5c4432580e2036409282b3064623fc19288a91ede044c5c480b702190c9621984311b6d0c8e1918021864a00841a24325824a036418980711f7a10cc2188324866722a40ea4323824a0c8c4588084864704940388427085a3f7a170c42703a70044042412589b203660b7831300e2099c03780af03be0ccc03785a301b20c8c03780af03be099c1b9816881b3049433182e1069a074c03780790eb62594191807101b2038a092c06f015e077c2d1807104ce0d8c0b4812506e60f021b1c32300dd0cce0b48125013e3162191c09f02d10c4e0b1801106260efc1438c1507a22ffc0388085022e048c7b8431382c60bfc18e807107b10bfe178828305fd0bc61788bff06462fc2178c33305e10146144805085c30a241438c1a8387070c170828917fd0ace057806f0776099c0ef8ba5056603240b48151055e04b42d542b385663dba136c0a703be3be2134c4d5050e02bc037828904da09a206cc0d904ce01bc26c84870445036613385dd1cee036410a80ae84d3304c5538b27183a2ffc608838d04d109e66e380b3172101e614480790166014203cc2871825012603c8048815f)) (q (ReplayFast.packedGroup 6 0x18cc290914118c23e3401f860d1ec213e415686e91182231c38e417381e6198c0dd416781fa008c16f852106ed036e7e18fe901e606ec0bf81a902623d8406d8333054903ce00d83e1030a3bf431e90fd00360f840b380dd02e6198c26c80f3093505ce98f800d21fa3dd47f48173287e04b47b04173803618f477e816701ba43f47ba9307035211b424086632882008c9a48fa105ca18d47f48f8d0c1e05cc7fa85fd09ea232497782fe82e71dbc0978fc282cf059c7f141278632198a079c10906be119410080950049006e00d8fd11fde185431e80f3045e0ffa079c0770c2a06a477e931f0212000c200841f08fa039200dc1a91fa23fa41c18fe300363fd48848f6101e601dc23e8029004612a408485890a6604b47ba40f38c3e03cc1ff80050006106c53e844a80373fa41c18fe30352006c01181270052191ca1a81732632000c205402980ee11f4139401b9fd20e0c7f1864d03521b1c014807708fa4c1c7d084a90a3a04240cf8589078e14cc00d8f7489530ddc97b85251ee900a67f487590c9a06a48cc8f8d119e13c498383c700523d8420d810902e5006e3a0801a82e705cc97644a387063fca193c3271b8e0cb46b544a189ca33fa00dc6c70035101e2038fae893f1e745d444958d4e1aec35a923a859f10a416182cf0469101e7d584251f610ff62f685e309464c021fdc3ed01ea49ba031c0631f6105c6203817087270c5402f841a862b4b541fd831507fa178c117814c85a3042407e806885070a0c16882831f9a0e4c7eb44778cc624441b5894488d304242bc80e488bb0424072445b821a02cc6a5445988b21d8c81c4459a0c61d848284423816602c4678419baa5a066a0a2c077028a4b5a15dc2bb10ca21b495887ed08450e9e26684c31b6d0d6e084835a86eb0e9c1ba8b9284630fc411844518c324bc2214c4e508510d6e07e835a881b10343aa875f21c9112e084850486d7184c04a877481370dac04d436386c6026a192c325013509a6134809a8873312c04d4433897a026a092c125013510ae57b809a80f301e404d4429a96e026a20fc4c101350b36166809a85a70b4c04d41fb83f6026a20cd4bd0135103e483809a80b7016c04d43bd877a026a205c4cf01350386070809a8813131404d40c38186026a18cc3190135078e0f1809a87f3233404d415582aa026a00bc01701350fc6497809a83b7076c04d420d841a026a1f7c73b01350fb650a809a87cf228c04d43178b2e026a188d40901350c36499809a8613541c04d42ab8556026a17cc9cd01350b7e51a809a85871b0404d42a1983e026a13bcf27013509ae2a0809a843f135c04d41ef9c72026a0eece69013506c6a01809a835f4d2c04d406b80d6026a0c7d363013504262e1809a81fb168404d40f78b8a026a073c4d5013503962ec809a81bb175c04d40db8baa026a06cc5a7013502662d2809a80ef168c04d40639f5e10d47d4405f9162026a01ecc2b0135001e04d85a7073a0df4003805f00ee00f479982df00c60a842da4063868a048c06c403d80be001c01e837d073a05048358099069e036ca3482f100c5036e1ce81df00be050401e830d06fa02641a7800720d60214a3c86e50871026601e837d01320d141ce81df02820be204cc05f073a00f41be81df0282036c17883b7266a06c4186880505be03dc12480dd0132089a06ec09b041a41dc012892301fa077206dc00700be41ac1ce837d010a00f40ef814128f2036c21c4063810a09ac21c405f80be00f40d7839d028209da02fc09b06fa00f40d7834500aa017c1ce80e51e65001e04d803d06fa0e742d380071e661514a4e8063035e017c1a280e480c7026c16f80e709da063a003c09b007a001c001806300be042457b40078136001c2e1803d073a050416f80dd01ee4c349a641ddab061dd207bc39d03be077407e83f881bb077c06dc649061a504a003c03d073a0504003800f09da03dc06e80db0136170c324864b0a85036e06d941281cb51240ea403d813600f41be82c30692087c1ce814101ca07bc0ea40e5813600f409185c30b6a0394091958b0cce4c0a161c01104cb00f40918265043e0e740a081d504ef026c0f7c1ef04d753d44474265807a0df41a2424f84d64eaa10fc03d073a05046c788af01eb07bc04d40e3a24a45c40969278817b151c8b7918709f643c2049c0572995013e7e08fbf086a3ee201ec09b007a0e742cb403d813600f41be8081069e0e7479980930b4e1514027883711c5013e04d839d007a3ccc0a0837d0b4e02041a786e5111e0a8416f85c5010a02f40ea8071009e015c10885d908a609da05ec09b061238e204fc45b01c50266377918f0ef500b60e0802d0a69025e98d841f01c500f601e80819b7a026a01ec1df076e0e741be834f0102001400180fd013200f40188227012e1a3405e82c304c9025e34c834f12921b94a1589a303123f1a040c09b06fa0d3c040839d013e0a8c0ee824f012e0edc94f809b013e05040ef83b7073a4cd41be86410f2218c475580f50dde39dc03881c301c5025e04b88e283bb077ca3b92d881030df41a7814103be0edc1ce93352892077418b83110542036c151809b06fa1b941a7839d042e020475586ef1cee43843608085043e172c1f683e7023a180430586b51f810fb693086b524c50f9e1f391670d6a45a21f3c551022a) (q (ReplayFast.packedGroup 6 0x39c19b401386fa004c6ad80950a8e00446af4095821e03c40838b73016203c4083911315c62dcc04a8cc9051631c4a88808b071244ac35c8378821f0a1c5fe4095802603c408383cd0eea1dec04a80b103b63322058c22b0162030483c401381e2041c6ad86991aca156c896801304ea444c1e687572239004e66480131a4a0df40b281bd1aa6356c2cc84c3016625ec638828b03be0e441d982f9131a0c049e08189123205d2009c0131ab6156c0b283ad06fa03c46a985c10c0d034622b82828123108c1fe407b821e02441e681c70122043c03d821b01ee063c072858b01a20a2c20440d181a2067404595170fd206943e8801d2a41086e0e3836b0122086c0ed828e8437071c0878091051610240c7810e838f0244087807b038e0f343bd8233043608e435c842d252a49a4098812f225e0b4c2464239a4b24a24098812f224e138c11c848c8467043c048807b038e0f3435a86bd0466496c9458131025e44a47f182a504730b4ca4d4233838e043c04883cd0ef6086ea6c818e838f0244087818f04360a2c0d281c70d6a1af43288cf706c601ec7f183a5292602c486c41c78122043c0d2807b0466138c0c79447079a0e940e3849d00a6015c2468115086600020e3c1c70d72256a119c10f0122086c1458363031d086e08780d106fa01ec34b80a7033a022c00e905f0d6a4182068c10f06fa2c343ce8b0e8123086c0688017021e0244068837d0472063c9c6942d12fd0346048810f05b603441198266874b127c5d3426787220ed417c818f0c8250b448c889481a3043c16d807b01a2099c17c42db821e01ec11c82f90102099e00882db083a058211cc69700f608cc0ce80a70502176c953879d08dd086e0388090833b32843ce8c9e812301ec0ce821b1f5a1abc35c8fb501223eca10dc6c30d761ac47f180911fc9069661b879d1869067603d8b810d861afc7f040cd84b208a4066841682c30f0436186bf22f5043e20d807b821e01ec0b4410f821e01ec040801102c210740ce82390022016c2df80810486086c0d28ae684870d0c64e828f03b6136432c92088473004402d85bf010212cc11c8ae71556086c644834313922b3a11cc01100b616fc17c8719010212cc1c681f5034a0d0c04d89c9185e322467941a58436346c0d28c0284370be438c84b3075a0f545fa828727aa35020cec0810022107402d8a9316f20e345958329034a090c5b3809b021905de34b80a7013a037c8104161821e2ea40408d890022016c17c87190b7e0eb41ea821b1a92026c6ff410f80f612cc0bb819d1c12099c5d482390d2e11bc65080a70502411c82186b5085e156c2a890451bfe00042238df90872043c0b04239876a0e441e78391132e0be40c783a519f2223c10b8df905ee020c11c8d88874b0be438c818f0d3612cc13a80b106ae28242df85b71b11099e0bb819d1c12063c61b833b04ce0a2c67c8e09079a2ea473d80b11e8e1bfc8614267833a382461b833b00f6236423780a708b21bfc798419d80f61e740bb819d161a063c17c8641096630d414383bf01064a9c1c88217112906765d38b0d0966099c1e683bf254e263467b83af27aa37da03dc37d04660044040841d024612cc26c8017033a099c1d287a500f637e49ea8ba8874b099c5c48d692a8a36da0cec19d053a0e761ce86bb0d7e46221ced1570d6a455214ec0f701b2252434b902d0cd250940f1839d0b6a0894024800728920fa414e423386fa05de0bb83a51b8100b67b884271ee2005c7b986bf0d521ad47b38f771eea19547b2802d1ef603d429089751ed900b631686691ee205ec119861b0c3a3de47b5802d1ec50e661cc8fae8467186411944bf980a2a9415d8b24897b4864291914c8973262c7b985251fe512ae26193d489530a1c266808d28f63b92251c5f52aa900f6220803c837b06f4388889115c1123e26494ba88cf3084233448b84e2364223cc0e7089e18240ea446f88de14f40458b0e88df14f4650446d80220c6425c805a88cf4c040da439384160e4c0a6416b815e05ac037404f8cc6013a225c32d1ada2dd410d8d6e8823104423c8bbe886b403c2379014883703dc99b80e4882f160479a440b88161d24a9b440ba1c61d8c86543ff95363acc5a443fd973e02d45a943e589460e0c2928f72836b04240da43c78842027a1d3c59f0b3a37e200ec01d09660a821afc14705ff01ac0b4401d899a00741d384c31bf20bfc3ce8df685ff130c259837d16120bfc6f8833381fa0c4217fc4c31bf20e345cf801100020454245401d898600720fdc4e70d9607ea172c78101e10ab608b87a517090a9624686b522f905760408122823303c433d811882b73c8c0c740f182b60a9c078815c84c33dc47b584351ee501a608487790ef61cac397910903aa4f942d6404f8416039c214806904c208d41be91a70cfe0d24027427d852209f4031427380de018a130c429013e4c64323830d23aa04241fe406985861bdc27280fd07ca03e428182610212039c0348663013e08042c4822f9c92391c21a8e40840311942338025082e007a0dfc109037d07ce33781f283430304ace818592a605fe145893d0cee0ecc76e89c882e70a54349829282df1ad406d416781ee05ba079c1a1022a123a06dc023085a3f8a011c0f31fb605fc0dd8fe901b605cc39e876f0eda3fd401181670d8e) (ReplayFast.packedGroup 6 0x4ac0ca81931e6204bc79a412b825a04ac828419da03a406c0988f2b032a064e0c98f24832b4034803812f2025064e07b80c300e2363c2298a0d212d0626140823c82eb0b2c0ec4173803a08a20b7c0870ef505ae831875320cd059601f877a82c303f42728548810f00fc07b83ef06220a840088081018601ec06c800108360d0c0438115022e04345468b610a2a2e12043c3cd02c100fe01f8319096201c40438319007e027c26c848702ca06ea043c2e1010d059618c803f079a1aec2034087863200fc038808709b1051626c8392807f1db401f4109814e358c0848037117a13940a282e882b310bc1b782d10cc63f9a07dc5bf022a15440778599032a0d4407d83210e8a07d20abd14f299e44420a6c47308e245ca093c4a10855047e07b89f68143082c0498454806f00dc72f80a0821f32c474440958f562312009c013234e0cec196809500d6043a08ec79d1709025619683390026469c39e867f0f3a35cc14283a307762dd4665827509560c9a009c013012a01ac19d832d021f1e7460640958672004c39e867f012a0a141d180ab0e96112a04ac339065a1e746b9404b813218ec02586a5035d004e0878013077202541fc8168821f1cf400983b9050a0cec08e40fb923a12d204ac339066a1e74699401380d60cec00087630e96004c3ce806b166e12cc07b89f70d3602c40358c4080270c743b08757067601ac19a8013012a1e7459b40958e7a01ac000811501f6094404a9481012a533c0a640fb85360e3c03581ef0e660ccc2bf409581ee27dc0f7873317aa4634177848c80271cf43ce8095002503860689087218204ac83c40d1853e04c4097907081970df404f86630022038404080850246109c7b880bf822a0ab450840af8eca251c08f847d26f6187c2c4850507a5021e0438fe681131eac6e44087829a01a4243816e80e7392472184251c8d01a6038809e80c71b2c0d8405184761eac953402f810a09ac000401b867227c2001c3ef000601440b4400380a2018c001801b00d2027c2438489005e087c0398293052a117c00340738036018c0018069013e1224243805100e500be00d8063000601a404f8489090e0144017807382d6101a034c06300da00fe19283ec805f0a4c14a82e3000d006e0288063000603440a6802f18c200fcac08295003500be0318003029a034430a865f0c7e01440df801b05260a5417182648037018c001814d01a2185432f863f064a01b4028802f0042006c057405187de014202ec0e700b90146028806300da0be2028c063000601dc0a6809f01ce121c043805100c6000c04f814d090e039c06d809f086e1aec7248407079a01a2028c05100c6000c04f814d090e039c065405180c6000c04f814d090e077407384370212027c0a6848701ce036c23e8fe71c92107c21783d100a2389c3c08ff080c700a4030c0770621017603b845c80830ecc1c889188053039c038401b84be0edc12e837103ca4b44044400387de01040c7804100521ff4001801b26e24754030837d059e30840ea400380820f34020805d000647540c7405d808200a43fe81271cca09ac02e9307078a0cc4060850d00720c643ce89c280bb00a43fe8127003653e406d86bb00c5010600d81270052017403980bf260e1ff40e787bf00820a543478209054609a41dd91a70406003c8ea40738ffa01ca05fd3070ffa073c03b82950426084424d84650dae028ea1a877880bb0c6401487fd024e006c02e8073a86a4dc4784804080bb04241a6834f00ba14cc0a2816901f620da02ec029069e0b0415a834d0ffa049c00d822f01460102014c01b024e0c64014930700ee01c425389a3041601cc1e6806300ba510417c405da60e120402e892b018e136a039c01b024e0c640149307094e268c02080f5041601dc323944108ca11fc01286250e720d1c15c82c50776223c428827280830a4c0578062805336bca0b930709b64bdc4c58261062610bc10384108037056400d80410c8605d40148073017e01dc24c846926e102fe2228485260e129c9b8810900ee0ef42c440738c4645041e18496805347540019371021211149838029043e067c3df8e65137a09da014c48923aa01849b88445260e129c4d1802911b20f3475583970cba055a020c01b088a4c1c03b8073090e01044c580bf286a4bdc1bb84b906fe07040f48f90817f4c1c22284a71316268c244848708fa01dc08488d909260f340b98eab06ca26cc2f1841f0b12100414b89a3068a268c47e839703be3aac05f83430626136a020c07308fa087c3118041032e26140128647021e042420f88f71335043e2438445019701dc043c377084e10dc7f3407380ee0fb422e943480371114983801b0cee121c241861b010e01cc0208e77032e45044988631083e191c08792f700020f9448f4073a60e11149c088df02ca3e2a00dc073088a0f8424a801a80e74c1c222929d0a1a01cc1fb8623094e4e040c480cb09a506260c9802904460be40374073a3aa000c007937102121114200820110060dcc89c807282eb186c1c04165821e0e0c48f410f9a5e0e6491840f1885e04e2009c73d06460ccc009409585f21c640c7869b096635945b980951abe15446a980b18b7e02cc9f8935d0fea15c4a66409596e6063c34d8d65234e34941d68d530166170476d87f50fe61f0c3ed95471a92)))) (q (q (ReplayFast.packedGroup 6 0xc03d4023850e008c027d1a71815008e1438b35050e30fc08986b1050e1aec76680b30b821fd43f987c30fb6551c1be807b00ba0144042817700be0b4402784870045021607783d1026901461438ab28077002c00091a700330dd4159825700425512005c06b010a002c04c801901c60e7c342868b027a23e40d5818b062e49bc9f38419234e00ec0a682fe8077057c0aa4019a34e002c04c81a30032538c1d08e6704821bac18b817d07da05c44e180c1052214c40d3803b21760ac4354824b216d00660d1805100a613f49a38df7194e371c6c88b1300323944680831f062e0e6c6a8405397622e9c5a488491535002e347805d234e10b40d1800b17222d2400d8b8326a621043e880d501ae270c045831707422a6a005c05d234e1a3c0d184fd00a6329c6e383271b224d4c0898271107e34043ed83170412002c09983a1025a157c6a8407381ba10ac551850b00e500960168168803f139407e8145082a00940cd801e82c31f441f1415daa2a00ea008c01102b903de07b8160815f03dc057419b81ee066a0d3c0f7046101fe07b807e834b03dc47b418b81ee062a0bec0f702f9067e07b830a833b03dc154419981ee09ea0c9c0f71015063607b952c82f303dc2c44177805a311a0b9c27519b90516209863d05a205120b8c0f709ca03f472c81690b120e84a71866b03a104f607b839f09ca026409e84eb0bde0c3c39a415f9c66027a084c1510211032e038815f1dfa032a027c2d1009d057e07b809f04fa0eec0e140a3807e3bf4051415b822a0b9a0aac12b1169053606c8680827f00b41704063805a018a096c0fd042904ae04c833e824f06341844119805a06c2085c009162103960048a9881c7026465640e18d9a0b52061c0fd0a2102a603b849a81370eb40af4087805a0552029c43127a900f6054803c808709dc16183f508821c5c093402d81ee0df40298341007e103c008801d008655bc0d6812300f601d41e483cd06860c74043809b150a2a740bb8679050e00b40f19157031e50b4aaf409b81ee014c01f840f008655bc1be83410022048c0d6807b063a0d0c00e8075010e02342cd877d0b7e030c5568c89050e00b45688dcf0135030e2df813f188a118c05993f107b2043a046cb15156a069c57740878b3a021c046843d1b2612dc6a9408d8b7e3ad43f192b126da4fc411f8d1c810f021c59b8b73050e0da2043c08d0b3a19e475a87e910d63b2c11f8b6880eb045c08a8a8d164a2e140468287077d010e07b837d00a60d0c08380110682048c01f840f00860f3412c806b000201ec03a81170d760a1c25f407586fa014c1a18107007e0f3412c80170d7e3dca021c0f70022014c01f840f06860d046c780750132077413583950dda0f3433b83c523ca13bc021807e80eb03dc0088053007e103c1a1834106fa01ec043818f0d36042c07b82f90e42014c1a0803f0022021c0ad81790ed6000403a844f25a60df41a18107024602f40f99071211a0b94845408781ee014c17c88390ed601d401f844f08a64b4c207834312961a5c814862503b501d607b8053007e103c00e801106860d041be80c307e2041c000812302e6021c3b6828d00e9026e07b8053007e103c1be942d06820f3476780410a7a158a029c081033a004407b80e5081e038c02980c12ade03f4040837d05f226bc0c783b50e4205ec0bc801701361a6c338877b00f6042c0708039073a19e41e581a906f654b2070c0f701fa038473685092a59042e0008117091e045454685bd05ce2e141c383dc81cb0be408580e500a5042e029810b0e060df427282d1036a08d40ea410b8022014c3ba80e5aade02040009435084e01c42ab818109923dc2071c053018a063a036c0e306da11d4110405381ee05c43bc877b00da103c1be805318421824a2c809f0c8e004497a405381ee05c43bc877b00da103c040805303aa4f9470d81a480a705c43bd80530e0203940c984e1031d014e07b805300da103c1be942d01ca064c0b893a5126a0e3c50c8367051e05e4113405381ee05c43bd862100660664036840f12ba1274029819300f6065c15e837d285a4e940958c9d076a05e43dd81a908ea1ad478240e581ee05c43bc806d081e0204072810b03aa037409193e50a6e225a085c0811d9e03dc036840f02e21dec4ae80e50326263434b837d014e01ec06e8a1f021604b4098812f029a10d2072c0f700da103c4c680e5048603dc036840f0326263434b81710ef21dec040837d126a187c0d28ecf0232363c3bb819e823306a408c8f1e834b0f1c0ea419f8bc60204a1892d3033e3214122818e833f0ecc995825a832703dc0b893a50ef21dec036840f01020df40ee8395041e1be40c98d8f285a4c4c3bb81a5035e1a5433682ed01ee01b420781710ef24e94040877b0df2064c6c7837d285a077410793130eee06940d78ecf033d06be07b83950132083439584ef03c224920d2c0f7010201b420781710ef21dec37c81931d9e083c1be81f10389067e14781c90acd064e0ea842127ca100c04f4171802e01b6040837d02e201ac0c9835518424c0423b806d000223741c541938102064c0cec0110245064e03881d482e31de43bd808102e2048ca1a8069221218a40ea417186fa02043bc877b00e205c40ea8467221214c404f4171a7ca14dc412809e825b05c4085412b833a) (ReplayFast.packedGroup 6 0x360b4800b81b200141be8311001600345d8825707420c5c1f3848b1a0100361be80d90622002c00280030a3a003400783751cce0e84a7183f905120c5c1f386ad0822048c00d907f210255ac48181f8801f003c231837d001a000c2de80d90622002c25980050a3a49c408a87f50f8612bc34d86a9023e064c184812300324bfc060804b2111003e1be80d90622002c144800f075212aa007c0d906220df400280030a3a0dd45d3868f29c6039c24380ca801b00144e180b306ea0eec1fc400b896600140018dc704f22e4474487f510c21f0c0058dbf01ce109c0c0827f0d52011a005c003000a371c2de83d72a8e339434d8308800f0e1433b804c800b00a400b802106121a84002847b000e0b1c0408022800f00840ed80050c4618840168517001e002c72c80068017008418480030a3a00a400b81db000a188c06e80a0800f008418480030a3a00a400b81db000a188c74a800b02f24d140068006801f00a400b8021000a076c31180f51d2a000c28e94f7001e001e24e8096800b008418480f507763a540148081001600b4001851d004a03640a080a500920044013800727be00ec0c8800502f2363ca7b4005800614740108309004a036418880f51d2a020400393df005a002c052804900220eec01d81910126076c38086190c3e00142a38029004e043403d8719002e01f44d680d100da116c08d8d9d002900ee0a080d900061474070862f02a601fa003c02501b20c4401480170042076c3bd80070c4a113c008802d010202940248f750d6a3dca003c0d906220084052814106120eec005802d0006147414e8697048a001c10c944f0555009e05281410776076c00b8081024e0fcc06185170c4a13a407f81530fca1a5a010c029002e000c28e80270ef6008411b80810052005c013877b004700b41a240218052005c013877b010200b40108293068a083c0608049004641fa013c011005a0a4c0408021033e00a400b80c10836009c2248259231e286c15f8f44804f00b420d80810042001401480170006147418d876b0ace132c23c80e9059a463c178812f097a055c01381cb054e3a448aa4015802a457c09890ee802b005409891d90c56458200ac19508ea43d2002c005002a000c28e814908420fb200ac02d01020084001801503b60304149915302b642d200ac02d01020084001851d000a178c97a8057002a0a4c7d74015800a179400580030a3a178c97a800d08d6003c1348029005a106c2208e59005a106c1848081000614740b6816902f253dc0938015018900160128005061200a400b8081001600b4001851d01b20294188801100f601247b8844f007645bc1278e7b203a0a7423a9182807700440168081000a02940058049210e00a401d807b01b20c440a083090776005c227916f0082054480e80c708ea454c8c1824529b200fca27877a808303641888029089e00440168081000a02940249087007603d40018041063a1dac09c80bd0fae04349588eb70235010601480172302001418486a108f6459489f81cd0081012605f8002808346048bb916f22ca43c452d913e807f03ac1ef403b8612076c040802d024e03141f98015aa72145a002c081005a000c00280c1004a54540088014800b03040148017000a027c040800b005a000c008816902ba005601180bf210d0016008803b018200a400b808100060374002801502b646043549184802b437435490de800b3c8c01d80c1001600b40018e5902d200fc0bc818d00924d140bd8005002a01641ed8022807f49bc001851d1b1e13ba01dc029002e002c001851d12d20494a43816e8053002c00e802d09b200a41508333062a01ec09f853b24ea02dc2ae400b805a002c1f780290046030404080030a3a004409f846d091e421a014c0030a3a028c01f81db01ea0c241b58165017601a2011c0390f4a2312005c3ef007e01dc188802d295e396400586fb060e01e40b2877508fe18ec0ce400b80ee0c4401480030a3a0fbc051802d00ee396418880af0d1e00b403782950171000e001802d03a5000e00580010076000c5d8800306fa008c02081ed178e2a6c1ff805301161fa402e81608083000c1be8a9b178e469c02084c30006008c05a8b5d16920a2c0ef82090722089404183be80830e342cf84c30006008c34e86f100f6020c5a480d50f961f3443787d31d0e517c02e84c305f2063c331869b16e20434164817f00be1394202956100e5000e01180030082130c05985c1009e5194256404f804601041be804f163e06241d68128809f130c1be85c101664b248d38aed075a22cc2c840418006008c6538e1d00820df417c91a716261c646c8859f0116053c13783ad02261f8c1ae882f05d60ca461f4041994e19ec70e40038046000c11589130182013c020805d0cc601c406d86b51e99010603d83d71c3a19e4020404f8006008c33b804f00830df4020404f8d1a1a1c4d54041803a01ec032851a80070144042804f075a008c04c8003095630fa001c2dd0722000c4a481132a8a34041d9828b0082077c1be8ef51ece25ac10b409985ba06a4aa28d010766263414581df1dae0d2a028c085009e008c33b8051000601ec33c95451c3902162f385f51355014661f8beb129a3352027c051009e0be48d387311b4e000c33c807a80a3013c1be82f9234e2bb43988d910576)) (q (ReplayFast.packedGroup 6 0xfbc06f8010803f0014001800f003e10bc331836f1fcd002e0028003085e003c0098fbf0596002a00fc05d004602ac02f80f90202009421c84150882050c161835b0dee1c2c00f4025802a008c27280fd00ba0e3c01282b7079a0f144cb807e804b000c00a802300be01740748025089a143c01489c9004e03043ad40298012000c08480df20ad009e004801513920afc02284a90121009600782c3234e4c04a2581a529ae027a011c009000601743b4800f002a04342ad80252b3a008a012c00900060054086855b00ba1da400781050f6e008e69083cd0033000c00bc00f00263efa007c015002e01c46c7800f01ee521c011801900620df4081401980e2003c00b80188047008c00c87b100aa2dba011c0fd05f20c4408c844f0da2030a00cc1f70665003e00a82f90012000c0868015002e09ac1be8023005e00640eb80030012005400b826b00261e740078a9c8033001400c8023002e00541c7884f02324bfc776818f0bde1b4ca18852d05b222940cb894b0c09008e0018009002a00641be810d0ab6005c135802303ae058c89640238012000c038810d0ab6005400b826b00320df46c7884f1c6614fc1da805d25a650b4011806700ae10cc229840d02d6037c0c2879d0071008e1c78035006614b416b896d079a230c195825b039100666c7801500620df4082401780060014004802300e203dc086855b002e00541be802525e211442f283b5031e0174131942d0032027406f9064804700140018009002e1b2c03880150046009400086d509460c142a8837d031e0fbc3528019013a037c0539064804b01ac00a4023802a005c03183b1071e0cf401194870f61008e0c79447079d005e17c8015800a002400180cf002a2a3c01183a1002e004c05583f907ce0c5c5c586ad06922d44462869f081604ac8634023800a00241ba402189ca03f4010830d05f60bd403f402185fa0bdc03f4017800a00241ba8003001205a400b839b002a04342ad831716a209d4001839b062e0254060800329c6004c85a90c1052208640ba81f8802f05a400280171cce538ca8f919324fe21e40cc83fa802f00240018015002e04342ad80090d1e0e8418b829107f22cf414086ad118a42d200dc0130005005e0048015019e2a3a00ac7ab000500460098f30801f000c2a880ef027612d2005cfeb0cc61d4c7f340098012003c00b801b00f600441f78003050e006c3ce8013001602cc21781b7021e00048d38c0c8023000c00b801b00f6002c26180b30b820044041802110ea22fc43184af08c200541b7842f0d8a10fc33b83e10151005600d80170029008600580b30921004600584c3002202cc2e0895f045a0d449ad401b86be004200bc011087a002a008c00906fa00240c7800b0986002405985c10d360044035807b2a8e21d43ea89dd00350046001869b0f3a002c261800900d60be438c83ef085e02c400091a7011900260b48003000a1e743d5800b0986004c05985c1002200246b98ecd02261fd43f987c30fb603c41f7807b07ae551c673869b05450026001800b234e07bc08f80090e321a6c2a880b080230e841f3800307421eac00580110d1e005c639831705e6332a00bc00300163b343f987db0026044c010401180060e843d58011001635a418b83d7199500460028e6700221c241a480031cce0044384800b1d9a1fcc41883a10f5602cc1fc83170d5a093425d840a8023000c0058ecd075a399c36c83a10f56170418b801102e636e49a3852f0135004600187f30f821fd43e187ab0016130c00980b30b82118c1eb95470326338435487190ab61d9a005c003000a004400b837d00160fe41dd83b90746004c3d58d6b118a337c089835304ea1fd43f987d10fb6008c00e8db701a6020c04781f9190603a40dc8137021604f412a40238006004400b837d0026002c1fc83b91ad6044c1dd88c506a61fcc3ed802187de03c200bc0030f561e7400b8af4803700142c88ab4802f0df40358b148023005c00180cf06be0be40c786410d360ed400880210116004c00d814707de029c1d381830d2e0cbc0d4906520aa1d7c3aa906917d241b468184a507d5005e001800500260d7c00d80110f3a056400b80010f9e04540a5401b800600441af802107121e7470880fb03ce006a010c0030f3a32a200bcca9085a022c14080d6802324fc0018011028e005c03d800b0f3a0be40c787190d360064681803909ba09d42df8a09003700048d38d928033078c0c782f9076a0e444c6828b042e265c3e28ee72782238200bc0e30cee0e7c008806b062e36dc1d58cde8023001400183ef001b198c1b7842f00e23f9a005c0030f3a0222002c73d0007003403580030a3a003400280170b7a0be40c787190d36130c0058663084e0604a1a806907c210ec42e886f110207aa005c3ef00f6005c008800b000a2f1c54d8187071a013200bc011000a2ec2008c0030a3a003400580050b7e04540088e1d16260e3417c818f0e3207d470780170fc61fa4958881b13063b1474481ff06b2340405687330056006403d8883194e2634180894a8033003417c8005000614741f783f70cc650d40344017800a000c006800b162616fc75a88ab1d66490c6fb8083194e35441f7817f085a0d5c6804011800616fc05993f10fea1f0c008827f2a8e00561f7807a80230034007c69b031d) (q (ReplayFast.packedGroup 5 0x10a413b861f09ca001c06e8015001e063c4d5818d10b60074001400580120054002800105f207ec08c4009801204340058003001200541e6855b00020df40078faf1ebe03bc00f400b8006156c00b40078012000c002800f0016048c003805f021a004c2ad8fbe800f002c0038015000a003c1e688a90191002e0038001001e00540fe80cc800f002400383330219001e00a800106fa018477393ab014e00144b5800f000e0f3410c8efb0d720d82003c00300120054000837d001e0abc0778018800b0054006839100160ec4000837d00220f34199800501ce265c003801b05ea0c0c090913105be09dc2728429028a00f200dc00300120054008800106fa0f3419e800f04b2469c02d85511ebe006c00fc2871509006e00480ed050e2c8a003c003002a00441e6800b066600140738997067a00341c880fd06fa008400385510045003600580fd002a00341e683110006003c0098fbf0012000c000801506fa1544217805b01ce10a405380df089a1162006c0090006006c00a800b01fa0df400883c9062200140738997014e037c00685510042001a006c00f0016000420b89971a4200842794005800a003400140118022000a00dc003002a0cf4008c00f0026469c02d85511f7d002e00a800b124e000c004810d0ab60044000800f1ebd002e00d801500160f34004810d002200040078f5880331e740358a9c8023002400a837d02c5002e0018009003604342ad8015067a003c7df40018012000c000800b001e005400c8205002201ac02d8551023a045c7b840118002002c00c801f07de0a64008400780120ddc0728bad16da001c5d140118006005400883cd0046154402d40238012003c00a8f351a42068406f40118006003c00a8011002626347df80c10aa204447a3401f8002002c00c820500060014009842f001e00547b88fbf26ca03cc7f34019a34e006200ec0130439006600280030002002c08384e500be03f411a800f002a4c0421c830d29ea01ac1da818f23aa0174021829927064f0c7918013127a087400883c900fd002e1be8014800300541be8003000a002400a838f003e002c000833d059605d4017855107de0f341e28123003a265c03d8167031e021c03a81e304a609b406f901c8003007c00a8001184241ac00c8025006d006600f800b0032039c00a838f00023084835800f0046009c3d88443124e06cc12382491c61009e002838f05f2046477680630da63c42011cc2120d6009400a4019802a007c0008c2120d6009400f80010ed2005403580228003000c05580010aa20062012c9c90366021a011c009001e037c04e86971e7100460048003001e) (ReplayFast.packedGroup 0 0x48001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33416 : (runProg 6 (evenMask 217) (s33416,get4 s33416 0) p33416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h8 h12 h56 h64 h72 h76 h79 h80 h84 h103 h108 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33416 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z6890,(R u1 Z18 1)⟩,⟨Z1121,Z4534,(R Z7605 u108 108),Z1121⟩,⟨Z1762,(R Z5353 u84 84),Z1762,Z1762⟩,⟨Z2522,Z5804,Z2522,Z2522⟩⟩,⟨⟨Z244,Z3716,Z7057,Z244⟩,⟨(R u56 (R u8 Z1217 8) 56),Z4723,(R Z7769 u108 108),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1954,Z5455,Z1954,Z1954⟩,⟨Z2759,Z6139,Z2759,Z2759⟩⟩,⟨⟨Z505,Z4147,Z7207,Z505⟩,⟨Z1395,Z5151,Z1395,Z1395⟩,⟨Z2159,(R Z5563 u103 103),Z2159,Z2159⟩,⟨Z2987,Z6538,Z2987,Z2987⟩⟩,⟨⟨Z883,(R Z4338 u103 103),(R Z7377 u108 108),Z883⟩,⟨(R u29 Z1504 29),(R Z5253 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),(R Z5672 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3169 64),(R Z6795 u4 4),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z6927,Z35⟩,⟨Z1143,Z4583,(R Z7653 u108 108),Z1143⟩,⟨(R Z1817 u103 103),(R (R Z5374 u84 84) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z5840,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3761,Z7091,(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),(R Z5074 u84 84),Z7840,(R u93 Z1292 93)⟩,⟨Z1984,Z5479,Z1984,Z1984⟩,⟨(R u127 Z2828 127),Z6242,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4184,Z7246,(R (R Z560 u76 76) u79 79)⟩,⟨Z1415,(R (R Z5194 u79 79) u84 84),Z1415,Z1415⟩,⟨Z2197,Z5593,Z2197,Z2197⟩,⟨(R u127 Z3026 127),Z6654,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z942,Z4399,Z7501,Z942⟩,⟨(R u93 Z1536 93),(R Z5278 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),Z5696,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3277 64),(R Z6813 u4 4),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,Z6974,(R u65 Z71 65)⟩,⟨Z1175,(R Z4623 u103 103),Z7679,Z1175⟩,⟨Z1845,(R (R Z5395 u84 84) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2612 113),(R Z5990 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3842,(R Z7121 u108 108),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1344,Z5095,Z1344,Z1344⟩,⟨(R u8 Z2039 8),(R Z5513 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u56 Z2859 56),Z6358,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4219 u79 79),Z7314,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1446,(R Z5213 u79 79),Z1446,Z1446⟩,⟨(R Z2240 u108 108),(R Z5617 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3054,(R Z6734 u4 4),Z3054,Z3054⟩⟩,⟨⟨Z993,Z4452,Z7519,Z993⟩,⟨(R Z1627 u16 16),(R Z5301 u79 79),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2397 45),Z5723,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3333,(R Z6833 u4 4),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,Z7011,(R u65 Z129 65)⟩,⟨Z1198,Z4663,(R Z7712 u108 108),Z1198⟩,⟨Z1871,Z5426,Z1871,Z1871⟩,⟨(R Z2678 u84 84),Z6066,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z441 65),Z3877,(R Z7155 u108 108),(R u65 Z441 65)⟩,⟨Z1368,Z5124,Z1368,Z1368⟩,⟨Z2083,Z5535,Z2083,Z2083⟩,⟨Z2965,Z6434,Z2965,Z2965⟩⟩,⟨⟨(R Z747 u16 16),(R Z4254 u84 84),Z7344,(R Z747 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5235 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2262 12),Z5644,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u64 Z3070 64),(R Z6759 u4 4),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4502,Z7553,(R u93 Z1076 93)⟩,⟨Z1712,(R Z5331 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2505 49),(R Z5766 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3439,(R Z6857 u4 4),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z6903,(R u65 Z22 65)⟩,⟨Z1127,Z4544,Z7625,Z1127⟩,⟨Z1786,(R Z5358 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2528 49),Z5814,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3724,Z7062,(R u8 Z258 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R Z5059 u79 79),(R Z7797 u108 108),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z1963,Z5459,Z1963,Z1963⟩,⟨Z2777,Z6154,Z2777,Z2777⟩⟩,⟨⟨(R Z509 u76 76),Z4156,Z7212,(R Z509 u76 76)⟩,⟨Z1402,(R Z5157 u103 103),Z1402,Z1402⟩,⟨Z2172,Z5570,Z2172,Z2172⟩,⟨Z2991,Z6554,Z2991,Z2991⟩⟩,⟨⟨Z906,Z4350,Z7383,Z906⟩,⟨(R u29 Z1508 29),(R Z5259 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5678,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z6799 u4 4) u108 108),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,Z6949,(R u1 Z43 1)⟩,⟨Z1147,(R Z4592 u103 103),(R Z7660 u108 108),Z1147⟩,⟨Z1821,(R Z5379 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z5854,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z298,Z3765,Z7096,Z298⟩,⟨Z1321,(R Z5078 u84 84),Z1321,Z1321⟩,⟨Z1998,(R Z5486 u103 103),Z1998,Z1998⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6250,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4199 u79 79),Z7267,(R Z564 u79 79)⟩,⟨(R u12 Z1421 12),(R (R Z5198 u79 79) u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2210,Z5599,Z2210,Z2210⟩,⟨(R u127 Z3032 127),(R Z6714 u4 4),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z959,Z4416,(R Z7505 u108 108),Z959⟩,⟨(R u29 Z1556 29),(R Z5283 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),Z5708,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 (R u56 Z3281 56) 64),(R Z6819 u4 4),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,Z6979,(R u1 Z101 1)⟩,⟨Z1180,(R Z4628 u103 103),Z7692,Z1180⟩,⟨Z1851,(R Z5401 u84 84),Z1851,Z1851⟩,⟨(R u113 Z2616 113),(R Z6006 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3852,Z7125,(R u8 Z357 8)⟩,⟨Z1348,Z5100,Z1348,Z1348⟩,⟨(R u56 Z2044 56),Z5519,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u49 Z2901 49),(R Z6374 u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4227 u79 79),(R Z7325 u108 108),(R Z692 u16 16)⟩,⟨(R Z1462 u76 76),(R Z5219 u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2247,Z5623,Z2247,Z2247⟩,⟨(R u64 Z3058 64),(R Z6740 u4 4),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z1000,Z4470,Z7531,Z1000⟩,⟨(R u80 Z1644 80),(R Z5313 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2435,(R Z5730 u103 103),Z2435,Z2435⟩,⟨Z3385,(R Z6839 u4 4),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3674,Z7022,(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1204 8),Z4675,Z7718,(R u8 Z1204 8)⟩,⟨(R u109 Z1917 109),Z5436,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),Z6082,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z3889,Z7174,Z459⟩,⟨Z1382,(R Z5130 u103 103),Z1382,Z1382⟩,⟨(R u109 Z2116 109),(R Z5543 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2970,Z6458,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4278 u84 84),Z7348,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1487 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z5654,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3080,(R Z6768 u4 4),Z3080,Z3080⟩⟩,⟨⟨(R u93 Z1088 93),Z4515,Z7568,(R u93 Z1088 93)⟩,⟨Z1735,(R Z5335 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z5776,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3455,(R (R Z6864 u4 4) u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,Z6909,(R u65 Z26 65)⟩,⟨Z1133,(R Z4558 u103 103),(R Z7636 u108 108),Z1133⟩,⟨Z1791,(R Z5364 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2549 113),(R Z5821 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3735,Z7082,Z267⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5063 u79 79),(R Z7801 u108 108),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1969,Z5467,Z1969,Z1969⟩,⟨(R Z2781 u120 120),Z6186,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u12 Z513 12),Z4163,Z7229,(R u12 Z513 12)⟩,⟨Z1407,(R Z5166 u103 103),Z1407,Z1407⟩,⟨(R Z2183 u108 108),Z5578,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2995,Z6586,Z2995,Z2995⟩⟩,⟨⟨Z927,Z4360,Z7489,Z927⟩,⟨(R u93 Z1528 93),(R Z5265 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),(R Z5684 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u127 Z3254 127),(R Z6804 u4 4),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,Z6953,(R u65 Z63 65)⟩,⟨Z1155,Z4599,(R Z7667 u108 108),Z1155⟩,⟨Z1829,(R Z5384 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2588 49),(R Z5954 u4 4),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3800,Z7109,(R u8 Z308 8)⟩,⟨Z1330,(R Z5082 u84 84),Z1330,Z1330⟩,⟨Z2002,Z5494,Z2002,Z2002⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z6267 u108 108),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4207 u79 79),Z7285,(R u12 Z581 12)⟩,⟨(R u12 Z1425 12),(R (R Z5202 u79 79) u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2229,Z5605,Z2229,Z2229⟩,⟨(R u127 Z3037 127),(R Z6720 u4 4),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z980,Z4434,Z7509,Z980⟩,⟨(R u93 Z1580 93),(R (R Z5289 u79 79) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2364 109),Z5712,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 (R Z3287 u63 63) 64),(R Z6823 u4 4),(R u64 (R Z3287 u63 63) 64),(R u64 (R Z3287 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R Z6985 u108 108),(R u65 Z115 65)⟩,⟨Z1187,(R Z4642 u103 103),Z7700,Z1187⟩,⟨Z1860,(R Z5409 u84 84),Z1860,Z1860⟩,⟨(R u56 Z2646 56),(R Z6022 u4 4),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R (R u8 (R Z375 u4 4) 8) u16 16),Z3857,(R Z7138 u108 108),(R (R u8 (R Z375 u4 4) 8) u16 16)⟩,⟨Z1354,(R Z5107 u103 103),Z1354,Z1354⟩,⟨(R u56 (R u8 Z2049 8) 56),(R Z5524 u103 103),(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R u113 Z2933 113),Z6402,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4232 u79 79),Z7335,(R u80 Z708 80)⟩,⟨(R u29 Z1468 29),(R Z5224 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2252 12),(R Z5629 u103 103),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3062,(R Z6748 u4 4),Z3062,Z3062⟩⟩,⟨⟨(R Z1014 u4 4),(R Z4483 u103 103),Z7540,(R Z1014 u4 4)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5320 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u64 Z2452 64),Z5745,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3395,(R Z6843 u4 4),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3682,Z7037,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1209 8),Z4687,Z7730,(R u8 Z1209 8)⟩,⟨Z1937,Z5441,Z1937,Z1937⟩,⟨(R u113 Z2720 113),Z6114,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4126 u84 84),(R Z7181 u108 108),(R u12 Z475 12)⟩,⟨Z1386,Z5138,Z1386,Z1386⟩,⟨Z2136,(R Z5551 u103 103),Z2136,Z2136⟩,⟨Z2976,Z6474,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4306 u84 84),Z7356,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1493 93),(R Z5244 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z5660,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z6772 u4 4) u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z1105,Z4520,Z7572,Z1105⟩,⟨Z1750,(R Z5341 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2513 113),(R Z5789 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,(R Z6871 u4 4),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3530,Z6920,(R u65 Z30 65)⟩,⟨Z1137,Z4564,Z7643,Z1137⟩,⟨(R Z1812 u103 103),(R Z5368 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),(R Z5829 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3756,Z7086,Z290⟩,⟨(R u29 Z1255 29),(R Z5067 u79 79),(R Z7821 u108 108),(R u29 Z1255 29)⟩,⟨Z1974,(R Z5473 u103 103),Z1974,Z1974⟩,⟨(R Z2786 u120 120),(R Z6206 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z531,Z4179,Z7238,Z531⟩,⟨Z1411,Z5176,Z1411,Z1411⟩,⟨Z2187,Z5588,Z2187,Z2187⟩,⟨Z2999,Z6614,Z2999,Z2999⟩⟩,⟨⟨(R Z933 u84 84),Z4379,Z7493,(R Z933 u84 84)⟩,⟨(R u93 Z1532 93),(R Z5271 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z5690,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z6809 u4 4),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z6957,(R u65 Z67 65)⟩,⟨Z1169,Z4614,Z7673,Z1169⟩,⟨Z1839,(R (R Z5390 u84 84) u103 103),Z1839,Z1839⟩,⟨(R u113 Z2602 113),(R Z5974 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z326,Z3827,Z7113,Z326⟩,⟨Z1337,Z5089,Z1337,Z1337⟩,⟨(R u8 Z2034 8),Z5506,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6282,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R Z4214 u79 79),Z7310,(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u12 Z1432 12),(R Z5208 u79 79),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2236 u108 108),Z5610,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3044 127),(R Z6726 u4 4),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z986 u84 84),Z4442,Z7514,(R Z986 u84 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5295 u79 79),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2384 45),Z5718,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3321,(R Z6829 u4 4),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R Z6994 u108 108),(R u65 Z125 65)⟩,⟨Z1193,Z4651,Z7706,Z1193⟩,⟨Z1867,Z5420,Z1867,Z1867⟩,⟨Z2668,Z6046,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z408 1),Z3868,Z7147,(R u1 Z408 1)⟩,⟨Z1358,Z5116,Z1358,Z1358⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5530,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2946,Z6418,Z2946,Z2946⟩⟩,⟨⟨Z715,(R Z4244 u79 79),Z7339,Z715⟩,⟨(R u29 Z1474 29),(R Z5229 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2257 12),Z5635,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3066,(R Z6753 u4 4),Z3066,Z3066⟩⟩,⟨⟨(R u29 Z1056 29),Z4490,Z7544,(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5325 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5761 u103 103),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3433,(R Z6850 u4 4),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3708,(R Z7046 u108 108),(R u65 Z227 65)⟩,⟨(R u8 Z1213 8),Z4702,(R Z7748 u108 108),(R u8 Z1213 8)⟩,⟨Z1946,Z5449,Z1946,Z1946⟩,⟨(R u56 Z2748 56),Z6130,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z495,Z4138,Z7203,Z495⟩,⟨Z1391,Z5142,Z1391,Z1391⟩,⟨Z2152,Z5557,Z2152,Z2152⟩,⟨Z2983,(R Z6506 u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4326,(R Z7370 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R Z5249 u79 79),Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z5666,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6776 u4 4),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z1114,Z4526,Z7580,Z1114⟩,⟨Z1756,(R Z5347 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R Z5794 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R Z6878 u4 4),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z6893,(R u65 Z19 65)⟩,⟨Z1122,Z4535,Z7606,Z1122⟩,⟨Z1763,(R Z5354 u84 84),Z1763,Z1763⟩,⟨(R u49 Z2524 49),Z5805,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3718,Z7059,Z247⟩,⟨(R u8 Z1218 8),Z4724,Z7771,(R u8 Z1218 8)⟩,⟨Z1956,(R Z5456 u103 103),Z1956,Z1956⟩,⟨Z2768,(R Z6142 u108 108),Z2768,Z2768⟩⟩,⟨⟨(R Z506 u76 76),Z4150,(R Z7208 u108 108),(R Z506 u76 76)⟩,⟨Z1396,Z5152,Z1396,Z1396⟩,⟨Z2161,(R Z5564 u103 103),Z2161,Z2161⟩,⟨Z2988,(R Z6542 u108 108),Z2988,Z2988⟩⟩,⟨⟨Z894,(R Z4340 u103 103),(R Z7378 u108 108),Z894⟩,⟨(R u29 Z1505 29),(R Z5255 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z5674,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R Z6796 u4 4),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3542,Z6946,(R u1 Z40 1)⟩,⟨Z1144,Z4584,Z7655,Z1144⟩,⟨Z1818,(R Z5375 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z5844,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3762,Z7092,(R Z295 u72 72)⟩,⟨(R u93 Z1293 93),(R Z5075 u84 84),Z7844,(R u93 Z1293 93)⟩,⟨Z1987,(R Z5482 u103 103),Z1987,Z1987⟩,⟨(R u127 Z2831 127),Z6245,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4190 u79 79) u84 84),Z7249,(R (R Z561 u76 76) u79 79)⟩,⟨(R u12 Z1416 12),(R (R Z5195 u79 79) u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2198,Z5595,Z2198,Z2198⟩,⟨Z3028,Z6678,Z3028,Z3028⟩⟩,⟨⟨Z943,Z4404,Z7502,Z943⟩,⟨Z1553,(R Z5279 u79 79),Z1553,Z1553⟩,⟨(R u109 Z2357 109),Z5699,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z6815 u4 4),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z6975 u108 108),Z88⟩,⟨Z1177,(R Z4624 u103 103),Z7680,Z1177⟩,⟨Z1847,(R Z5397 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R Z5994 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3847,Z7122,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1345,Z5096,Z1345,Z1345⟩,⟨(R u56 (R u8 Z2040 8) 56),Z5514,(R u56 (R u8 Z2040 8) 56),(R u56 (R u8 Z2040 8) 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6362,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4222 u79 79) u103 103),Z7315,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1452,(R Z5215 u79 79),Z1452,Z1452⟩,⟨Z2241,Z5619,Z2241,Z2241⟩,⟨Z3055,(R Z6735 u4 4),Z3055,Z3055⟩⟩,⟨⟨Z994,Z4459,Z7523,Z994⟩,⟨Z1637,(R Z5304 u79 79),Z1637,Z1637⟩,⟨(R u109 Z2409 109),(R Z5725 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3335,(R Z6834 u4 4),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,(R Z7016 u108 108),(R u65 Z130 65)⟩,⟨Z1199,Z4664,(R Z7713 u108 108),Z1199⟩,⟨(R u45 Z1873 45),Z5428,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2679 u84 84) u120 120),Z6070,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R Z7156 u108 108),(R u65 Z446 65)⟩,⟨Z1369,Z5125,Z1369,Z1369⟩,⟨(R u45 Z2084 45),Z5536,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2967,Z6442,Z2967,Z2967⟩⟩,⟨⟨(R Z748 u16 16),(R Z4262 u84 84),Z7345,(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5236 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2263,Z5645,Z2263,Z2263⟩,⟨(R u64 Z3071 64),(R Z6765 u4 4),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4503,Z7558,(R u93 Z1077 93)⟩,⟨Z1723,(R (R Z5332 u84 84) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z5768,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3451,(R Z6858 u4 4),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z6905,(R u65 Z23 65)⟩,⟨Z1128,Z4546,Z7633,Z1128⟩,⟨Z1787,(R Z5360 u84 84),Z1787,Z1787⟩,⟨(R u49 Z2530 49),(R Z5817 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3726,Z7063,(R u8 Z261 8)⟩,⟨Z1229,(R Z5060 u79 79),(R Z7798 u108 108),Z1229⟩,⟨Z1966,Z5461,Z1966,Z1966⟩,⟨Z2778,Z6170,Z2778,Z2778⟩⟩,⟨⟨Z510,(R Z4158 u103 103),Z7215,Z510⟩,⟨Z1403,Z5159,Z1403,Z1403⟩,⟨Z2179,Z5572,Z2179,Z2179⟩,⟨Z2992,(R Z6574 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z907,Z4352,Z7384,Z907⟩,⟨(R u29 Z1509 29),(R (R Z5260 u79 79) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,(R Z5680 u103 103),Z2329,Z2329⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z6800 u4 4),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,Z6950,(R u1 Z44 1)⟩,⟨Z1148,Z4594,Z7661,Z1148⟩,⟨Z1823,(R Z5380 u84 84),Z1823,Z1823⟩,⟨(R u49 Z2578 49),Z5855,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3773,Z7099,(R Z299 u72 72)⟩,⟨Z1322,(R Z5079 u84 84),Z1322,Z1322⟩,⟨Z1999,Z5488,Z1999,Z1999⟩,⟨(R u56 Z2846 56),Z6254,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4202 u79 79),(R Z7273 u108 108),(R u12 Z568 12)⟩,⟨Z1422,(R (R Z5199 u79 79) u84 84),Z1422,Z1422⟩,⟨Z2211,(R Z5600 u103 103),Z2211,Z2211⟩,⟨Z3033,(R Z6715 u4 4),Z3033,Z3033⟩⟩,⟨⟨Z960,Z4422,Z7506,Z960⟩,⟨(R u29 Z1564 29),(R (R Z5285 u79 79) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),(R Z5709 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R u56 Z3282 56) 64),(R Z6820 u4 4),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,Z6980,(R u1 Z102 1)⟩,⟨Z1181,(R Z4631 u103 103),Z7694,Z1181⟩,⟨Z1854,(R Z5403 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2617 113),(R Z6010 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3854,Z7126,(R u8 Z363 8)⟩,⟨Z1349,Z5102,Z1349,Z1349⟩,⟨(R u8 Z2045 8),Z5521,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2921 113),Z6378,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4228 u79 79),Z7332,(R Z693 u16 16)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5220 u79 79),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2248,(R Z5625 u103 103),Z2248,Z2248⟩,⟨(R u64 Z3059 64),(R (R Z6741 u4 4) u108 108),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1002,Z4471,(R Z7532 u108 108),Z1002⟩,⟨(R u80 Z1646 80),(R Z5316 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u64 Z2441 64),Z5740,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3392,(R Z6840 u4 4),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3675,Z7024,(R (R Z190 u72 72) u84 84)⟩,⟨(R u56 Z1205 56),Z4683,Z7720,(R u56 Z1205 56)⟩,⟨(R Z1920 u103 103),Z5437,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),Z6102,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3935,Z7176,(R u12 Z460 12)⟩,⟨Z1383,Z5132,Z1383,Z1383⟩,⟨(R u109 Z2121 109),Z5544,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2972,Z6462,Z2972,Z2972⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4282 u84 84) u103 103),Z7349,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1489 93),(R Z5240 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),(R Z5655 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3082,(R Z6769 u4 4),Z3082,Z3082⟩⟩,⟨⟨Z1091,Z4516,Z7569,Z1091⟩,⟨Z1736,(R Z5337 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z5777,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,(R (R Z6866 u4 4) u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R Z6910 u108 108),(R u65 Z27 65)⟩,⟨Z1134,(R Z4559 u103 103),Z7637,Z1134⟩,⟨Z1799,(R (R Z5365 u84 84) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R Z5823 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z281,Z3737,Z7083,Z281⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5064 u79 79),Z7810,(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1971,Z5468,Z1971,Z1971⟩,⟨(R Z2782 u120 120),Z6190,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u12 Z518 12),Z4166,(R Z7231 u108 108),(R u12 Z518 12)⟩,⟨Z1408,(R Z5169 u103 103),Z1408,Z1408⟩,⟨(R Z2184 u108 108),Z5579,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2996,(R Z6601 u108 108),Z2996,Z2996⟩⟩,⟨⟨(R Z930 u84 84),Z4362,Z7490,(R Z930 u84 84)⟩,⟨(R u93 Z1529 93),(R Z5266 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),(R Z5685 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6806 u4 4),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,Z6954,(R u65 Z64 65)⟩,⟨Z1158,Z4603,(R Z7668 u108 108),Z1158⟩,⟨Z1830,(R Z5385 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2589 49),(R Z5958 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3813,Z7110,(R u8 Z309 8)⟩,⟨Z1331,(R Z5085 u84 84),Z1331,Z1331⟩,⟨Z2030,Z5496,Z2030,Z2030⟩,⟨(R u56 Z2850 56),Z6270,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4208 u79 79),Z7307,(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u12 Z1427 12),(R (R Z5203 u79 79) u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2230,Z5606,Z2230,Z2230⟩,⟨(R u127 Z3038 127),(R Z6723 u4 4),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4438 u103 103),Z7510,(R Z983 u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z5290 u79 79) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2365 109),Z5714,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,(R Z6824 u4 4),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z6986,(R u65 Z116 65)⟩,⟨Z1190,(R Z4643 u103 103),Z7702,Z1190⟩,⟨Z1863,(R Z5410 u84 84),Z1863,Z1863⟩,⟨(R u56 Z2647 56),Z6030,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3860,Z7143,(R (R u8 Z377 8) u16 16)⟩,⟨Z1355,Z5109,Z1355,Z1355⟩,⟨(R u56 (R u8 Z2050 8) 56),Z5526,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨(R u113 Z2934 113),Z6406,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4235 u79 79),(R Z7336 u108 108),(R u80 Z709 80)⟩,⟨(R u29 Z1469 29),(R Z5226 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2253,(R Z5630 u103 103),Z2253,Z2253⟩,⟨(R u64 Z3063 64),(R Z6750 u4 4),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z1015 u4 4),(R Z4484 u103 103),Z7541,(R Z1015 u4 4)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5321 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2457 u16 16),Z5750,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3397,(R Z6845 u4 4),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3684,Z7039,(R u1 Z195 1)⟩,⟨(R u56 Z1210 56),Z4688,(R Z7734 u108 108),(R u56 Z1210 56)⟩,⟨Z1940,Z5443,Z1940,Z1940⟩,⟨(R u113 Z2726 113),Z6118,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z478,Z4130,Z7182,Z478⟩,⟨Z1388,Z5139,Z1388,Z1388⟩,⟨Z2144,Z5552,Z2144,Z2144⟩,⟨Z2978,Z6478,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4314,Z7357,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5245 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),Z5661,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3100 u128 128),(R Z6773 u4 4),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1107,(R Z4522 u103 103),Z7573,Z1107⟩,⟨Z1752,(R Z5342 u84 84),Z1752,Z1752⟩,⟨(R u113 Z2514 113),(R Z5790 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,(R Z6872 u4 4),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3531,Z6921,(R u65 Z31 65)⟩,⟨Z1139,Z4568,Z7644,Z1139⟩,⟨(R Z1813 u103 103),(R Z5370 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2554 113),(R Z5830 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z291,Z3758,Z7087,Z291⟩,⟨(R u93 Z1281 93),(R Z5070 u79 79),(R Z7825 u108 108),(R u93 Z1281 93)⟩,⟨Z1975,Z5475,Z1975,Z1975⟩,⟨Z2787,Z6210,Z2787,Z2787⟩⟩,⟨⟨Z554,Z4180,Z7239,Z554⟩,⟨Z1412,Z5180,Z1412,Z1412⟩,⟨(R Z2188 u108 108),Z5589,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3009,(R Z6630 u108 108),Z3009,Z3009⟩⟩,⟨⟨Z934,Z4388,(R Z7494 u108 108),Z934⟩,⟨(R u93 Z1533 93),(R Z5274 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z5691,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6810 u4 4),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z6959,(R u65 Z68 65)⟩,⟨Z1171,Z4615,Z7674,Z1171⟩,⟨(R Z1840 u4 4),(R (R Z5391 u84 84) u103 103),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2603 113),(R Z5978 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3829,Z7114,(R (R Z347 u72 72) u79 79)⟩,⟨Z1341,Z5090,Z1341,Z1341⟩,⟨(R u56 Z2036 56),Z5509,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6286,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R Z4215 u79 79),Z7311,(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u12 Z1433 12),(R Z5209 u79 79),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R Z2237 u108 108),Z5612,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3049,(R Z6728 u4 4),Z3049,Z3049⟩⟩,⟨⟨Z988,Z4444,(R Z7515 u108 108),Z988⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5296 u79 79),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2386 45),Z5719,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,(R Z6830 u4 4),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z7003,(R u65 Z126 65)⟩,⟨Z1195,Z4652,Z7707,Z1195⟩,⟨(R Z1868 u108 108),Z5422,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2675 u120 120),Z6050,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z3874,Z7150,(R u1 Z421 1)⟩,⟨Z1359,Z5117,Z1359,Z1359⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5532,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2958,(R Z6422 u108 108),Z2958,Z2958⟩⟩,⟨⟨Z722,(R Z4246 u79 79),Z7340,Z722⟩,⟨(R u29 Z1476 29),(R Z5230 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2258 12),Z5636,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3067,(R Z6755 u4 4),Z3067,Z3067⟩⟩,⟨⟨(R u29 Z1057 29),Z4491,(R Z7546 u108 108),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5328 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),(R Z5762 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3434,(R Z6851 u4 4),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3710,Z7054,(R u65 Z232 65)⟩,⟨(R u56 Z1214 56),Z4703,(R Z7749 u108 108),(R u56 Z1214 56)⟩,⟨Z1948,Z5451,Z1948,Z1948⟩,⟨(R u56 Z2749 56),Z6134,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z502,Z4142,Z7204,Z502⟩,⟨Z1392,Z5145,Z1392,Z1392⟩,⟨Z2156,(R Z5559 u103 103),Z2156,Z2156⟩,⟨Z2984,Z6510,Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4330,Z7371,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5250 u79 79) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z5667,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6777 u4 4),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z1116,Z4527,(R Z7581 u108 108),Z1116⟩,⟨Z1759,(R Z5349 u84 84),Z1759,Z1759⟩,⟨(R u113 Z2518 113),Z5796,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,Z6885,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z6894 u108 108),(R u65 Z20 65)⟩,⟨Z1124,Z4542,(R Z7612 u108 108),Z1124⟩,⟨Z1765,(R (R Z5355 u84 84) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z5808,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3719,Z7060,(R u8 Z249 8)⟩,⟨(R u56 Z1219 56),(R (R Z5057 u79 79) u84 84),Z7774,(R u56 Z1219 56)⟩,⟨Z1957,Z5457,Z1957,Z1957⟩,⟨Z2769,Z6146,Z2769,Z2769⟩⟩,⟨⟨(R Z507 u76 76),Z4152,Z7209,(R Z507 u76 76)⟩,⟨Z1400,Z5154,Z1400,Z1400⟩,⟨Z2170,Z5567,Z2170,Z2170⟩,⟨Z2989,Z6546,Z2989,Z2989⟩⟩,⟨⟨Z895,Z4342,(R Z7379 u108 108),Z895⟩,⟨(R u29 Z1506 29),(R Z5256 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z5675,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3202,(R Z6797 u4 4),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3543,Z6947,(R u1 Z41 1)⟩,⟨Z1145,(R Z4590 u103 103),Z7657,Z1145⟩,⟨Z1819,(R Z5376 u84 84),Z1819,Z1819⟩,⟨Z2574,Z5845,Z2574,Z2574⟩⟩,⟨⟨(R Z296 u72 72),Z3763,Z7093,(R Z296 u72 72)⟩,⟨Z1304,(R Z5076 u84 84),Z7846,Z1304⟩,⟨Z1990,(R Z5483 u103 103),Z1990,Z1990⟩,⟨(R (R Z2836 u103 103) u120 120),Z6246,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4194 u79 79),Z7251,(R Z562 u76 76)⟩,⟨Z1418,(R (R Z5196 u79 79) u84 84),Z1418,Z1418⟩,⟨Z2199,Z5596,Z2199,Z2199⟩,⟨(R u127 Z3030 127),Z6682,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z944,Z4410,Z7503,Z944⟩,⟨(R u29 Z1554 29),(R Z5280 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),Z5700,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R u56 Z3279 56) 64),(R Z6816 u4 4),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,Z6976,(R u1 Z99 1)⟩,⟨Z1178,(R Z4626 u103 103),Z7689,Z1178⟩,⟨Z1848,(R Z5398 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2614 113),(R Z5998 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3848,Z7123,(R (R Z352 u79 79) u103 103)⟩,⟨Z1346,Z5097,Z1346,Z1346⟩,⟨(R u56 Z2042 56),Z5515,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2863 56),Z6366,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4223 u79 79) u103 103),Z7320,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5216 u79 79),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2243,Z5620,Z2243,Z2243⟩,⟨Z3056,(R Z6736 u4 4),Z3056,Z3056⟩⟩,⟨⟨Z996,Z4462,(R Z7524 u108 108),Z996⟩,⟨(R u80 Z1638 80),(R Z5305 u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z5726 u103 103),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3337,(R Z6835 u4 4),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,Z3671,(R Z7017 u108 108),Z139⟩,⟨Z1200,Z4666,(R Z7715 u108 108),Z1200⟩,⟨(R u109 Z1905 109),Z5432,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z6074 u108 108),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,Z7160,(R u65 Z452 65)⟩,⟨Z1380,Z5128,Z1380,Z1380⟩,⟨(R u109 Z2110 109),Z5539,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2968,Z6450,Z2968,Z2968⟩⟩,⟨⟨Z750,(R Z4270 u84 84),(R Z7346 u108 108),Z750⟩,⟨(R u93 Z1485 93),(R Z5237 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z5650,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3072,(R Z6766 u4 4),Z3072,Z3072⟩⟩,⟨⟨(R u93 Z1082 93),Z4506,Z7559,(R u93 Z1082 93)⟩,⟨Z1733,(R Z5333 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2507 113),Z5769,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3452,(R Z6859 u4 4),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z6906,(R u65 Z24 65)⟩,⟨Z1131,Z4547,Z7634,Z1131⟩,⟨Z1788,(R Z5361 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2531 49),(R Z5818 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3729,Z7065,(R u8 Z262 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5061 u79 79),(R Z7799 u108 108),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1967,Z5462,Z1967,Z1967⟩,⟨Z2779,Z6178,Z2779,Z2779⟩⟩,⟨⟨(R Z511 u76 76),(R Z4159 u103 103),Z7216,(R Z511 u76 76)⟩,⟨Z1404,Z5162,Z1404,Z1404⟩,⟨Z2180,Z5574,Z2180,Z2180⟩,⟨Z2993,Z6578,Z2993,Z2993⟩⟩,⟨⟨Z908,Z4358,Z7385,Z908⟩,⟨(R u29 Z1510 29),(R Z5261 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),(R Z5681 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z6801 u4 4),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,Z6951,(R u1 Z45 1)⟩,⟨Z1149,Z4595,Z7662,Z1149⟩,⟨Z1824,(R (R Z5382 u84 84) u103 103),Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z5860,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3793,Z7107,Z300⟩,⟨Z1327,(R (R Z5080 u84 84) u103 103),Z1327,Z1327⟩,⟨Z2000,Z5489,Z2000,Z2000⟩,⟨(R u56 Z2847 56),Z6258,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4204 u79 79),(R Z7275 u108 108),(R u12 Z569 12)⟩,⟨(R u12 Z1423 12),(R (R (R Z5200 u79 79) u84 84) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2212,Z5601,Z2212,Z2212⟩,⟨Z3034,(R Z6718 u4 4),Z3034,Z3034⟩⟩,⟨⟨Z962,Z4426,Z7507,Z962⟩,⟨(R u29 Z1565 29),(R (R Z5286 u79 79) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z5710,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3283 64),(R Z6821 u4 4),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,Z6982,(R u1 Z103 1)⟩,⟨Z1183,(R Z4639 u103 103),(R Z7698 u108 108),Z1183⟩,⟨Z1856,(R Z5405 u84 84),Z1856,Z1856⟩,⟨Z2628,(R Z6014 u4 4),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z369 8),Z3855,Z7129,(R u8 Z369 8)⟩,⟨Z1350,Z5103,Z1350,Z1350⟩,⟨(R u56 (R u8 Z2046 8) 56),Z5522,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨(R u113 Z2927 113),Z6382,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4230 u79 79),Z7333,(R Z694 u16 16)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5222 u79 79),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u12 Z2249 12),(R Z5626 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3060,(R Z6742 u4 4),Z3060,Z3060⟩⟩,⟨⟨Z1004,Z4478,Z7533,Z1004⟩,⟨(R u80 Z1649 80),(R Z5317 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u64 Z2447 64),Z5741,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3393,(R (R Z6841 u4 4) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3679,Z7028,(R (R Z191 u76 76) u84 84)⟩,⟨(R u8 Z1207 8),Z4684,Z7721,(R u8 Z1207 8)⟩,⟨Z1924,Z5438,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z6106,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4122 u79 79),Z7177,(R u12 Z471 12)⟩,⟨Z1384,Z5135,Z1384,Z1384⟩,⟨(R u109 Z2122 109),Z5548,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2973,(R Z6466 u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4296 u84 84),Z7351,(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1490 93),(R Z5241 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z5656,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3087,(R Z6770 u4 4),Z3087,Z3087⟩⟩,⟨⟨Z1095,Z4518,Z7570,Z1095⟩,⟨Z1737,(R Z5338 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z5780,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3458,(R (R Z6867 u4 4) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,Z6912,(R u65 Z28 65)⟩,⟨Z1135,(R Z4560 u103 103),Z7638,Z1135⟩,⟨Z1800,(R Z5366 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R Z5825 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z282,Z3738,Z7084,Z282⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z5065 u79 79) u103 103),(R Z7818 u108 108),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1972,Z5470,Z1972,Z1972⟩,⟨(R Z2783 u120 120),Z6194,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z519 12),Z4167,Z7232,(R u12 Z519 12)⟩,⟨Z1409,(R Z5170 u103 103),Z1409,Z1409⟩,⟨(R Z2185 u108 108),Z5584,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,(R Z6603 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z931 u84 84),Z4370,Z7491,(R Z931 u84 84)⟩,⟨(R u93 Z1530 93),(R Z5268 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),Z5687,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6807 u4 4),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,Z6955,(R u65 Z65 65)⟩,⟨Z1160,Z4604,(R Z7670 u108 108),Z1160⟩,⟨Z1832,(R Z5387 u84 84),Z1832,Z1832⟩,⟨(R u49 Z2590 49),(R Z5962 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3823,(R Z7111 u108 108),(R u8 Z310 8)⟩,⟨Z1335,(R Z5086 u84 84),Z1335,Z1335⟩,⟨Z2032,Z5500,Z2032,Z2032⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6274,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4210 u79 79),Z7308,(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u12 Z1429 12),(R (R Z5205 u79 79) u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2232,Z5608,Z2232,Z2232⟩,⟨(R u127 Z3042 127),(R (R Z6724 u4 4) u108 108),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4439 u103 103),Z7512,(R Z984 u84 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5292 u79 79),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2382,Z5715,Z2382,Z2382⟩,⟨Z3319,(R Z6825 u4 4),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z6987,(R u65 Z117 65)⟩,⟨Z1191,(R Z4644 u103 103),Z7703,Z1191⟩,⟨(R Z1865 u108 108),(R Z5415 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2652,Z6034,Z2652,Z2652⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z3861,(R Z7145 u108 108),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨Z1356,Z5112,Z1356,Z1356⟩,⟨Z2067,Z5527,Z2067,Z2067⟩,⟨(R u113 Z2939 113),Z6410,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4242 u79 79),Z7337,(R u80 Z712 80)⟩,⟨(R u29 Z1470 29),(R (R Z5227 u79 79) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2254,Z5632,Z2254,Z2254⟩,⟨(R u64 Z3064 64),(R Z6751 u4 4),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z1042,Z4486,Z7542,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5322 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2470 80),Z5758,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3399,(R Z6848 u4 4),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3688,Z7042,(R u65 Z221 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z4698,(R Z7741 u108 108),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1943,Z5444,Z1943,Z1943⟩,⟨(R Z2731 u125 125),Z6122,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z491,Z4132,Z7183,Z491⟩,⟨Z1389,(R Z5140 u103 103),Z1389,Z1389⟩,⟨Z2150,Z5553,Z2150,Z2150⟩,⟨Z2979,Z6482,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4316,Z7362,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5247 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z5663,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6774 u4 4),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z1108,(R Z4523 u103 103),Z7575,Z1108⟩,⟨Z1753,(R Z5343 u84 84),Z1753,Z1753⟩,⟨(R u113 Z2515 113),(R Z5791 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,(R Z6875 u4 4),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3533,(R Z6925 u108 108),(R u65 Z32 65)⟩,⟨Z1140,Z4579,(R Z7645 u108 108),Z1140⟩,⟨(R Z1814 u103 103),(R Z5371 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),(R Z5835 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3759,(R Z7088 u108 108),Z292⟩,⟨(R u93 Z1286 93),(R Z5071 u79 79),(R Z7830 u108 108),(R u93 Z1286 93)⟩,⟨Z1976,Z5476,Z1976,Z1976⟩,⟨(R u56 Z2791 56),Z6214,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z558,Z4182,(R Z7241 u108 108),Z558⟩,⟨Z1413,Z5181,Z1413,Z1413⟩,⟨Z2189,(R Z5590 u103 103),Z2189,Z2189⟩,⟨(R Z3020 u63 63),(R Z6634 u108 108),(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨Z936,(R Z4390 u103 103),Z7495,Z936⟩,⟨(R u93 Z1534 93),(R Z5275 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z5693,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R u56 Z3275 56) 64),(R (R Z6811 u4 4) u108 108),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z6971,(R u65 Z69 65)⟩,⟨Z1172,Z4616,Z7675,Z1172⟩,⟨(R Z1843 u4 4),(R (R Z5392 u84 84) u103 103),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2604 113),(R Z5982 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3830,Z7116,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1342,Z5091,Z1342,Z1342⟩,⟨(R u8 Z2037 8),Z5510,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6350,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4216 u79 79),Z7312,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,(R Z5211 u79 79),Z1440,Z1440⟩,⟨(R Z2238 u108 108),Z5614,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3052,(R Z6731 u4 4),Z3052,Z3052⟩⟩,⟨⟨Z990,Z4446,Z7516,Z990⟩,⟨Z1606,(R Z5298 u79 79),Z1606,Z1606⟩,⟨(R u45 Z2393 45),Z5720,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3326,(R Z6831 u4 4),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R Z7009 u108 108),(R u65 Z127 65)⟩,⟨Z1196,Z4655,Z7708,Z1196⟩,⟨(R Z1869 u108 108),(R Z5423 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6054,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R Z7152 u108 108),(R u65 Z434 65)⟩,⟨Z1360,Z5120,Z1360,Z1360⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5533,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2959,Z6426,Z2959,Z2959⟩⟩,⟨⟨(R Z745 u16 16),(R Z4247 u79 79),Z7341,(R Z745 u16 16)⟩,⟨(R u29 Z1477 29),(R Z5232 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2260 12),Z5640,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3068,(R Z6756 u4 4),Z3068,Z3068⟩⟩,⟨⟨Z1065,Z4492,(R Z7547 u108 108),Z1065⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5329 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),(R Z5763 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3436,(R Z6853 u4 4),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3712,Z7055,(R u65 Z233 65)⟩,⟨(R u8 Z1215 8),Z4704,(R Z7751 u108 108),(R u8 Z1215 8)⟩,⟨Z1951,Z5452,Z1951,Z1951⟩,⟨(R u56 Z2750 56),Z6137,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z503,Z4143,Z7205,Z503⟩,⟨Z1393,(R Z5149 u103 103),Z1393,Z1393⟩,⟨Z2157,(R Z5560 u103 103),Z2157,Z2157⟩,⟨Z2985,Z6514,Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4334,Z7372,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5251 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z5669,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6793 u4 4),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1118,Z4530,Z7582,Z1118⟩,⟨Z1760,(R Z5350 u84 84),Z1760,Z1760⟩,⟨(R u113 Z2519 113),Z5797,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,Z6887,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z6901,(R u65 Z21 65)⟩,⟨Z1125,Z4543,Z7618,Z1125⟩,⟨Z1770,(R Z5356 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z5809,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z255,Z3721,(R Z7061 u108 108),Z255⟩,⟨(R u56 (R u8 Z1220 8) 56),(R Z5058 u79 79),Z7789,(R u56 (R u8 Z1220 8) 56)⟩,⟨Z1962,Z5458,Z1962,Z1962⟩,⟨Z2770,Z6150,Z2770,Z2770⟩⟩,⟨⟨(R Z508 u76 76),Z4155,Z7210,(R Z508 u76 76)⟩,⟨Z1401,Z5155,Z1401,Z1401⟩,⟨Z2171,Z5569,Z2171,Z2171⟩,⟨Z2990,Z6550,Z2990,Z2990⟩⟩,⟨⟨Z905,Z4347,(R Z7380 u108 108),Z905⟩,⟨(R u29 Z1507 29),(R Z5258 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z5677,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z6798 u4 4),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,Z6948,(R u1 Z42 1)⟩,⟨Z1146,(R Z4591 u103 103),Z7658,Z1146⟩,⟨Z1820,(R Z5377 u84 84),Z1820,Z1820⟩,⟨Z2575,Z5850,Z2575,Z2575⟩⟩,⟨⟨(R Z297 u72 72),Z3764,Z7095,(R Z297 u72 72)⟩,⟨Z1307,(R Z5077 u84 84),Z1307,Z1307⟩,⟨Z1996,(R Z5485 u103 103),Z1996,Z1996⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6247,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4196 u79 79),Z7266,(R (R Z563 u76 76) u79 79)⟩,⟨(R u12 Z1419 12),(R (R Z5197 u79 79) u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2209,Z5598,Z2209,Z2209⟩,⟨(R u127 Z3031 127),(R Z6713 u4 4),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z958,Z4411,Z7504,Z958⟩,⟨(R u29 Z1555 29),(R Z5282 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),Z5705,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3280 64),(R Z6818 u4 4),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,Z6977,(R u1 Z100 1)⟩,⟨Z1179,(R Z4627 u103 103),(R Z7690 u108 108),Z1179⟩,⟨Z1850,(R Z5400 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2615 113),(R (R Z6002 u4 4) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3850,Z7124,(R u8 Z356 8)⟩,⟨Z1347,Z5099,Z1347,Z1347⟩,⟨(R u8 Z2043 8),Z5518,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u49 Z2895 49),Z6370,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z671,(R Z4226 u79 79),Z7321,Z671⟩,⟨(R Z1461 u84 84),(R Z5217 u79 79),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u12 Z2246 12),Z5622,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u64 Z3057 64),(R Z6737 u4 4),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z998,Z4469,Z7526,Z998⟩,⟨(R u80 Z1640 80),(R Z5310 u79 79),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z5729 u103 103),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3339,(R Z6836 u4 4),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3672,(R Z7019 u108 108),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1201,Z4667,(R Z7716 u108 108),Z1201⟩,⟨(R u109 Z1906 109),Z5433,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,Z6078,Z2681,Z2681⟩⟩,⟨⟨Z455,Z3881,Z7165,Z455⟩,⟨Z1381,Z5129,Z1381,Z1381⟩,⟨(R u109 Z2115 109),Z5540,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2969,Z6454,Z2969,Z2969⟩⟩,⟨⟨(R u80 Z819 80),(R Z4274 u84 84),Z7347,(R u80 Z819 80)⟩,⟨(R u93 Z1486 93),(R Z5238 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z5653,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3076,(R Z6767 u4 4),Z3076,Z3076⟩⟩,⟨⟨(R u93 Z1083 93),Z4507,Z7567,(R u93 Z1083 93)⟩,⟨Z1734,(R Z5334 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z5772,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,(R (R Z6863 u4 4) u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,Z6907,(R u65 Z25 65)⟩,⟨Z1132,Z4556,Z7635,Z1132⟩,⟨Z1789,(R Z5363 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R Z5820 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3733,Z7066,(R u8 Z263 8)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5062 u79 79),(R Z7800 u108 108),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1968,Z5466,Z1968,Z1968⟩,⟨Z2780,Z6182,Z2780,Z2780⟩⟩,⟨⟨Z512,Z4162,Z7227,Z512⟩,⟨Z1406,Z5163,Z1406,Z1406⟩,⟨Z2182,Z5575,Z2182,Z2182⟩,⟨Z2994,Z6582,Z2994,Z2994⟩⟩,⟨⟨Z926,Z4359,Z7390,Z926⟩,⟨(R u93 Z1527 93),(R Z5262 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),(R Z5682 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3209 u125 125),(R Z6803 u4 4),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R Z6952 u108 108),(R u65 Z62 65)⟩,⟨Z1154,Z4597,Z7664,Z1154⟩,⟨Z1826,(R Z5383 u84 84),Z1826,Z1826⟩,⟨(R u49 Z2587 49),Z5866,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3794,Z7108,(R u8 Z303 8)⟩,⟨Z1328,(R Z5081 u84 84),Z1328,Z1328⟩,⟨Z2001,Z5491,Z2001,Z2001⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6266 u108 108),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4206 u79 79),Z7278,(R u12 Z575 12)⟩,⟨Z1424,(R (R Z5201 u79 79) u84 84),Z1424,Z1424⟩,⟨Z2215,Z5603,Z2215,Z2215⟩,⟨Z3035,(R Z6719 u4 4),Z3035,Z3035⟩⟩,⟨⟨Z979,Z4430,Z7508,Z979⟩,⟨(R u29 Z1567 29),(R (R Z5287 u79 79) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z5711,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (R Z6822 u4 4) u108 108),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z6984,(R u1 Z104 1)⟩,⟨Z1184,(R Z4640 u103 103),Z7699,Z1184⟩,⟨Z1857,(R Z5406 u84 84),Z1857,Z1857⟩,⟨(R u56 Z2645 56),(R Z6018 u4 4),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z3856,Z7137,(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨Z1353,Z5106,Z1353,Z1353⟩,⟨(R u56 Z2047 56),Z5523,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2928 113),Z6386,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4231 u79 79),Z7334,(R Z695 u16 16)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5223 u79 79),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u12 Z2251 12),(R Z5627 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3061,(R Z6745 u4 4),Z3061,Z3061⟩⟩,⟨⟨Z1007,(R Z4482 u103 103),(R Z7539 u108 108),Z1007⟩,⟨(R Z1654 u128 128),(R Z5318 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 Z2449 64),Z5744,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3394,(R Z6842 u4 4),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3680,Z7029,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u56 Z1208 56),Z4686,Z7725,(R u56 Z1208 56)⟩,⟨Z1936,Z5440,Z1936,Z1936⟩,⟨(R u113 Z2719 113),Z6107,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4123 u79 79),Z7178,(R u12 Z472 12)⟩,⟨Z1385,Z5136,Z1385,Z1385⟩,⟨Z2133,Z5549,Z2133,Z2133⟩,⟨Z2975,Z6470,Z2975,Z2975⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4302 u84 84),(R Z7355 u108 108),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1491 93),(R Z5242 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),Z5657,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3093,(R Z6771 u4 4),Z3093,Z3093⟩⟩,⟨⟨Z1101,Z4519,(R Z7571 u108 108),Z1101⟩,⟨Z1749,(R Z5340 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2512 113),Z5786,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,(R Z6869 u4 4),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3528,Z6918,(R u65 Z29 65)⟩,⟨Z1136,Z4563,Z7640,Z1136⟩,⟨Z1811,(R Z5367 u84 84),Z1811,Z1811⟩,⟨(R u113 Z2552 113),(R Z5826 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3741,Z7085,Z283⟩,⟨Z1254,(R Z5066 u79 79),(R Z7820 u108 108),Z1254⟩,⟨Z1973,Z5471,Z1973,Z1973⟩,⟨(R Z2784 u120 120),Z6198,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u12 Z522 12),Z4171,Z7233,(R u12 Z522 12)⟩,⟨Z1410,Z5175,Z1410,Z1410⟩,⟨(R Z2186 u108 108),Z5587,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2998,Z6610,Z2998,Z2998⟩⟩,⟨⟨(R Z932 u84 84),Z4378,Z7492,(R Z932 u84 84)⟩,⟨(R u93 Z1531 93),(R Z5270 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z5688,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z6808 u4 4),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,Z6956,(R u65 Z66 65)⟩,⟨Z1167,Z4611,(R Z7671 u108 108),Z1167⟩,⟨Z1835,(R Z5388 u84 84),Z1835,Z1835⟩,⟨(R u49 Z2591 49),(R Z5966 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z320,Z3826,Z7112,Z320⟩,⟨Z1336,Z5088,Z1336,Z1336⟩,⟨(R u56 Z2033 56),Z5501,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2852 56),Z6278,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4211 u79 79),Z7309,(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1430 12),(R (R Z5206 u79 79) u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2235,(R Z5609 u103 103),Z2235,Z2235⟩,⟨(R u127 Z3043 127),(R Z6725 u4 4),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4440 u103 103),Z7513,(R Z985 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5293 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),(R Z5717 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,(R Z6826 u4 4),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z6989,(R u65 Z118 65)⟩,⟨Z1192,Z4650,(R Z7705 u108 108),Z1192⟩,⟨(R Z1866 u108 108),Z5419,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2662,Z6038,Z2662,Z2662⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u16 16),Z3866,Z7146,(R (R u8 (R Z379 u4 4) 8) u16 16)⟩,⟨Z1357,Z5113,Z1357,Z1357⟩,⟨(R (R Z2077 u103 103) u120 120),Z5529,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2942 u125 125),Z6414,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z714,(R Z4243 u79 79),Z7338,Z714⟩,⟨(R u29 Z1473 29),(R Z5228 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2255 12),Z5633,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u64 Z3065 64),(R Z6752 u4 4),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4487,Z7543,(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5324 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2476 80),Z5759,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3432,(R (R Z6849 u4 4) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3707,Z7045,(R u65 Z226 65)⟩,⟨Z1212,Z4699,Z7743,Z1212⟩,⟨Z1945,Z5448,Z1945,Z1945⟩,⟨Z2734,Z6126,Z2734,Z2734⟩⟩,⟨⟨Z492,Z4134,Z7202,Z492⟩,⟨Z1390,Z5141,Z1390,Z1390⟩,⟨Z2151,Z5556,Z2151,Z2151⟩,⟨Z2982,Z6486,Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4318,(R Z7363 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5248 u79 79),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2314 109),(R Z5664 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3102 u108 108),(R Z6775 u4 4),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z1111,(R Z4524 u103 103),Z7579,Z1111⟩,⟨Z1755,(R Z5345 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z5793 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R Z6876 u4 4),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3536,Z6926,(R u65 Z34 65)⟩,⟨Z1142,Z4580,Z7647,Z1142⟩,⟨Z1815,(R Z5373 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z5838,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,Z3760,Z7089,Z293⟩,⟨(R u93 Z1287 93),(R Z5073 u84 84),Z7835,(R u93 Z1287 93)⟩,⟨Z1983,Z5478,Z1983,Z1983⟩,⟨(R u56 Z2797 56),Z6238,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4183,Z7245,(R (R Z559 u76 76) u79 79)⟩,⟨Z1414,Z5190,Z1414,Z1414⟩,⟨Z2191,Z5592,Z2191,Z2191⟩,⟨Z3023,(R Z6638 u108 108),Z3023,Z3023⟩⟩,⟨⟨Z941,(R Z4391 u103 103),Z7496,Z941⟩,⟨(R u93 Z1535 93),(R (R Z5277 u79 79) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z5695,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3276 64),(R Z6812 u4 4),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,Z6972,(R u65 Z70 65)⟩,⟨Z1173,(R Z4622 u103 103),Z7676,Z1173⟩,⟨(R Z1844 u4 4),(R (R Z5394 u84 84) u103 103),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2605 113),(R Z5986 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3832,Z7120,(R (R Z349 u72 72) u103 103)⟩,⟨Z1343,Z5093,Z1343,Z1343⟩,⟨(R u56 Z2038 56),Z5512,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6354,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4218 u79 79),(R Z7313 u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1443,(R Z5212 u79 79),Z1443,Z1443⟩,⟨(R Z2239 u108 108),Z5615,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 Z3053 64),(R Z6732 u4 4),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z991,Z4447,Z7517,Z991⟩,⟨(R u64 Z1624 64),(R Z5300 u79 79),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2395 45),Z5722,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3328,(R (R Z6832 u4 4) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,Z7010,(R u65 Z128 65)⟩,⟨Z1197,Z4662,Z7709,Z1197⟩,⟨(R Z1870 u108 108),Z5425,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6062,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R Z7154 u108 108),(R u65 Z440 65)⟩,⟨Z1362,Z5121,Z1362,Z1362⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5534 u103 103),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2962,Z6430,Z2962,Z2962⟩⟩,⟨⟨(R Z746 u16 16),(R Z4248 u79 79),Z7343,(R Z746 u16 16)⟩,⟨(R u29 Z1479 29),(R Z5233 u79 79),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u12 Z2261 12),Z5641,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u64 Z3069 64),(R (R Z6757 u4 4) u108 108),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4496,Z7552,(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5330 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2499 49),(R Z5765 u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3437,(R (R Z6856 u4 4) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3715,Z7056,(R u65 Z239 65)⟩,⟨(R u56 Z1216 56),Z4722,Z7761,(R u56 Z1216 56)⟩,⟨Z1953,Z5454,Z1953,Z1953⟩,⟨Z2754,Z6138,Z2754,Z2754⟩⟩,⟨⟨Z504,Z4146,Z7206,Z504⟩,⟨Z1394,Z5150,Z1394,Z1394⟩,⟨Z2158,(R Z5561 u103 103),Z2158,Z2158⟩,⟨Z2986,Z6534,Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4336,Z7375,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),(R Z5252 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),Z5670,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,(R Z6794 u4 4),Z3158,Z3158⟩⟩,⟨⟨Z1119,Z4531,Z7583,Z1119⟩,⟨Z1761,(R Z5352 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z5800,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3491,Z6889,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33416 ok33416)
