import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s36852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 1107993268392165444) (lf 57349)) (node (lf 99517413499013) (lf 918839888039215168) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052551) (lf 9371846803936382615596) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 1062958374113345606) (lf 15906709733) (lf 15906709733))) (node (node (lf 40133315338247) (lf 3211577) (lf 40133315338247) (lf 40133315338247)) (node (lf 61027123585063) (lf 1116992772810129424) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062970472097464460) (lf 9371909859828724056118) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930637) (lf 1153011673687425032) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480971) (lf 3260771) (lf 10671480971) (lf 10671480971)) (node (lf 65424633159703) (lf 139649654702126) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 137997836746760) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101521842143284) (lf 9076861010750892507148) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14429642899) (lf 11677491246) (lf 14429642899) (lf 14429642899)) (node (lf 4228309039) (lf 16913465468) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 140747891458070) (lf 16980353237) (lf 16980353237)) (node (lf 2056315) (lf 1153029267752779812) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204363) (lf 3326221) (lf 1107994367903793222) (lf 1204363)) (node (lf 8486322024707295297670) (lf 123158389456992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 9371765740242601426990) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986864231) (lf 138004279394392) (lf 7986864231) (lf 7986864231))) (node (node (lf 1646729) (lf 3195205) (lf 1646729) (lf 1646729)) (node (lf 8781505959233624260750) (lf 9371864802941729341456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 9371900858127027437632) (lf 53331750395977) (lf 53331750395977)) (node (lf 1067481769849749676) (lf 9002893888271801679880) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724190736521) (lf 3244399) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 1130512367516958732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 134705544077493) (lf 1044913185855504398) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1220745) (lf 14228414548) (lf 1220745) (lf 1220745)) (node (lf 1441187619047702584) (lf 7527082316872943042590) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2089183) (lf 1130538757407031332) (lf 2089183) (lf 2089183)) (node (lf 141304224719069) (lf 882796791798988838) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 78582687194285503361908741) (lf 3359007) (lf 1099005860212703312) (lf 78582687194285503361908741)) (node (lf 7181033515) (lf 138548129792016) (lf 7181033515) (lf 7181033515)) (node (lf 127556839325892) (lf 9298167915131978907694) (lf 127556839325892) (lf 127556839325892)) (node (lf 15503777959) (lf 1071986464089030764) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217674757) (lf 3457357) (lf 42334217674757) (lf 42334217674757)) (node (lf 12282388627) (lf 112160789856286) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 9372081006510169096264) (lf 16309199059) (lf 16309199059)) (node (lf 140203773485231) (lf 1098953083654438920) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161436819) (lf 3219847) (lf 14161436819) (lf 14161436819)) (node (lf 1548443) (lf 116561655005256) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 698140415546802196) (lf 778315) (lf 778315)) (node (lf 13798732086115580952630) (lf 1044916484390387732) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 8191210140077751713934) (lf 17046986878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 9298077834343338311710) (lf 1728707) (lf 1728707)) (node (lf 827427) (lf 140748629696550) (lf 827427) (lf 827427)) (node (lf 141304358953183) (lf 107758045659192) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1543626759) (lf 3309863) (lf 1108015258624950360) (lf 1543626759)) (node (lf 11068532865973856059404) (lf 6641611572038928285712) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162629) (lf 9298077846437966217268) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425608) (lf 140754334695542) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828891648401546) (lf 3293529) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322458773) (lf 123156845821996) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 136353804058710) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 76971183112204) (lf 1990771) (lf 1990771))) (node (node (lf 954862087049461892) (lf 9664225296) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389140541) (lf 14227996756) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 1130538756333289492) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363734) (lf 891795194960723990) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1368227) (lf 900815593925050414) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 9297969755648862617644) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 17181925432) (lf 1925283) (lf 1925283)) (node (lf 141304224751841) (lf 1062977062656868408) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 286727) (lf 3482023) (lf 1098986069003272260) (lf 286727)) (node (lf 30239724199943) (lf 105564055928896) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503909063) (lf 9298113870836938735660) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413))) (node (node (lf 1188989884648439812) (lf 3391803) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11142328842320922066958) (lf 864770300809052176) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13624729743) (lf 1144014369366868022) (lf 13624729743) (lf 13624729743)) (node (lf 68726792429613) (lf 8707610875103090622472) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11745222791) (lf 3424615) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 112162266251316) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 1130531058946473992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576213) (lf 675618014800035854) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (node (lf 8523341871) (lf 7527046288075924013086) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 137999715598372) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 1044925280483409956) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 1071965570348023878) (lf 7158066364012550996100)) (node (lf 1368201) (lf 94567664025616) (lf 1368201) (lf 1368201)) (node (lf 44535120437257) (lf 7896071250339426730030) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 138005084799064) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3162439) (lf 9597722763) (lf 9597722763)) (node (lf 1433745) (lf 963849492611383312) (lf 1433745) (lf 1433745)) (node (lf 53331750395921) (lf 9371954901322555981888) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999))) (node (node (lf 9731956873) (lf 3408241) (lf 9731956873) (lf 9731956873)) (node (lf 171528109367348) (lf 138550679928886) (lf 171528109367348) (lf 171528109367348)) (node (lf 53332287348821) (lf 1130533258238197772) (lf 53332287348821) (lf 53332287348821)) (node (lf 9150688575524852891828) (lf 9076861011850404134926) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1302683) (lf 14362001475) (lf 1302683) (lf 1302683)) (node (lf 175926223028280) (lf 8264961087021922041886) (lf 175926223028280) (lf 175926223028280)) (node (lf 53332555800657) (lf 137999849816102) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104664527069) (lf 91265371340838) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 1099008059235991632) (lf 10000375941)) (node (lf 15772000427) (lf 7822131135164449013776) (lf 15772000427) (lf 15772000427)) (node (lf 127556839309448) (lf 1116992775226048564) (lf 127556839309448) (lf 127556839309448)) (node (lf 1621357445551800420) (lf 1108015258624950299) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9887797121270329483274) (lf 3293521) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 31339638579237) (lf 10604118046) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309182611) (lf 963882477960216652) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 9003074032256896827400) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801122309) (lf 3473789) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564827) (lf 16644636744) (lf 1564827) (lf 1564827)) (node (lf 1007691) (lf 1130494775867523092) (lf 1007691) (lf 1007691)) (node (lf 140204444672231) (lf 140747421122580) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15100797073) (lf 918823944785068062) (lf 15100797073) (lf 15100797073)) (node (lf 55531042086981) (lf 9298167906335885885470) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 138001997414456) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310388927) (lf 108857020432440) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 9076861061328427384936) (lf 4765048839)) (node (lf 15906218155) (lf 7527055287578597376016) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114947140) (lf 1008905280094470196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 9076428662987640897544) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204107) (lf 3490139) (lf 17043571204107) (lf 17043571204107)) (node (lf 1098977826827436180) (lf 139649520484396) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510330671253) (lf 129752774959212) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 882782498684698636) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832446984211) (lf 819734301515366416) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953559221) (lf 123159664394326) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 1130494776001740822) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957162926262) (lf 1044917583902015510) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 29140078338053) (lf 1144009973803499566) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377182341) (lf 819749697698054188) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 138001863344196) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171569856) (lf 140753326932024) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 1153049061109858372) (lf 1106053)) (node (lf 10847144912192639614982) (lf 109962102440008) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 9298167914032467279916) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 127553751547984) (lf 16443547813) (lf 16443547813))) (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 11745452175) (lf 900799097828081680) (lf 11745452175) (lf 11745452175)) (node (lf 16040648847) (lf 1117002671636152384) (lf 16040648847) (lf 16040648847)) (node (lf 139104127639725) (lf 74772696727560) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9346855575561) (lf 3309929) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 12080513076) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 1130537656016338952) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028053) (lf 78070694739982) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118208171532435) (lf 13422362659) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114341567) (lf 6715398556030482104350) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 90170356006948) (lf 6376054815) (lf 6376054815)) (node (lf 2072701) (lf 1107975676206120996) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 3522833) (lf 127550328864848) (lf 2483101701)) (node (lf 1908901) (lf 105562780467216) (lf 1908901) (lf 1908901)) (node (lf 57730333810761) (lf 7896107279136445759534) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 17181925464) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3293511) (lf 13624270987) (lf 13624270987)) (node (lf 105564794618000) (lf 1144050654458658832) (lf 105564794618000) (lf 105564794618000)) (node (lf 62127843385361) (lf 918844282663174216) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856897071) (lf 1044909887320621064) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187981) (lf 3195253) (lf 1187981) (lf 1187981)) (node (lf 1007677) (lf 116561118134336) (lf 1007677) (lf 1007677)) (node (lf 1549287205854937160) (lf 137998239203342) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 69826975260759) (lf 738671708118220820) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551816850382935736334) (lf 15033983072) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2105537) (lf 7896071241543333707806) (lf 2105537) (lf 2105537)) (node (lf 1585320401457348688) (lf 137999850012710) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445872513899808129212) (lf 1098969576328790054) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 1108016358136594512) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 7084324422609508073488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 7822320306140008218676) (lf 1679563) (lf 1679563)) (node (lf 1621357445551784008) (lf 140753327317100) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 112711552835723) (lf 3359063) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 95669054717996) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 1135019264605814860) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946257) (lf 9076437672385918910476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243039680132456452) (lf 3383707) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 2056371) (lf 117661435084876) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 1130512368053829652) (lf 1810635) (lf 1810635)) (node (lf 136905775440055) (lf 1153011674626949142) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1843393) (lf 810742501865848876) (lf 1843393) (lf 1843393)) (node (lf 97926090784102505085681668) (lf 7379481350381815316524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 127553751547960) (lf 1876163) (lf 1876163)) (node (lf 9445881521099197104318) (lf 127550328799288) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 1153056760107286632) (lf 13355786375)) (node (lf 12684992653) (lf 7527082309176361648144) (lf 12684992653) (lf 12684992653)) (node (lf 130305886871749) (lf 7822320307239519846454) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 1152999579059339272) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448974183116652550) (lf 3408225) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772796967) (lf 109962840309806) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 1130481580922486792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056519836713138) (lf 76971720179724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832446984199) (lf 1008895936393117712) (lf 47832446984199) (lf 47832446984199)) (node (lf 16980091061) (lf 139652339056726) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 137998776270870) (lf 8389402717) (lf 8389402717)) (node (lf 141303956300009) (lf 140747555405846) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10773348927599370608674) (lf 136351522775092) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670170696942895236) (lf 7379562415175108132908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1130534361507938372) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 891820484265033796) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 108857557385286) (lf 1138823)) (node (lf 15503646887) (lf 112161125695564) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 7084369475098456277038) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944167) (lf 138005084799056) (lf 7449944167) (lf 7449944167))) (node (node (lf 1122437) (lf 3506497) (lf 1122437) (lf 1122437)) (node (lf 12819226767) (lf 7822338300747308433424) (lf 12819226767) (lf 12819226767)) (node (lf 130855441318030) (lf 1117004870659440704) (lf 130855441318030) (lf 130855441318030)) (node (lf 130307497500845) (lf 882780299124572168) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1224988445433233416) (lf 3178861) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974220161190) (lf 105565330604086) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122609976533143) (lf 698136016963354636) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641074869) (lf 891790797451083790) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7896026205551422750854) (lf 13690830883) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 783713204097630238) (lf 12819226783) (lf 12819226783)) (node (lf 17114603743) (lf 1062939682415673380) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050675216444) (lf 1153051257985663012) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630618117) (lf 3162391) (lf 135247849783376) (lf 4630618117)) (node (lf 1400875) (lf 117657408552976) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 9371864819434403758126) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1130537662458789992) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626571) (lf 3293515) (lf 42332338626571) (lf 42332338626571)) (node (lf 7717969971) (lf 98966650126366) (lf 7717969971) (lf 7717969971)) (node (lf 12396716473473078722576) (lf 136352864534600) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 110621361578709332567834670) (lf 1107960283043332104) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12013707411) (lf 3309943) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558540946620442) (lf 16644571200) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 1062934733740933134) (lf 761939) (lf 761939)) (node (lf 69826975031351) (lf 882786896194338836) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671546511) (lf 2031779) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 900806794409476126) (lf 680003) (lf 680003)) (node (lf 17248821469) (lf 1130533259983028262) (lf 17248821469) (lf 17248821469)) (node (lf 14093884496544902398014) (lf 140748629147686) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 1062977062656868440) (lf 1006706695)) (node (lf 59926403915789) (lf 774698308261478416) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 9298059832039456702516) (lf 1663115) (lf 1663115)) (node (lf 136904835899593) (lf 140754334629998) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835717) (lf 3539287) (lf 112711552835717) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 109962706092076) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632900) (lf 1135023662652325972) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 738667310071709708) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925125) (lf 3506559) (lf 12147925125) (lf 12147925125)) (node (lf 9224227824150015983770) (lf 138552156323916) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 1062934734143586324) (lf 1827019) (lf 1827019)) (node (lf 135805995245751) (lf 82468741251094) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 319523) (lf 1008900885470511148) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 7379508371979579588652) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 138004682096696) (lf 1892547) (lf 1892547)) (node (lf 141304359002305) (lf 17180524600) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 1153056760375722092) (lf 11208417415)) (node (lf 1433647) (lf 7379517363785671557136) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 9298059833138968330294) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 675614716265152520) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956871) (lf 3539297) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508503) (lf 123156980039726) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 137997836550152) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 1098955282677628940) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777044238822162438) (lf 11544059948) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592311) (lf 139653010145376) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1130533258909286422) (lf 15101305045) (lf 15101305045)) (node (lf 140754200477940) (lf 1153052356557783062) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 11611185285) (lf 100063074869302) (lf 11611185285) (lf 11611185285)) (node (lf 12027664485213765386246) (lf 8265006130714777223212) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564549) (lf 138001997496390) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 1044942872669454404) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3375365) (lf 140750642348100) (lf 90117)) (node (lf 125906229502117) (lf 954868685058244672) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 8265060173910305767468) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1130533262130511942) (lf 16443580645) (lf 16443580645))) (node (node (lf 1188959098322862084) (lf 3277113) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 61026049777679) (lf 9371765723749927010320) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 9298167919530025418806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 7231871349203642138632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 3309923) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 100067638165556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 85221278679048) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028083) (lf 1153051256375050252) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671546503) (lf 12080930868) (lf 10671546503) (lf 10671546503)) (node (lf 4228309023) (lf 17047683198) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 140754333909014) (lf 16980353229) (lf 16980353229)) (node (lf 1024123) (lf 891802891542118436) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335435) (lf 3162383) (lf 140750776565830) (lf 1335435)) (node (lf 1368229) (lf 136354475565152) (lf 1368229) (lf 1368229)) (node (lf 57729259986953) (lf 7379562416274619760686) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 129752774836312) (lf 7449927751) (lf 7449927751))) (node (node (lf 1138699) (lf 3227973) (lf 1138699) (lf 1138699)) (node (lf 1433773) (lf 954842293356625936) (lf 1433773) (lf 1433773)) (node (lf 62127843418185) (lf 963875880890449984) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135037413930401964) (lf 1153029265873731592) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731956877) (lf 3285391) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 85221547048972) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298276040563618513108) (lf 1071934784022380558) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10067542152) (lf 14227767363) (lf 10067542152) (lf 10067542152)) (node (lf 1441187619047702584) (lf 810734801861902366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 140748495478820) (lf 1826975) (lf 1826975)) (node (lf 141304224719037) (lf 891803991053746214) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 1108013059601662032) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 139647641436176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514207752328) (lf 9371954891426951331886) (lf 110514207752328) (lf 110514207752328)) (node (lf 9076870068535266164902) (lf 1130534364192292972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652990688889487364) (lf 3490125) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16308953267) (lf 116558836432926) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 954875278705459276) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 140746615881736) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056381) (lf 117661166649416) (lf 2056381) (lf 2056381)) (node (lf 1007711) (lf 1130485979774369812) (lf 1007711) (lf 1007711)) (node (lf 140204444672243) (lf 1062930883168305172) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1302673) (lf 17046683715) (lf 1302673) (lf 1302673)) (node (lf 1613893) (lf 9371864810638310735902) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 140754334040102) (lf 942183) (lf 942183)) (node (lf 141304358953151) (lf 1044942872669356088) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 140753326932056) (lf 2617368583)) (node (lf 11068532865973856010252) (lf 6715398548333900709904) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535388872717) (lf 9371864822732938641460) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 7305541231908302716936) (lf 1925227) (lf 1925227))) (node (node (lf 918828891447050372) (lf 3342681) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846776247694688404) (lf 11543642156) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 117112149942421) (lf 1135030259722092640) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 1062926485121597452) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 13087408144) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 16644735060) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 140754333892628) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968363702) (lf 891795195497594902) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1400995) (lf 918829992434565166) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 9371756731943835041836) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 1130512371275055172) (lf 1990851) (lf 1990851)) (node (lf 141304224751809) (lf 1071984262045827128) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 1107993268392230980) (lf 548871)) (node (lf 56628540203047) (lf 1144019869408149568) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430036103) (lf 9371900847131911159852) (lf 14430036103) (lf 14430036103)) (node (lf 15906676933) (lf 140754334302278) (lf 15906676933) (lf 15906676933))) (node (node (lf 1188989885118226438) (lf 3473723) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11142328850567594852366) (lf 9298023783451228373008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040681615) (lf 1135043457754038326) (lf 16040681615) (lf 16040681615)) (node (lf 68726792233005) (lf 1153012773199069192) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745353871) (lf 3178857) (lf 11745353871) (lf 11745353871)) (node (lf 135801968418983) (lf 116560312827956) (lf 135801968418983) (lf 135801968418983)) (node (lf 103366625961301253300994070) (lf 1062934733338279944) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 1153003977508569102) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429642887) (lf 12885426211) (lf 14429642887) (lf 14429642887)) (node (lf 8523341855) (lf 8264916051025648255006) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 1130511269615927332) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 1062939679261327396) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3408145) (lf 140750776631366) (lf 1089541)) (node (lf 1908903) (lf 95667175669776) (lf 1908903) (lf 1908903)) (node (lf 57730333745221) (lf 8265006131814288850990) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 138005219033176) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3211591) (lf 11476770955) (lf 11476770955)) (node (lf 1581229) (lf 136349106438160) (lf 1581229) (lf 1581229)) (node (lf 62127843418129) (lf 136352327663680) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574827) (lf 8707754990291166740488) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187983) (lf 3457393) (lf 1187983) (lf 1187983)) (node (lf 516157) (lf 139650191573046) (lf 516157) (lf 516157)) (node (lf 48934106603593) (lf 1130537656284774412) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298262528114529304756) (lf 1153051256509267982) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269907) (lf 15033172003) (lf 1269907) (lf 1269907)) (node (lf 175926223011896) (lf 9371765731446508404766) (lf 175926223011896) (lf 175926223011896)) (node (lf 12986944728738600517712) (lf 1130511269750145062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513900345131228) (lf 1044926379995037734) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 1108015258624950352) (lf 11074117765)) (node (lf 11745452171) (lf 1116979578670399504) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 8265006135112823734324) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 1108015261108060268) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887797121270329483268) (lf 3375445) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 64324987412517) (lf 16644292638) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 1008918474234003532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718383) (lf 9076861008551869251592) (lf 17114718383) (lf 17114718383))) (node (node (lf 1243022085866012676) (lf 3506557) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 2056383) (lf 138551887888456) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 85222083723284) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204444672215) (lf 140747421188116) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15101075615) (lf 918821190502998046) (lf 15101075615) (lf 15101075615)) (node (lf 46734412128261) (lf 9371954882630858309662) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 16844980280) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106334) (lf 108857557303352) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 1153051262549065832) (lf 9597689991)) (node (lf 12684992677) (lf 7822203192758487072784) (lf 12684992677) (lf 12684992677)) (node (lf 100344827885064449117683724) (lf 9298167918430513791028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 1152998479547695112) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204103) (lf 3539291) (lf 17043571204103) (lf 17043571204103)) (node (lf 9002857884217955877012) (lf 98967723868206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 698134917183275016) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 1153029266142167052) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327047) (lf 864780748316999696) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953559213) (lf 14362214486) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 137998776074262) (lf 1810525) (lf 1810525)) (node (lf 9372058511608756486326) (lf 1071939182068891670) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 55528894341157) (lf 819754099167117364) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 1116992774689177644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 1130531062973005892) (lf 7315726437) (lf 7315726437)) (node (lf 1157564759124213952) (lf 140753461166136) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 9003074065242245660740) (lf 1138821)) (node (lf 12282355879) (lf 1135017068199903304) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964805) (lf 1135001672419770412) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 138004279394384) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004103) (lf 3375425) (lf 13490004103) (lf 13490004103)) (node (lf 16040452267) (lf 1117002668414926864) (lf 16040452267) (lf 16040452267)) (node (lf 16040845455) (lf 9298059838636526469184) (lf 16040845455) (lf 16040845455)) (node (lf 130307900154029) (lf 1062924286098341896) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898509) (lf 3342697) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322647) (lf 16644472884) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 1130538755527983112) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028021) (lf 140747018272782) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782145171) (lf 13423108168) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 7084333437505344225310) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 137999715794980) (lf 8523603999) (lf 8523603999)) (node (lf 68727329366077) (lf 140748494864420) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 129749620555856) (lf 4630585349)) (node (lf 15637717129) (lf 109960827043856) (lf 15637717129) (lf 15637717129)) (node (lf 48933703852041) (lf 900815590502498350) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 1062977065811017832) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 9372080975723843518480) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 9298077857433082495048) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574767) (lf 1062924286098538504) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187977) (lf 3277173) (lf 1187977) (lf 1187977)) (node (lf 516139) (lf 117660629778496) (lf 516139) (lf 516139)) (node (lf 1549291054346977352) (lf 1130512367651176462) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 69826975260727) (lf 747678907372978196) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10551960982613777399830) (lf 917539) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 8265006123018195828766) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 137999850078246) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9335178535360133824700) (lf 1107976775717748774) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 140753461166160) (lf 13221798021)) (node (lf 1417261) (lf 7527046280379342618640) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 7896107282434980642868) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 140754334613612) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95117487743109) (lf 3408215) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864341) (lf 98967589650476) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 1144026463994773580) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 1152999579327774732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147925139) (lf 3408255) (lf 12147925139) (lf 12147925139)) (node (lf 1400987) (lf 123158993305676) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 137998642053140) (lf 2056413) (lf 2056413)) (node (lf 136905775308983) (lf 7305658333195195957270) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 123158188507280) (lf 864785697394393132) (lf 123158188507280) (lf 123158188507280)) (node (lf 97926681079912863791333380) (lf 7822203208151649861676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 138004279394360) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 129749620490296) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3408175) (lf 9076870070726705397868) (lf 10134610055)) (node (lf 15906349229) (lf 810727105280507920) (lf 15906349229) (lf 15906349229)) (node (lf 112713566560397) (lf 7896107283534492270646) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 8707529810309797806088) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448981879698046982) (lf 3473761) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339772796951) (lf 112161863598126) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098995421161226388) (lf 1130485978969063432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 1044912086343876620) (lf 2007157) (lf 2007157))) (node (node (lf 10256632915856606773254) (lf 1144003925214478352) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980091053) (lf 15033303136) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 137998776336406) (lf 6241820749) (lf 6241820749)) (node (lf 141303956283625) (lf 1153049058022850582) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10773348923200854310916) (lf 864791188510081078) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 7527136367765052981292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 1130537660042870852) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 8560181070686570725444) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1044943972181082182) (lf 1204359)) (node (lf 15503515783) (lf 1144026466477916236) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874311) (lf 7379517380278345973806) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 17181139024) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004101) (lf 3522881) (lf 13490004101) (lf 13490004101)) (node (lf 16040583343) (lf 918813496337596432) (lf 16040583343) (lf 16040583343)) (node (lf 130856783528078) (lf 9298077853035035983936) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127393965) (lf 882780299661443080) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1225023080250851340) (lf 3244397) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1107989974220161174) (lf 109963377180726) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804116066455) (lf 1130484879725854732) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461525) (lf 8560181040999756775438) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237141) (lf 13691543628) (lf 1237141) (lf 1237141)) (node (lf 17114325167) (lf 9297942726354516951070) (lf 17114325167) (lf 17114325167)) (node (lf 1827031) (lf 1130533259848810532) (lf 1827031) (lf 1827031)) (node (lf 14020088513050138345532) (lf 91264834273318) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 17180590160) (lf 2483200005)) (node (lf 3154485291) (lf 123154966773776) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 7896161322331974303790) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 1130538761970434152) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217674763) (lf 3342667) (lf 42334217674763) (lf 42334217674763)) (node (lf 12282405043) (lf 100066161770526) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1135017065582559304) (lf 1728595) (lf 1728595)) (node (lf 13503521126143666995246) (lf 140746615816200) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161191059) (lf 3342711) (lf 14161191059) (lf 14161191059)) (node (lf 1564861) (lf 138551351017536) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 1130538755930636302) (lf 761931) (lf 761931)) (node (lf 13798732086116386390070) (lf 891794095449096212) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14966579351) (lf 2031683) (lf 14966579351) (lf 14966579351)) (node (lf 1614019) (lf 9371846796239801221150) (lf 1614019) (lf 1614019)) (node (lf 140752589668572) (lf 1130534359494672422) (lf 140752589668572) (lf 140752589668572)) (node (lf 14093884496544365527102) (lf 9076861025044543668262) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1543577607) (lf 3211559) (lf 1071984262045827160) (lf 1543577607)) (node (lf 11068316684945203691532) (lf 1116987275251908624) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772246155) (lf 9371846808334429126708) (lf 15772246155) (lf 15772246155)) (node (lf 16712016101) (lf 1130538762775740532) (lf 16712016101) (lf 16712016101))) (node (node (lf 774698310208405636) (lf 3178841) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593337380) (lf 112161729380396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 1144030862041284692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662171728) (lf 1153011673955860492) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14295408773) (lf 3539327) (lf 14295408773) (lf 14295408773)) (node (lf 1548349) (lf 139651667968076) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 1130533258775068692) (lf 2056415) (lf 2056415)) (node (lf 140204310323415) (lf 140747555143702) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 352291) (lf 94565516541987) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 7527082324569524437036) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 138005084799032) (lf 1892515) (lf 1892515)) (node (lf 141304358969569) (lf 127550328864824) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 1153056760509939822) (lf 13355901063)) (node (lf 25841409253391) (lf 7527091316375616405520) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 9371846809433940754486) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792478765) (lf 8707538817509052563464) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671497359) (lf 3162467) (lf 10671497359) (lf 10671497359)) (node (lf 30239992635415) (lf 11677859886) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254355) (lf 1130511267736879112) (lf 65426915254355) (lf 65426915254355)) (node (lf 64328208916533) (lf 1107962482066587660) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10256777044239291965446) (lf 11543273516) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592303) (lf 2031728) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1130534358420930582) (lf 15101305037) (lf 15101305037)) (node (lf 136905708437736) (lf 747687703466000420) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 15369347237) (lf 1135007169977540662) (lf 15369347237) (lf 15369347237)) (node (lf 12027736542807803314182) (lf 864785693971841068) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 108862053744710) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 1062957271447371844) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 1044942872669519940) (lf 155653)) (node (lf 8412526040113556504708) (lf 963875884313002048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512007) (lf 9371864818334892130348) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1130534361642156102) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205138888510980100) (lf 3309881) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142112669538808283150) (lf 7379562399781945344016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1062970472097415308) (lf 9371954895824997842998) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722466349) (lf 7305658325498614562824) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 3342691) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 105565196386356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 137997836812296) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641320661) (lf 7305577264003856629774) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282224791) (lf 12080144436) (lf 12282224791) (lf 12282224791)) (node (lf 8523341879) (lf 139654889193596) (lf 8523341879) (lf 8523341879)) (node (lf 1135030266232471756) (lf 747687708499165220) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1040507) (lf 891802892078989348) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3211535) (lf 1044943972181147718) (lf 1597579)) (node (lf 11208532105) (lf 1144037461594194016) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852101) (lf 7527136368864564609070) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 138004547862616) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3293509) (lf 1006739467) (lf 1006739467)) (node (lf 12953444525) (lf 1117009265484791824) (lf 12953444525) (lf 12953444525)) (node (lf 44535388905489) (lf 9371909865326282195008) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298226494919463764140) (lf 891787498379329544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731956877) (lf 3309935) (lf 9731956877) (lf 9731956877)) (node (lf 171527639580724) (lf 12214730806) (lf 171527639580724) (lf 171527639580724)) (node (lf 1108007568553853078) (lf 1130531059214909452) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040563618513076) (lf 1107963581578215438) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1269787) (lf 14362001443) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702584) (lf 9371756724247253647390) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587295) (lf 140754334023716) (lf 17114587295) (lf 17114587295)) (node (lf 141304224653501) (lf 891803991590617126) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 140753058463824) (lf 10000343173)) (node (lf 11745468587) (lf 6420178585559972954128) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 1144009971320356910) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 1099008061853302892) (lf 1908841) (lf 1908841))) (node (node (lf 9887797105876965343236) (lf 3539277) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929043885775664726162) (lf 117658348077086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 9371900864724097204300) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 8707908112678497615880) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 123158724870216) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 1130493676355878932) (lf 778267) (lf 778267)) (node (lf 136905775538391) (lf 1071938082557263892) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1581215) (lf 864780749256523806) (lf 1581215) (lf 1581215)) (node (lf 46734412161093) (lf 954849989938020382) (lf 46734412161093) (lf 46734412161093)) (node (lf 843843) (lf 107762541953080) (lf 843843) (lf 843843)) (node (lf 141304358887615) (lf 1062957271447273528) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2617434119) (lf 3309867) (lf 140753461166168) (lf 2617434119)) (node (lf 11611234469) (lf 7084333429808762830864) (lf 11611234469) (lf 11611234469)) (node (lf 59928820162573) (lf 1117009267900710964) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 630578719991365640) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891648401540) (lf 3359067) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1098981675319574692) (lf 16644407340) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134704470319253) (lf 9372081019704308629600) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577896691) (lf 140746884055052) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 734173610343907344) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107765) (lf 138552693194836) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 738675561106538518) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968232630) (lf 1153030366324899862) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1466531) (lf 1008901984982138926) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 7084369473998944649260) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 138001863278660) (lf 1990819) (lf 1990819)) (node (lf 141303956119745) (lf 1071986461069115448) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 140750642413636) (lf 548883)) (node (lf 10846928735012479320070) (lf 918844286085726280) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 9371909854331165917228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 10402594896) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188989885118226436) (lf 3506491) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11142328850567594819598) (lf 9371810759746200797200) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040845511) (lf 7527172407557188288576) (lf 16040845511) (lf 16040845511)) (node (lf 110016382146554406048989228) (lf 882780298319167496) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6420178585566483398790) (lf 3211625) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135801968418967) (lf 117659824472116) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 1130533257969762312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706483601589) (lf 738668409583337486) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14429905047) (lf 12886237248) (lf 14429905047) (lf 14429905047)) (node (lf 12953575607) (lf 774706004842872862) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 891802896575283236) (lf 6510338079) (lf 6510338079)) (node (lf 2056435) (lf 1071946878650286116) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3457297) (lf 8781695123058330501190) (lf 872488965)) (node (lf 15637733513) (lf 98965710602256) (lf 15637733513) (lf 15637733513)) (node (lf 48933166948361) (lf 864786793483468846) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118569510) (lf 17181139032) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 13624254603) (lf 3227975) (lf 13624254603) (lf 13624254603)) (node (lf 1417361) (lf 1134986279256981520) (lf 1417361) (lf 1417361)) (node (lf 62128917192777) (lf 1135012667536048192) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929839) (lf 1153030365385375752) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731940489) (lf 3482023) (lf 9731940489) (lf 9731940489)) (node (lf 499755) (lf 109964048269376) (lf 499755) (lf 499755)) (node (lf 53332287348809) (lf 1130538755796418572) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298276040562678857908) (lf 1153003977911222292) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269899) (lf 15033720928) (lf 1269899) (lf 1269899)) (node (lf 1581247) (lf 7379562407478526738462) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 1130512369261789222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513900345131196) (lf 1062940778772955174) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 140753326932048) (lf 13221601413)) (node (lf 15772016811) (lf 6641602564839673528336) (lf 15772016811) (lf 15772016811)) (node (lf 7181279307) (lf 9298023803242437673012) (lf 7181279307) (lf 7181279307)) (node (lf 1621353597059760200) (lf 1108015258960576620) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95117487743115) (lf 3391829) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987412501) (lf 138549069316126) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 9298167931624653324364) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 1153051256106614792) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1243039678052057092) (lf 3539325) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1466539) (lf 139651399532616) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 137998641856532) (lf 1827037) (lf 1827037)) (node (lf 140204444672183) (lf 9076861015148939018260) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1581201) (lf 89620801781790) (lf 1581201) (lf 1581201)) (node (lf 55531042021381) (lf 1134993975838375966) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925349) (lf 10402594872) (lf 1925349) (lf 1925349)) (node (lf 9445881521099734106302) (lf 140750776483896) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134560903) (lf 3506477) (lf 1153052362060709992) (lf 10134560903)) (node (lf 11611185293) (lf 783705507516235792) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939109294114947084) (lf 1135006070466281524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 639585919246123016) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675319459988) (lf 100067235512366) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1098999269653364932) (lf 1130480481410842632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880243) (lf 891789697402585100) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371463) (lf 900809545336029200) (lf 47830836371463) (lf 47830836371463)) (node (lf 16980123837) (lf 16644751446) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 1130511268676403222) (lf 6510321749) (lf 6510321749)) (node (lf 141303956300021) (lf 1107967979624726550) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 55528357404677) (lf 900818892459933748) (lf 55528357404677) (lf 55528357404677)) (node (lf 7822338331541218279556) (lf 9297978762848117375020) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 1062957274601717828) (lf 7852597349) (lf 7852597349)) (node (lf 1157564758855778496) (lf 140753863868472) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 9076861041537218084932) (lf 1204357)) (node (lf 15503581351) (lf 1008918477656555596) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 1144008871808729132) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 129752774836304) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731907717) (lf 3408193) (lf 9731907717) (lf 9731907717)) (node (lf 11745419407) (lf 9298059812248247402512) (lf 11745419407) (lf 11745419407)) (node (lf 130856783528134) (lf 9371846814931498893376) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127590605) (lf 140746615619592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898505) (lf 3391851) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 138550545711156) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 140747891343368) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205973) (lf 1153029266276384782) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 100615985488007) (lf 13422362691) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292319) (lf 7895990176750040891422) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 137999715860516) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050675347548) (lf 140748494929956) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409392645) (lf 3195157) (lf 130849266401360) (lf 1409392645)) (node (lf 1908873) (lf 112159850332176) (lf 1908873) (lf 1908873)) (node (lf 57729796874249) (lf 7896125293534955274286) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3195211) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 94568603549726) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632368042000) (lf 1117010368754532424) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826438324271) (lf 1071931485487497224) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 516123) (lf 123158187999296) (lf 516123) (lf 516123)) (node (lf 1549291054346960968) (lf 85221681266702) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 69826975162455) (lf 81369229623316) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10551960982613777399822) (lf 1335408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 1116998271307874334) (lf 581699) (lf 581699)) (node (lf 1585320401323098192) (lf 1130531060959739942) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2089087) (lf 140748629082150) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 140753863868496) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 7822194185559232315408) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 900818889037381684) (lf 13758980235) (lf 13758980235)) (node (lf 16712016103) (lf 1130537662861443182) (lf 16712016103) (lf 16712016103))) (node (node (lf 112709673787525) (lf 3424599) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524299797) (lf 100067101294636) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327403610133) (lf 9372081008709192351820) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695761) (lf 675616915288408076) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295408787) (lf 3441023) (lf 14295408787) (lf 14295408787)) (node (lf 2056363) (lf 13691125836) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 137998642118676) (lf 1810587) (lf 1810587)) (node (lf 140204310421719) (lf 747680006884605974) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1335331) (lf 900814494413422636) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 7895990184446622285868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 129752774836280) (lf 1925351) (lf 1925351)) (node (lf 141304359002361) (lf 130849266335800) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 1153052362329145452) (lf 11208351879)) (node (lf 15906218125) (lf 9297969740255699828752) (lf 15906218125) (lf 15906218125)) (node (lf 130306960629957) (lf 900819988549009462) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 6124994647185017716744) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387275) (lf 3490145) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772698647) (lf 116559910174766) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 1130493675550572552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415221) (lf 1062926485121794060) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10256777031044682629126) (lf 10940039198) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1135012671898681516) (lf 16644833376) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389369941) (lf 1130531059885998102) (lf 8389369941) (lf 8389369941)) (node (lf 1153058410315284712) (lf 9076861016248450646038) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10773348927598900822020) (lf 900819991971561526) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 7822284272944942678060) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1130538759554515012) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 1153030369411907652) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1062958370958999622) (lf 1335431)) (node (lf 100617059360903) (lf 1008923975214694486) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 7896026214343152943150) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 17181925456) (lf 7047274567) (lf 7047274567))) (node (node (lf 1187977) (lf 3547567) (lf 1187977) (lf 1187977)) (node (lf 16040452239) (lf 1117004867438215184) (lf 16040452239) (lf 16040452239)) (node (lf 130856783495310) (lf 1117009268706017344) (lf 130856783495310) (lf 130856783495310)) (node (lf 1135037413930598604) (lf 8560172030501967134728) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1225023080250851336) (lf 3162479) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1107986125593821334) (lf 112162400469046) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553951430) (lf 1130494775330652172) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461493) (lf 8781541969884674048014) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659209) (lf 13690830915) (lf 10134659209) (lf 10134659209)) (node (lf 17114325151) (lf 9371729702649489375262) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 1130534359360454692) (lf 17114587351) (lf 17114587351)) (node (lf 114852565098911132447113276) (lf 1071947978161717286) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630683653) (lf 3293463) (lf 1062977062656868432) (lf 4630683653)) (node (lf 3020251147) (lf 9664593936) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147913) (lf 954858786031042606) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 140753058881640) (lf 16577781959) (lf 16577781959))) (node (node (lf 42332338626565) (lf 3375437) (lf 42332338626565) (lf 42332338626565)) (node (lf 12148170899) (lf 105563719991326) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1135043458961997896) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538450182190) (lf 1044909887320686600) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 139650862661696) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 140747891392526) (lf 1007709) (lf 1007709)) (node (lf 13798732086116386258998) (lf 891794095985967124) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12819095695) (lf 16912769148) (lf 12819095695) (lf 12819095695)) (node (lf 1630403) (lf 7822338308443889827870) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1130537658029604902) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 1153051258119880742) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 1099005860212703320) (lf 2617319431)) (node (lf 11068532865973856059428) (lf 9297933711458680799248) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679437) (lf 7822338320538517733428) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 140753864188020) (lf 15638241481) (lf 15638241481))) (node (node (lf 918813498284261508) (lf 3211609) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 116559775957036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 1008923971792142422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662138960) (lf 1153012773467504652) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14295670933) (lf 123156241842243) (lf 14295670933) (lf 14295670933)) (node (lf 4362575925) (lf 117661971955796) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 1130534358286712852) (lf 1826971) (lf 1826971)) (node (lf 140204310192311) (lf 882787995705966614) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 417827) (lf 819750794189783086) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 7822230229749414133804) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 138005219033144) (lf 1990891) (lf 1990891)) (node (lf 141304358969537) (lf 130849266401336) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 7822239221555506102288) (lf 61026049810471) (lf 61026049810471)) (node (lf 990904631520952460) (lf 918834387058524214) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930661) (lf 1153003977105915912) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745239183) (lf 3195235) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258023) (lf 16644423726) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587159) (lf 1130512367248523272) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936101522781667380) (lf 140746884251660) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10671546515) (lf 11677319203) (lf 10671546515) (lf 10671546515)) (node (lf 4362592287) (lf 16912449648) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 1130537656955863062) (lf 16980386013) (lf 16980386013)) (node (lf 140754200477928) (lf 90165322645540) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12148056197) (lf 1144014369366499382) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821732469624815622) (lf 900814490990870572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 138001997561926) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 1071964470836330564) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 1062957271447437380) (lf 155655)) (node (lf 1368103) (lf 1008911880586788928) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 954857686519414828) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1130537660177088582) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205138888510980100) (lf 3359035) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567594852390) (lf 7527136352371890192400) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040681671) (lf 136351656575030) (lf 16040681671) (lf 16040681671)) (node (lf 68726792429645) (lf 747672310303211528) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671480967) (lf 3539301) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730988573316399126) (lf 109963242962996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 1044920334828765192) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320629) (lf 666610815545278478) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429708439) (lf 12215148598) (lf 14429708439) (lf 14429708439)) (node (lf 4228243487) (lf 6420241643651337650206) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 1007723) (lf 90165859713060) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1335443) (lf 3244303) (lf 1062958370959065158) (lf 1335443)) (node (lf 15637733541) (lf 86871082516496) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874309) (lf 7822284274044454305838) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 138004682096728) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033287691) (lf 3342661) (lf 5033287691) (lf 5033287691)) (node (lf 1581231) (lf 9371900831738748370960) (lf 1581231) (lf 1581231)) (node (lf 62128917192781) (lf 9298167925027583557696) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135037413527748780) (lf 891787498916200456) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9731956873) (lf 3375473) (lf 9731956873) (lf 9731956873)) (node (lf 171528109367350) (lf 16644489270) (lf 171528109367350) (lf 171528109367350)) (node (lf 9076798001593970114710) (lf 1062934733606715404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618382004) (lf 140747018469390) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 253979) (lf 14362632278) (lf 253979) (lf 253979)) (node (lf 175926223028284) (lf 7527091324072197799966) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843297) (lf 91269867438118) (lf 1843297) (lf 1843297)) (node (lf 141304224522429) (lf 1153030367398641702) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 1071986461069115472) (lf 13221568645)) (node (lf 11611234443) (lf 7379409277394614468624) (lf 11611234443) (lf 11611234443)) (node (lf 127556839325832) (lf 7379517383576880857140) (lf 127556839325832) (lf 127556839325832)) (node (lf 13282160193960349040712) (lf 1130537662727225452) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 123155906297886) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 8265105227498765598796) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 1153049057083326472) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564843) (lf 13422690376) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 747682760227078164) (lf 680011) (lf 680011)) (node (lf 136905775538359) (lf 1098959680724140052) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1843359) (lf 900809546275553310) (lf 1843359) (lf 1843359)) (node (lf 42336097181701) (lf 9371909846634584522782) (lf 42336097181701) (lf 42336097181701)) (node (lf 942147) (lf 138001863180344) (lf 942147) (lf 942147)) (node (lf 140204310388959) (lf 140750642249784) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 140753863868504) (lf 4764917767)) (node (lf 11611234445) (lf 7379481334988652527632) (lf 11611234445) (lf 11611234445)) (node (lf 59928551661581) (lf 8265105214304626065460) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133265261412394) (lf 630578720528236552) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574676) (lf 138550008840236) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134705007206597) (lf 16845045787) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662547) (lf 882782498147827724) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371475) (lf 774708755769425936) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107757) (lf 139652204838996) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 1130493676490096662) (lf 1663131) (lf 1663131)) (node (lf 9150697582724241866934) (lf 82469278318614) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1351717) (lf 1008913530592428078) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 7822239236948668891180) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 107762542116932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157564759124410560) (lf 1108015258624950328) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 9003056050843736145988) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 1008916278633300040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 1008900882047959084) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 16845045840) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731907719) (lf 3522875) (lf 9731907719) (lf 9731907719)) (node (lf 11745452199) (lf 7527172381168909221904) (lf 11745452199) (lf 11745452199)) (node (lf 14966907023) (lf 7822320312737077985344) (lf 14966907023) (lf 14966907023)) (node (lf 139104127639757) (lf 74772159856648) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 3260777) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 123157382692916) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038389123694614) (lf 1130534357481406472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028069) (lf 747675608838094862) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 100615985488019) (lf 12885450816) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575583) (lf 9297933719155262193694) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 1130512369127571492) (lf 8523604055) (lf 8523604055)) (node (lf 2056427) (lf 1098968476817162276) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3490065) (lf 9076861042636729712710) (lf 1409359877)) (node (lf 1351817) (lf 100065222246416) (lf 1351817) (lf 1351817)) (node (lf 57729259970569) (lf 9371810776238875213870) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 17180876888) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3260743) (lf 11476787339) (lf 11476787339)) (node (lf 1581201) (lf 1143993478645940240) (lf 1581201) (lf 1581201)) (node (lf 53331750363153) (lf 1144050657679884352) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574823) (lf 74772696924168) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9731940489) (lf 3539313) (lf 9731940489) (lf 9731940489)) (node (lf 499739) (lf 112163071557696) (lf 499739) (lf 499739)) (node (lf 53332287332425) (lf 1130494775464869902) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 7305649324896429572116) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (node (lf 1581245) (lf 7527136360068471586846) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348696) (lf 91269867634726) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445872513900345000124) (lf 1071947978161913894) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 1099009158747635792) (lf 11074183301)) (node (lf 15771984011) (lf 6715389541134645952528) (lf 15771984011) (lf 15771984011)) (node (lf 12175328511995280900106) (lf 7527172400960118521908) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1621357445551800392) (lf 1130538762238869612) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 112709673787531) (lf 3539285) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638464533) (lf 139648580960286) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610195) (lf 136353132970060) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129856946281) (lf 1153055654153191432) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981059645083369476) (lf 3359103) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466523) (lf 116561923440716) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 1130511268542185492) (lf 1810643) (lf 1810643)) (node (lf 136905775440087) (lf 738672807629848598) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1843345) (lf 1144003926154002462) (lf 1843345) (lf 1843345)) (node (lf 97926681115943860034904130) (lf 6715398563727063498796) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 16845045816) (lf 1990885) (lf 1990885)) (node (lf 9445881521099733975230) (lf 5906235448) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208302727) (lf 3522861) (lf 1153055660595642472) (lf 11208302727)) (node (lf 15906218149) (lf 9371729694952907980816) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114897932) (lf 864791191529979958) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 9076437670186895654920) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750411) (lf 3375457) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 105564793733166) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 698136016694919176) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16309182643) (lf 891789697939456012) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 900827137522073616) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 138552827412566) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 1130512368188047382) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554793) (lf 140747555340310) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10773132750418740527108) (lf 1008905283517022260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 9371765739143089799212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1130533261996294212) (lf 7047258181) (lf 7047258181)) (node (lf 1157563659344150720) (lf 891820483728162884) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 1153051260133146692) (lf 1335429)) (node (lf 12282290311) (lf 112157702848547) (lf 12282290311) (lf 12282290311)) (node (lf 40136939708425) (lf 7527082325669036064814) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 138004547862608) (lf 1892455) (lf 1892455))) (node (node (lf 9731907717) (lf 3473729) (lf 9731907717) (lf 9731907717)) (node (lf 16040452263) (lf 9371846788543219826704) (lf 16040452263) (lf 16040452263)) (node (lf 122059348295822) (lf 7822338327135587500096) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104127590573) (lf 7305793433487435923464) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361882121) (lf 3457387) (lf 44531361882121) (lf 44531361882121)) (node (lf 855784546461073558) (lf 139650057355316) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804653068487) (lf 140754333794312) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641205941) (lf 891790796914212878) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118209782210711) (lf 13423370312) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 8264925058224903012382) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 1130531060825522212) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347516) (lf 9076861023945032040484) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483134469) (lf 3293461) (lf 134148203937872) (lf 2483134469)) (node (lf 127554490237064) (lf 116557896908816) (lf 127554490237064) (lf 127554490237064)) (node (lf 57730333745161) (lf 918829989012013102) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 1130534363923857512) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740152582155) (lf 3244363) (lf 24740152582155) (lf 24740152582155)) (node (lf 3557187603) (lf 95668115193886) (lf 3557187603) (lf 3557187603)) (node (lf 12396716465226405969936) (lf 9298122893429356281928) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826438291503) (lf 1098953083654373384) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 3277175) (lf 10134659219) (lf 10134659219)) (node (lf 417835) (lf 12885819456) (lf 417835) (lf 417835)) (node (lf 778333) (lf 1130531059349127182) (lf 778333) (lf 778333)) (node (lf 69826975162423) (lf 140747420925972) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 86441664369572064459407374) (lf 917571) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 9298023791147809767454) (lf 614467) (lf 614467)) (node (lf 17248821471) (lf 1062940781927301158) (lf 17248821471) (lf 17248821471)) (node (lf 14093884496544902529086) (lf 1107976775717814310) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1105927) (lf 3326245) (lf 140753998102608) (lf 1105927)) (node (lf 33538124849165) (lf 8264916043329066860560) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925323) (lf 1117002670830846004) (lf 1925323) (lf 1925323)) (node (lf 15638257865) (lf 1130538762373087342) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552868493) (lf 3490135) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987297813) (lf 105564659515436) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 136353669840980) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171752) (lf 1153003977374351372) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 117110136283283) (lf 3473791) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056347) (lf 16644669516) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 1130531059751780372) (lf 1827027) (lf 1827027)) (node (lf 140204310421687) (lf 1153012774138593302) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 303139) (lf 918828892922937388) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 7084360466799689891884) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 138004547862584) (lf 1990887) (lf 1990887)) (node (lf 141304359002337) (lf 134148203872312) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 9076897092324469669996) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 9371756716550672252944) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 1117002670965063734) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930667) (lf 7305586267904576503816) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956875) (lf 3514795) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508519) (lf 117659421818926) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 1130494775062216712) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329300533) (lf 1071933684510752780) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10256777044239291965458) (lf 10603749406) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564735) (lf 138553498501216) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1062934734277804054) (lf 8389369933) (lf 8389369933)) (node (lf 1153058410315284712) (lf 1153051257046138902) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12148121765) (lf 1008906383028650038) (lf 12148121765) (lf 12148121765)) (node (lf 12027736550504451858498) (lf 7896071249239915102252) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693605) (lf 140754334285892) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 107758045757508) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1071965570347958342) (lf 1597575)) (node (lf 127005875364007) (lf 123156241973344) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 8264961095818015064110) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 127553751547992) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490069641) (lf 3178821) (lf 13490069641) (lf 13490069641)) (node (lf 131403384938639) (lf 9298077826646756917264) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770662473870) (lf 9298113881832055013440) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1135037413930598572) (lf 8707745983091911983112) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1225023080250834952) (lf 3211631) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1107989974220062870) (lf 116560447045686) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 999917328870719638) (lf 137998104985612) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664330421) (lf 78071231807502) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1237129) (lf 14227767331) (lf 1237129) (lf 1237129)) (node (lf 1581121) (lf 7379508364282998194206) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 1130537657895387172) (lf 14967038111) (lf 14967038111)) (node (lf 141304224719085) (lf 140748628885542) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630814725) (lf 3326231) (lf 1071984262045827152) (lf 4630814725)) (node (lf 7181017131) (lf 16644177936) (lf 7181017131) (lf 7181017131)) (node (lf 128106595131529) (lf 963865985285799982) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 140754334580840) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 3391821) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308936883) (lf 109961766567966) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 1144050658216755272) (lf 14430150867) (lf 14430150867)) (node (lf 17114718443) (lf 1062924286098604040) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 112163608428616) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 140754333843470) (lf 761883) (lf 761883)) (node (lf 13798700558169410289718) (lf 81369766690836) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14966841503) (lf 16912449603) (lf 14966841503) (lf 14966841503)) (node (lf 1663171) (lf 918821192918990878) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 1130538757541249062) (lf 942181) (lf 942181)) (node (lf 141304358953199) (lf 107757508788280) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4764803079) (lf 3260711) (lf 140753058463832) (lf 4764803079)) (node (lf 11068532857727317475340) (lf 9371720687753653223440) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 42336231399437) (lf 918833287546896436) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016073) (lf 140754334679156) (lf 16712016073) (lf 16712016073))) (node (node (lf 7527046280383705464964) (lf 3277145) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702859460773) (lf 117659287601196) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726246480931749908) (lf 9298167937122211463254) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657386792527921232) (lf 882782497342423052) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 117110136283269) (lf 10939924496) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575917) (lf 123159530176596) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1130537656821645332) (lf 1728715) (lf 1728715)) (node (lf 135805189939383) (lf 1153029266813255702) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351843) (lf 864786790262095907) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 810742498443296812) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 17181139000) (lf 1925315) (lf 1925315)) (node (lf 141304358772929) (lf 17180590136) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122313) (lf 3178809) (lf 1122313) (lf 1122313)) (node (lf 34637770711055) (lf 819734304535265296) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062962225558880396) (lf 963870383332311094) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722662957) (lf 738665111048454152) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 96217938911371) (lf 3228003) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258007) (lf 138550143057966) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254343) (lf 85221278613512) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 1062926485121859596) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282159251) (lf 11678277678) (lf 12282159251) (lf 12282159251)) (node (lf 8523358271) (lf 17046683760) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 1130538756467507222) (lf 14832804045) (lf 14832804045)) (node (lf 140754200461544) (lf 882795692287361060) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 15369412773) (lf 900825489529700416) (lf 15369412773) (lf 15369412773)) (node (lf 12027736550504384708614) (lf 9298059827641410191404) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 107598678076773038304034852) (lf 1130531063107223622) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3326211) (lf 1098986069003206724) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p36852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c0ef848f09120ef401080af18e20a6420187f107e236be2bf848098e3184c02981df1b6236bc1378205058e053c26684d522063ec4860856885333ebc6d88fad0ce63d0a135c61300a6077c6d88daf00ae0a64148810305463c64102813d058e0d640a7826b09aa3ec20a6c1b91f523e6c0cd8f331b6236bc1de810f00ae13e428c8513031a05347d08401091215a48808c7109aa3ec430783f107d6004c2bd810d1e470a9c0e94f118e321dea16fc361074d09ae307805304d60b7c1024f079e460c2418783150c820ef435c81170102016403f8057001200040cd818d030a10347a08f111e4a3c1c11582231e4241fc7864f418c8207841de810f00ae0024000829509121244086822b044606b405784491e8241447c68f451faa40fc83fc61b218d3d060878f409e87179c370907e9e8300240008f411efa372c7e885f106b2186432683af121a0ac43fa825321e93d067a08d531b26215c7094f41801200041ac83af0562094c13986731e863d047c4903d059e17dc19281f5220f3c744404f438c32441c2f386e120fe3d0c42b8f8aa0ff186400580090cca1b3c2f585c920fe193a883c009000217a4307864d121a243c3fa87f9109e220c0f983251e620b4c7c74f23822e020402c80571e464372882c7f911be14c20a7c0070002053c19250f5909e07ca86dc5fd0016000426982cf07aa436c19247d38f161f4a865c92311051ae608b805b00be1ae47b082ef00b6017402c80571eaa43dc86e46b985de045c040805d00be016402b86b91e2e3e8c14a81e1044218ec31a82230336407c80d8f831f92215c79d4f198776077c02980289e0b12fc2b44857859e215a0a7c14f106a220242bc009000218642f88f048d73215c17781170102043c02e805900fe015c1de86b921ba3e846d78f0f1b6206e40868489091e066c00980211e663e6c7d4819909f2144c200856922020fc43028613046d1ae686582ef022e043c02e805900ae36bc7878db103720a641488489091e1ae40cc813d027e0d642b483af1e311ae602e811700b2432c42b8f0f010209e47d0819b1e663e6c7d4829d1f5e123c2448db11b5e0ef427c851b0a2610047d98569220244147d686b91f5618141f880531ef6096487a51058c1611d41f551038c1611d41f95101899a139c79782d31f6143ee2bf8568a197045c04080591e470024000819b052a3c1c78882970456088c7918f211e1a18648634f2f800e00047974835928220d248ec93f1239431e2f882cf1e0b19340fa88fb9e3a24323f8c61300a60fba35cc621001600242f586cf0cca193448587f111f624742e487330d71229647688a490af3c14177811700b6017402f805710ae3d8486e8f5490af045c040805d00be015c0cd90c71f4640640f082210c7618d4111901f10ae406a863c1170102043c02e805900ae43747878fa91e6606e40868021033213e40a6c4d3000e00040a64f2f829e432c2984f1d9282213a42bd0fb10ae134c7974f1b89f214c2782c2a705de045c02d805d00b23c1487b48578c3217bc0048001218e193405f891303e6200640088569e0b045c02e805f03363c6c78e8f051f453c7608b808100ba016402b800700020ef478e8f0f1e663ea414e84d31f5e43ec7d58633081a13e40a64f1d852e0a547918f071e3e134c11590fb1e413c6e1e18117021e017402c807f00ae110c2248401045636bc7878db10372123c2448199027e15a478cc1d30b723ed2782c08100be016414b82951e3a3c1478c84d321f608ac78d40b3835a02ca87fc10f03a543f626990fb801600042f786190c9a430c1ea414d8a6223744a08835029943e649188dea1ef3c2414a8f54a1eb0a8c56c50f38af643a6228847c908343a4420480f9082203c47785b0a1e315c45a550ef8f16088431d863f0fa543b60f08220a1d7071c55e50e992a223ba873c15502b600a2872c57f09dd438e46b85b0a1c3071456750df8f16168436587d0a1bb07843208220a1b722844a08880903f24d440f50c78c32431a48dc935123543663728722a197432c41a50d78f121ec286ac941114123464a888d090d3251c43448d7a11623c246ac8f711ad201e40388d4a1a72b3c0e28b3ca1a322944768854a19f160c24150cd8cbe1122865c94111b9432632f877c8f9b1e2c3e650c7801600042f783d3218b1934861c8a112822432611c37f0712308a860c6e7099542fe334869e929f253c36d50bd8c62198285dc6030e4a175c33050b98b961d8a85bc6370ec5253e4a78951124d24ae0af83e509ed2026404892aa16b42044a150b386420d3415050b183c607941ac50af88aa15a2856c78906e61a6c3d9509d86f24272855c809105a046a417d0a10745202e405882ea153225443cc94710f125be1df83c10ad125b64b7896d0051429e25e850ca14b0d845a550a3848a0dbc1ac50a1a116225284fc36f03ee09da84ec2b50609426e30783f0a133213484bc93f10b1226e4ad83a3101b203444d50958fe223ec2e450938f76255c43ac92d10e921c64a88870a12312fc278508f83fa08da846c6db0f3624a4845c947128942260d3837d074e06d4843c893210b2544420508392b2212647b8848a10325444a7507f921624fc47d43ab874e0ea64a7895111250cae1d5832b075116d60d3858d06fa06ca2d9c5b50a6e16ca83ec4570929) (ReplayFast.packedGroup 6 0x46e278dc3bd081a447478d51f78ee63e4a88ec4cd2239450e0ec805d011b18a48a1408b8116000404651f5887219828f9c3b300660f528ded1bd0d3947c631491e11f2144b617782f5225a47be28d8f4ea3db076431982110c4a3e343df866108021d8288ec4d109aa3dfc88e8f30a3d709341ac512d8c660ef4206876708721b947bf91e91f1d1d0689688a08e7b1d042e1873ca3d300cc8dd476980660f548dd84cd1f1e180c3b451e783b218ac108513583b20bd489a808aa3cb22c48e6820ea3c7206c44888b3227d189e1da862709fe0ff28f0c7711f25477e02881a2a3a30b1c1924fa380ae474473f807100da01bc7c18f4f1f46477c20f8f86a3bf3e1c1da8501238e0ff28eec9110c9947468e891db886e3e1a8d1d1a310c5476617a82d323af44048ca51d19f16474403e807b1ef63d3c7be861f05ea465489591c8a3a347447c1861d00ae47568db8088a3a724fc4088088a3a33e0c0178f311f0e18741da805722fa242c49f88a907fa14040cd8f4ea39f09c41338358a39b23b443043d38bba1b3206fc27501be117423c8f7f00660f4a8e5c011003217ac7c585ef04ea3dfc23c80dea39317ac32651c7a38219328e2c64d23870fec8e0d115121546fe017819b1e6146f62ee8722a3770ecc2fc91b989a20f528dbc81b112222cc1fd51b58f7e3e4a890c59703a50fe61da88af07f114961de843b2241148e29185570a4946ce25f8520a3631b9430785e6a35f068479851ad89a60f5284dc3bb213546ae02d8179000a02228d4c0330111469e024914ca34b0c048ca51a39122244c32451a1806200b476c519f876a0ff40ba82ed115d4676313850707f9466e8be805f23332444044919791da206218fc63d00e2103218ec31d068a0c7a886c1d7221946560ec918ca327076417b82112256193a42ec85d104f24d4413519183b2083c8c7d1330111463630f80650421462e0ec813505ea08440bc918990be0bb6491883a82bf07f40af82e985da0cf41745187834e1e142c5838b0f72420c0d951858b36100428e50df830e167c2904c4d8736437a5ebd185189a0d9c5eb518586c20d741af8be0a307154c2a683970f9d02063a680808e5b0df42c690da8e4f114424b46a78e5a173c39346a38d4e173435151818f0615dc05f90510d1609848bfc94910d724b443540b1893a1254058810c90df2274437517d8c3a19328bdc76d1f2545e611d828aa2ef184c102517589c615a28b9c0a901b545c63728724a2df1b943078724a2db0e4c18b516b8bca00a28b4c5cb0b9a1b327eacfd11faa1b3c7e95167a06a40c43679032a1270a2c3c29092a2cb224448951638c1642fa7d1c61d0c3e3e8a8b0c0a90219457e05480de8fd31e2c3c487e88ed31b9439447658eca175c3b4515d83c2456e31f8220a2b30eec2bc857b07e5455e4ad888f867222744475155898e167c28e515392aa21f649e887ca2a318dc3df8762a29f1d8c3b083150a3d453605480dca29706b406e514989821bc2498c9411261451e0f18247005145163df86cca253017c894514385ee08428a0c01d0bcd44fe31583fb876a0fea14dc29b0f8a1b3289ec3b500d20ff289dc8531267248c499513985760d6289bc1e10c76179a89ac2112267425c40851318b2e125a897c087109f213c896c941102544ae84b890a919323b44645129876a0fec893c087224b22a449f8810a24710d420d8cfc9abf376c1678d5ea243011c1f8511f8bce1e343758568a23b01441f8494586f60e8a402c945100a23c42d7511b86c21e5a88cc3b307a5445e1da83f6a22b24fc45451138aaa159c23e41f383ae07ca3cbc7830f2d1e563c18794a2231e0c1b28796a21f1e348874851876617bc21383d2903f207c428510f8dce15a2886c2cf0be200ec0fa510b8bde10ac326510983b2019417a820f22030c9442c893f10fd43f638f87aea1ef061c2cf81c081cb16941ce87d081c3038400980e4a1eb12a408d50db9f5a16ba863c57f07ae11f2860c78b0b3a1d743e7508d87221e2c3a187dd0f9d0b7e1bd82dea0ff1c6c38485e6a0a30d9c345879a9f930d842b885891f5f16c47d6c3a708df23d447b889888d711ac29d846e9ed715b429785aa9eb31e242c087110f653d162bb868121193d0e1c887d08a1b14347a0c80710891ec62c187b09e77115c3c785a10d7e1f441a386729e671e243d787b10dca18242f34f1780a20fb23fac8130fe7003c3fa87f29e1f1e2c3a187cf0aae1bc2783c5b10f7620de84088ee8ffb0e6c3e946b98c0a0faa0a6c5f103e5002608b805b00be05340048f6081030e5c3e64009829a1ae408b808100b6017402c8f091eaa43dc11582231e9e00242488f6a8ff31ff441b40099ed218642f88f59021e0024000864d121a243c3fa87f9109e220c0f9832704a6215e1cf82b0829b045c040805d00be016402b80090002053478b8fa3052a0784115901b10ae407c31d8221062a088c7e490211f06186c2f8864d121a1fd442781f5059e066c79d48578456406c0cd8f3b1f92215c1118f8298e3138427385688533169c0e9426b8e7e16fc326414d9e0e1ae408b808100ba016478781b91f523e6c0cd8f33077a043c05a8057029a09ac7d58633081a10e47d090db04623dea135c4911f5e015c42b90fd1ef63e8414c826b02190a662488faf21fa3e8442b8f7b0c26)) (q (ReplayFast.packedGroup 6 0x4816177831106160c948e782c701b600840b051d1899a05541eb8535005245342d380ad0936168c0e951b5827615a28bdc81911da221440d8891122605e432691c90bd217b47c58f8f0dca3e4c3b6879f0ece47443924c31903223b4442881b1122244c0bc864501be01f41de8641081a11240f08f7d1b2636440d18051116618647c68297091a121c8ad82ef064a0c9c163839f186245d48da86cd22f617343bf83f302c204ec2b4857b0b061faa8bdc3d30ec145d6274917498631b94275860f22f61ca2459c05102f219348e485e90bda3e2c7c786e509d646c41f9868f22f61c8a06fce7f1efa3e0c02f80df1e9e22cc8df40df9cfe3e0c02f81790c8a111c7c392150a023dec06f8c31052a490a41fc2f9107e09ae30d826a87ab0ecc1ea519f83b20842450c1d90c3e487a3b4c66d2409037e13c81790c3a0ed473f805f07fa22a449f881111562504450808b0112043c01580052342467c06f81af01da1da2921c297093149061b88358a4130a5c7d151e583b2482414191e4a39704440434fa380f2078418a915a81bf043c73f81790032472c06f8fa2a3a30bbc8e848b3903622444598179247f18741fd426b922624ec135483f9122206c41f91aaa47b17b48be523b805e022291cc103005146fe8df8088a46f14041fe51c38c3a470a912c66b0ad1459640d91650c9547de8b2881aa3e31b2c3fe51ef8e8202228f1c51723c547862478568a35f0ef403d851b081923f635d85c9123e250447e518b80ca462a7c4c57f09e105e67c4823523e23dec7be91af077a05e42078f891cfe01748f7801100f63d3c17a91e11f2218a47c38503085a47e48c58f7f1f1e3cc430284eb07e147867c491e1244947be73f91f11ef63df47c491af0c660ef40bc840f1b26364420684f923de166c8fb8f8f23f23e4428d85111f0e10b47bf8605034648d602883f107de13a424e51f79f1247dc912ce7f1f1246bc0bc8f87085a47d47bf51f980ba18a48fc4f078b163c1a8f8c22b1f1147b61699100a35f3e0c0bc8f891f0e1084912449d88a215a224cc4990ab21272880c2f722020232490c93f1045221e49a89209077462c8d743f992a2221c19c41799f120fe40bc807d1ef601dc78680711cfe01ec7a780570022007c7be91ed23e220ea906c65b0bcd20ee7c382f503b244d4108810f0222216442f8ed9127e248c408887f1076022419391ab000a00cc1cf850302e63dfc7c881af0c0a10e41f784770ee248a40e951ed9ef63df47a782f5241a18a47c88f8723ea3dfc0198089102620644a088ed114221848dd8f8f1f26180c37291eca3eb18cc8fa520d85ea0764319821110b224fc4088089006648320bcc3f902f23e22149c29306b148ce0988276a463135429852298b2e16ea0bccf83245201bc7bd862b1efa01b47a782f5076a015c0bc52158a024852917c6010cd21a82914ce7f1f06015c91480791ef6066c798922d805e474a90ac3b5242948ae1b882e2a4533e0c7a78f7d076a015c7c3850104563dec90ac62b242a489e17a91e687f33e241fc9225846a39fa8fcc08d0dc61cfc8fc886289ef1d4c18e44f389e6153c27b51fb80d247ea0bccf870a020ff44578923107605e409a91aea4331d4c291521787760fc290ad1cd07f9484e2af85590a394476450894100d244723b4d1611e19170649f883887f33e247be921307f2485431983bd0ed217042de822b1ef60174044881911da218404682111f2247bc3b7840d1f1e10e42fc8f7ea42748643b483f9244a3d3c90b8f91242a022440c88ed10c202349095217a42a18cc1de85c10b7a146c20684391efe17e47c786e50ece0bbc18a8f7b00ba485a912c76907f2485402d8089103223b443092212425488e17c873ea44317042de921f85ea0842907c3bb009a483a90ec2790d750fe61fc8f82a3f7189c8e6808c9e37114424d47698ed23df2046c1d901191da63b4865b0cbe19541158f7b03b201748fd8f83077a10348f792150112204c40d88191282224447688a111c6218410886291f221dbc7c38f1b1f1d485690a91a0a3df0bdc17a91ef1f2147ee1158f7b00ba1da48f08f9123f6218c44888b324023e1a46ec8a109a6250446e85348d1b1994346521b826a05e23b4c76924330174909c22b1ef51da63b48f9104563dec90991a12431484e1158f7b24263e0c3b48f91242a48668c791fb8c5207648fd5217a31e084290ac633077a364c6c8802b006600bc7bf8f310c0a10e41f783f108ee11cc20684e32415484e02f87691f2208ac7bd92111e9e46fc02f822b23a63dea908c3b5060246748f391cda39a22c2907c47907dd44b602d80888ed308ac7bd83f91f061da41de86311b263644015803323423dfc3028439081a0fbc288851708ee11cc2b447699efa3e1c02e8089102620644a088ed11422184442912d00ba07643188211064a17141638769241b3dfc8fac60523e9478e288856887f308ac7bd805d1f0e478c7be805d07f1482e2cd856887f3022400283f9237e3d3a1fcc05d05ea14040bc883b12460fe28e9d13f23a622a2904c62307f5481e02480dca40b0a4413480af04a1480e3a185e6a403017c31351ff85de08828fec30b06220d628fdc21105ee3df28fcc891127546e64a088fd0b914476455913e84cf012409880ab04ce036a78dc6331e3610e47bf83b30066) (q (ReplayFast.packedGroup 6 0x239a446c94711191fde4a387f6917f251c45f48b792a222da43dc95110f523a64918936911724d444548c7926a231a444c941111120764a0881c8ccf245c33348e7922a199a316c9090c5917fe48385fe8b9324142e448e59206172245dc9010b9122e647f85c88a9723ac2a548b791ca152a45ac8e90a952236473854a889f22ec227488b916e113a444c8b5089d219645c844e8673223419c480391160ce23fbc8890671090e43282428083200c020400f8fee003a3fdc7fb001d1ffe3ff800e9f17177434f4f8780d2479a18fc3bd063d3e0e21092009eff077c8bb4f7d8f1a45227bdc069227d3d3e0d490f68f631e243d84f1787763c5a7a1c78b1e851f461dd91028d730eec35c41438356050a378c78d0de109460f182508f971e2c3e547cf8f161f3a3d7c78b0fa108160ef820487db0eec1f643f387760fca339c78f0ce51eb63c487ae8f571e243d644cb8f121eaa206c3bd08190b160f282c487830f0426541c1835207023d9c7890f650fbe1dd83ee87d70eec1f54f318b4247c2786c63d235d3b661cb90c081cb1e2c0724e7f80fa43723f8c3bb0fe1364e2c190ac9b23187c41c493f869a0d1c18c43f78c3a0ed48e383f6927712fc28e491382fa00a241cc42b107105e63f687110fd50016002819f02f11e9e3d287ea8423187c0ec87a70421238e2a8849a90c7011c1de860f0a4a0fbc27384e1093905e649d8178825304a4086483b8d9e191a1f8c06503b2486c8c4918c82f300147a78f7b00ca0fc40bc861f1efa218c2078f8710760ef449f800490c73e1c7a783f1077a00140bc8f7d12763dec0ec861f05ea4634431889111c6244c885864d1efe17a421d8525099a14c449fc4f90a060c7c7c8493b8452001206fc03d01bd237e30d87a72349236e334869c919b182c90748b383720432454c89110c50fc600281a107e1220e228848090b344ac325483f8cd241f23fec59d0ff90fc67c181791f0e107c798861d076a001441f8f4f0a020ff4454893f11b614c426684d509a63e3c7bf860f0776011c05083f0907f067c0024839807a442c86180de903302343d3d12b0c9919c68e0864a8a6b166c290430f8b460c2e2288494800b39fc0bc91db00090c2626c826b91e208864a388cc829f04ac08640df876617bc8d6400581be13e473f81790612001402b805d00b601647bd8f4f1e1a0784320851b052a3e4411082ef032e09ac448881b0116043c00491611db10016187819b061205e4322800500fa08da002c0df02f23e1c7be83091cfe3d3c1858f910a6a18f42888517061e0ef46c98d91000a053c30c861f1f1a3dec14b82210ea61d7436686710cde47f42b48f93075e1e9c3f3414f82f2053c4598f7e800b0c240bc8e7f1f0e3d3c1858f910c7a037c27c890b121e244449f892311da20e442c88df103222842998089011646ac7bd85a7000a043c177822102ea0a9c3b4c1af03a514d60bc86450623078411b430f9efa0c247c38e7f02f2037c27c8f312476206c40c889111da238c489893b10c248c42998f8f0b4e068c28d851900f63e4430d808d04d619348e48f7b05de16fc7c581e10c82088441f82a70ffa3e4c3cf87ea86133e1c73f817901be13e43228f83088e0ed430e805f07fa053c45888a91efe23b449f8911102219348e480890bd23e2c90791a081e70ed491b40df81e6066c06f414f8066466488540df9cfe053c7bd805d02f2187c06f8f7d1e6248ec40c88ed10c202347c8863d22f5053e06f80f300f60ef473f81790c8a364c6c881e10c82103422483111f22186c29a80591e1a0a54247848904420c3c184814f1e6204dc028917500521da405489111db223b400488190115053e07980df0c8201ec0f08e7f0a6a0164786829504420c2418782ef077a1224247817906223e4430d8645081a11247be8d931b22053c3b4890f1222248c476888310320c9404582d300123e3c76c860f1862013423b83f28ed305e46c98d910c9a47242f68f8b1f263e3c3b4879f18620d6423a82730d45053e6c98d91099a053c1698c711f1d14d60798e7f237e05e41888f910c36191406f80f300f60ef4320840d08923e1c40d8891122624ec32691c90b7e3e2c29a883f83c20a5c33482210d9a0bbc3da873a8a6b05e47c8861b122619342f68f8f23923e2c2f485bf1276238c6c98d911f260ec43cf8535107e1fac2cb85b91862114422b869c9863443c2b4813f099520fe0f087b50b421cec3fe91fe8a6b1e7c26684e709c20f5c29a869d0b4e19ac3f585a10ad10c460bc80df01e6190473f8f7d1f46482414a8f8d1e1a186402c917b237d03ce7c38e7f1efa05e43228f4f06163e4407982368617140c41f40f382f2191406f807d077a1904206844903c239fc7a7805b1b263644618923b0112022c79891a1021e099c07988b30c323e3414b915b06220c2c8fe91cf075e0ac2411c2a301b503ce487892311be220c485893f104639fc7c38f7d1862022c0878f4f00b602248d08003005648ec79881790c8a037c03e83bd0c82103422481e11b26364490f921523a248148ad8279052a0a8c1538f0d01b603cc05681af2242126a8e8c4eb23a20ec43bf521f80fa078414b848d090e456c8ba9204a42b099c46f888300fa0ef4320840d03c248548fe9205075e474290ac07d03c2456c3b282950546168406d80ad0935) (ReplayFast.packedGroup 6 0x490c0268049209640547a686d321fa23ec01e448f84ae41a454a8f970be2123c8398619248a3b2c0448e49a32e477254ac48f248a3b2c7248f2900b202247248a951e513926091804b1c912a569228ecb00b2095c83490731022425c1118fbb10bb0a0c876448f915a40bc12b906920e649147658e4f1c9600040158003006200cc0178f97202a3d348258a951c9a123c79482231f760a0c078885d21d9123e30980a900ee3c6409d8489091e20548ba91f09c9b491476581151c923ca254ad04b04ae41a401592451d9600c47cb8033202a00bc7a68a9520ee17b408790730c321b4c3258911232e022a54ac61309d60b841f980d7040922b6839825720d218649228ecb07ea017c54a810f225200ac019901520961b4c22388ac952b2a54026804b009240547cb8f4d20e6095c83492451d96017c30c927304ae41a42f78855007a3f9a54ad227248a3b2c54a80311f2e392613691728ce318643384a9584ae41a49228ecb00be41cc30c91d4916701448ad488f8c0a49aa40ac48923c1188e09191728a33231c40a44e785a24a22178c6030ee6198212bd26f04ae412a140c5fd2231095e839822b1f7618947f382311f2e491476588b31e0200b493e8e491c9e392c72681170c4649dc9428087226a3ca4817881310223dd403b90d51e3a425c7c89287041e467c28c85130912405413e828105e215a4302856b1e8a3d3416781ef03ea095c2fd888f20ee2534273879d0d72160c0958a94a51317ec0fa4623881e491476588b31e0200b493e9073022e021c40990d5250e188c80a52878bfa4482311c439205e188c942c02d022e44a2941c15d05cd4a062298672a4ff0aec18d5107a20e0c9293ed2451d9601741158fbaa37f46fc40848b3a48a3b2c825927920e608ac7dd8625248a3b2c02e82311f2e00c47f3904b24ee3ca409280a924fa0224408909724d23dd403988b2a4fb49147658279128149ee9228ecb24f310cc83052778c4a017408a8283010e44cc1075275a02a4914765842d20c149ce45883faa4e3029414180f0a4df41849228ecb0866412a936c463209549ae21c83ee8c8f191c88c403d807a0b3c0fa526980ca0bd48cf5267807e10540fa88fb22f9499615d83930635498e2a68520a4c30574848525f8302050a92ec4bf2415496e2bf8882a4b300fc2fe9257059e229c40081f4a4af134c1ea5255a37e2132929c2cf221a441c19452498c5e1982922d2452491493e0798501220b44144575245a49e06847a68235045e41a47f38f970c3e443447d9244a4a307d47cb524fa0964184218823520d149362cd8f1aa4970ec483c524984523eea923c26d01b549161178f970be219328c9c84d03e943b630f820e890b017491d447f88fe154424243d1807a0f42456c61d08360fec4569115118e242c8c9429f853e18ec87652438052063c0865103a20600e291ec4c90dda050a8fcc13502e5445e8fc911681e7019c07952378e06179a91ac8ef0b5d48c62d7888d11e1489e1fa8498a4430aec171521f85863df290dc24d0bcd48562ab855f093548462ae8567092d483e27583f2a38b18742f791c4a413175434e52058b460702323d0c30c8d479622e91e4a403118442843d189a60f428ffc45108f547f61cb8358a3f343e445751f188ee0fca8f6c57d0995479e7c69228a3cb13341f951dba1f214ca46ec0651141037e46e80de87e30c0428183f091bf17bc46f51d18af213ba8e6d1c70c9d19c61fd86d30ce1471e48591bfa22a3dea8d8c5eb0daa192a8d7c5ef0421055e0ab8142a1bb17b43264039807243728c9c4b70c9611748c951ad8b4646861ca81c0a33b0cec1904827904e03c28cdc047233318141f751938bd20fba8c8c2f521dd463624d8451230302b406e4aa994fe05bc5544827904e003a8bdc57f09de157c23e465187de0fb430784f08c9f19442de864ea2ef182c441515b89d6426a8a7ccb502de31da8a4c0711f2144fe0d084f0a25716940e04d8f88aa02ca6c6cd8d1b1e15a2859c393216544862319118a207430c87e5101a10a06ca87ec5ef0c9543de31c840ca1df3dec875d1cd1f0d43762318850a1831dfc372877ca15b182c1f7509d8aae157c24b507d88b200a27c6c54d1f1941462cb87269f2719042064f918c6610327c7c0ef0fe53e362a88496986325bc6184f45877648d24a8c63f229d218e21d8862928f187c8c9494180ba464249ec423233524de3c18f449033187c40c49358c464792496c05d220124ae1b39180924707848774917883e48f248ac2f723f1242602e91ec920f01949104905877646c2481c069242124061da919c91ff01a4913414d83ae053247bc78320a123d63c490fc91db074487548eb8afe24aa0d8c1a7036106d60d381b48f3b1e0c3ce41f183ae07c20f7c1d703dd07d60eb81f4879f0ecc1e743d187660f4244ec323213906de0d381b68367069c0d9420d83b208321fec3b507f9083e0ec820e8f6f1e143db47bd8f0a1ef23dcc7850f711e663c1879887ff0ed41ff479b8f061e6a3ddc7850f75037e21580de909722744254831913a20c245ac8f71169230e47b88f4912323dc46147ff91221ffa410c8911041206e448881a90cb23b443247fb91da1fea470c8ed11c122c647688b0907b23b441e4667925a199a460c92d118120b6496882c8c5b24f431648e7928e)))) (q (q (ReplayFast.packedGroup 6 0x22d44ac4fbb8e721ee246ac8d512b13e5e448894a92932524460846c9eeb13c42768f5380a242b27a6c6090e4a177434e4ecb82c61cbc18d4e85817e03b40da90f51cef20b44234e759d9639dc03480671ce939de7658e8500ca39da765c05b00ba017c7a94e4f80ba10843158089224a0ff2542c43d229120d627382d1220d200e30186052025030e01f84e721a246ea01ec8351006030c01e92451d96393c725849309162a140158031006600bc7cb90151e9a181c8ba9216950b00f40618491205e4914765904b083a2a1241ac40f150a200c9228ecb006220d2780c7290e460aec9204a859006030c1158fbb150a00f49228ecb0922474c8174a85807a030c9228a851d95200e061803d248a3b2c4018a8580be2a12401c0c3007a2a14834861d248a3b2c2118803005600cc80a802f1e9a00b478083fb248a3b2c83484230c3a22c44888f751f2e184c83490dd20ee0b841368204900749147659069084618748db8802853f01d414f4803a48a0224765414d8be200c440988111e3a425c0a681f521da0d8c11d88029eeb491476590691eea40bc7c7c4230c3a017c01891d49eeb030c248803c9e5344a404448038c3e0174876919f056a0e04145887510053926255911c952b16643e74a85892240ba450c03309d347bc8dd448f837206620f7c61f2215030e54a8fe7150a49147658f2900b207bc80a803309d2021c408909710263c7486a848f1f76030c7ba82f51142241c1069069223209e48f8813124da3c02061c19b01852a561cf8fe7150a49147658f2900b207bc80a803309d2021c40b90cb0186123c7dd819b1eea0bd419344e99e5249142748eca950b07bc93a427f8be200c430f80591026204478e9097029a07d4876919f056a0d8c13d827f103b0fe4433826083df3ca49228ecb2096045493d81ee89d3045482541efa39607bc274906883df204488a81ef1e02030c028848f1f7600f47278e4b0c0a412c93d8f7b205e10e4935921708e612348ba44e99022425c2478fbb248a3b2c79480590c3e13a20f7c0c300a2123c7dd8f29248a3b2c0f790690c3e20748ad90770bda418421b8e4904ad20762478fbb248a3b2c0f790690c3e3ca420782571022425c02c84e9a33e3f9c2478fbb01860bd40cd8f7483df3ca49228ecb022200b42478fbb00b241840f7902f0c5610842749127152913a60618605016a014490b83ef09d22a1424040c584ae204c40e80c4950b1814061805108a20fba0f7c605018601449358451018618140288439242e13a493580b50901030e2478fbb248a3b2c7948059007a393c7258f4d005e3f9c0f7810f0106204c4088817150a435449090cb1eea030c2de862b0c3e40bc834807b20c2054480a8605087243dc24684870a2615a47c78f01014a03c41058231064a0b3c7cb4f8f809a11dc1f74151805e10b492b40c3a48a3b2c7a68fe7018641a40a89015209610a48309259106b08c47cb41519e9a4914765802f1e523f9c0f78059021e020c40880c320d208c47cb88131e3a00f427390770c5e445483c40c39fce49147658f2900b23d3401781ef021e020c40b90cb10263c748868f971f1e405402986132096054419482c7018608120a8c1ef02623ca47a68fe7091e3eec9228ecb03de0164017810f0106204484b919f10263c748868f971f1e4054191861300a620d440e8f01014a03148f281509f1f412c9228ecb1e9a00bc794805903de043c041881321aa00e40988f00950b20442e090971026076493482f5026a17141068f8f23f107be9258f4d248a3b2c7f3848f1f7600bc7948059150a16f482581150106204c4088f1d212e083c13c82b104a6030c0f78f96818749147658f4d005e3ca402c81150106204c40e825304da3c0405280c2a3c3224c1d341ef859e07ba542d04b248a3b2c93c8fe7091e3eec9228ecb1e9a00bc7948059022a020c408909710263c748f0906923e209e4106911521aa3dec817906124ae405421c8a8504620c8c92851f1856208c412981f31f2d47869228ecb1e9a00bc2478fbb1e52016408a8083232e244430f84350c99447688e91189c9b184c7265079952a0bc483c4a95a48a3b2c02c8439081e2a528eec8d30a11472e922808b1d9541ce309805307e51ba644a83a4891f123c1159068891f3ca49228ecb0dd2123c9228ecb00b2088c7cb88ad80620222374c6e904463e5a374d2451d96123c01e8297248a3b2c79480590c7617c401888131e3a07d41638fe709ce41dc8868f4d115a40bc73f807d077a465c488864523961b341cb90610c9e41cc87b84490c1e44dc374819b0635472e2e685dd007a121c2469197122219149228e4f1c964184327907321ee1124028917507e61cac2c1856922cb04ec1e05073a096205c87c881321aa13e42008533094e21444599014915b204488a9245115a3b2a7a2c5dd0b9a1ca2456c423247d095e0168059239500f601e9197122222b412b906920e6193c369904a807b22b401e8f01248a3b2c7a291298012022a7a2c8ad248a3b2c01e8f01005a0222726c053242d2a561fd902e91f700b430c81170da6459404348ada48a3b2c12b848f20d100f612b9069248a3b2c01e848f886e418201ecfe7248a3b2c24780591e5202a402e8fbb03c2016c7ba805704ae41a454a8f970be222b481783bd20e6186409282951cfe) (ReplayFast.packedGroup 6 0x9fc78e90971c66139c04691f51c8a1dbc72545bd835606b40f0807d005112d60a69210825f025c6cc8ded0bfa00fc2aa856708f6053469c80391a4e06b42de810f025e342c2148059010e12d4409825321aa038c0248d5902a2388a2dec5550ace11ec6f6814d1a72025c6cc80391a4e04a48a582530086342c08a842900b212d62fe803f225e07ca0a6c14d0072349c092814f00ea36dc70080391a4e04940a7806b1a16025c6cc803100e635dc9828e22829f159c2ae81ad0352043414e8494829b00e46938125025206b40d4807705460432094c5670aaa06b407080db009a11ea04bc0391a4e159c0d58555035a012c04b8f190251025e04b85670aba125c01c8d27009606b40929246825311ec13680e2812f01ec03b80711a16015c69c81151aee04a404b8db7046238cc30f91351ba904a6463812900e2380420c8e22825300e4693804b03be06ac0d68f1900520ef46f684111c01025e2b3855d012e01d42de40978072349c02581df0ace06ac2ae81ad00520ef424b80391a4e06b402585550ace06ac78c847b0246452a01cc14d141a00e41118db68073053401c82311c6500e60948d0b022e00b402e8087102643540a680971a72159c2aa80b5090206ac0d68645007237b478c87f100ee111a0a6c1291a1600b408b809719d206946cc84b51c6610d42f8814f1b6e017447d814d010d053e04b8d39035a06a403a8295029d12d625a822b1b6d12d66cc84b51bda200c506c129118f4c2468548038252342c02e802d022e025c69c808710224454401812b1465200e21c8f7b1c0112d60948d0b005a045c2149287114e08ac40d8db700ba021a094c0971a72159c2aa80b509021574094829d052a39046db8495100637b469a86250da6095e2139102812f025c2b38555016a120412b8d0b0aba039c24b88031bda118c08981a9081e10f471980391146231c25a85a71ca20ec467740978ace155405a848104ae342c2ae80e7092e200c6f6846300e20ef408981ab035a283401480971a6b08d47194097884e025c5194a0d941a08d42138e32900701c402392ff0876174c1f745bd80fa125a12bcdd50b7a00b40d59309044608ac12b8d991c66204c2f890d51e3a07d494384e7221a0b1c6f68e451ab2014427581608b7b4c2412b9133014a01646db85bd1aee076401682571026204486a8f1d222a3dec7008d35233e46542e28e330fe604d46ac8dd5100608c46cc48038ace155405a8481250e139c6f6880300a249aa69ac2f51ba916f66db802d00b24c2412b88131022435488a8f7b1c0216f484b919f05de34d22dec5bd0c3e18a47198e4b1e1a10e48908deca61310cc7114d359022445402c81ab03523dec700807b0332146c01e808d1ba9348e2c981b4825306b40d4806b025134662f5864a99df04cc0e9486b90d6225a675ccef19d604440898cfe99d733ac08a8d2299df33bc68c81171a694c1e0d481d2a60b140472753038ba2174c0145301831a1d4c18d52ff835606b41dd804700514bf63ea87aca5f71c0c378504b8b26412a40fc18d0345031e40f80c6a5a7013c96952f99026020a794c02d1e514bde02f83fca26f19a489b52f587760ef422252f38cd21eba8b5c61b0c99178e0d581ad0bc645aa978c05f01114bbe2ea86a4a5db13fc72752eb881e022a974c467085e4462973d1190e82021a972c58d25914b8e1de849ea5c30df41d248f58b020dc447a510589fe441431352df82ba068a96ec52f15254b6e305860909d94b662cf8753032e1482337c78f0cde15a296bc3db08914b5625f84eea5a70b8495b52d18e161c742f352cf8bae172c39452cd8b66046c418c83111f14b2e2af85590a414b260da8263908216ba12fc263065a097a963d081210a0e2c94681b50d52039c24f52c5897e166c20091850a3e1cbc0b19186a5870e3c1ce87eca58310a42138ec6a023400c751843520214afe07c840b09314af61af9250a57719143bd52b98c121a7c2ee872aa56f184410252b587364ace3a5859d0f9d4ac62cd81810a414abe3a58f30a55b01dc20652ab84260c72947c75d251d4aa662b832318ed06de0b180e7036d4a9e3f090d6a54b20342a552a38b321f6c950c39b0f5d4a7e4aa87b8a53b0ea43dc529b90e20a1294cc23b12554a5e2638142a52b102c393529386da435a948c6b325194a3e0c6831aa51b0e2c2c987ba99671a14659528b8d5224da944c45901654a16253894e87a7175c1e9527d8aee1e6a93dc13b24f31bac1e0527787f2219c12e52758e260b9243bc877051549ce2d08f42a4df1d343e74877909221da936c46d0a8216aa92bcf0d0931494611d826091ef15dc47b524b8fc2491638987aca487116407b80b2a48308748b6523f8ff62392913c37f0f7147e625586daa0d30d9437c87989253253c36d854120d224a2069c1e70cea09da066c0d3019947c635987ba819b033401451e585760b9a8eac5590901472e8508798a36f182c90b517f8746456e850879a9f2f3e5c2345153a2a61ee243ec15d09e1211643e8844a293183c1f75129a1021eea893c4c3028544960fb82e4a23b12fc28f51078812179a87ac14505d143b6359894ea1a3102c0c58522a0f312ac49b50779296230c2d5494f929e1eea834c8bf08d941868bf825ca0970e2c3dc902fa10606d280ac4bf09d9404e2a0846c9fcf)) (q (ReplayFast.packedGroup 6 0x4e9e2588b44a64b0dec146932505bd4e96101871705d14e8e3e08361074e2be4449908527391d5e1b7839705761e2c0d49357030a42c43a6875708ea07dc89282e302a605640ae8fa30ba21c8a855d0ab108d4e860be91269f47041c7d1539fa10e06ca9cecac7271a2da29cdcaf901da2b1a9ccc537036a2b1a9cbc2b307f10c0e19b827d06054d2e9a591a6a72b0e1c0da5393a1161e6a91cc1092471428e0d582bd21454b8e08292e2a72308040ac82e8a71f3ed47b782f51fb14e360768387268d4b561eb92d4a5370dec16f823b2536224a9b9c72305cd4d663a6877ca69b074c998c185248d4bd62bf93588f8f421c1d343bf877e2dd23e0c37b06fa2e5a2e6c18703a50efe1df8b0f16f217349b982b10f8e1d343e187c10ee207dc050823700ea074a7d1c101005101d67d1892300ea11d23e3d35703a517361df8b0f16f217343df87c70cb21c5c3bd47c796f22c3c1df85cd0f8e0ac26acc29f124601e40e04a218cbe1dea3e3c7c50f7e1e2c3e3865f06c24dac1d3889521164e143bd47c786de0aec18d831900f207dc892865f05c61c1c3e3819d25e91f1e31d81e11ab2179c124835904ee012404b45cd8f8e17442e985cd26991f2634c93308f8f0ac432f877f0e0e1df43e487c7260e28828e5c5a10f9d288631b836f0f1642c41b086f30d7e179c4f3896f05be15ac8e543bf96f2469c5108b79161e3cc41df81d286a70d3419f835324350efe626876d077e491c0ff819b05d14e2e1a6833f05c94b8e07f8028877f31343e089ad02160efc6bb845709350efe1df92e2a713066c1735387857e1bc2510c6cb16f1287e50f8a210bcd300e3418c02a70b1bcc38c87990aea2d7a9c1c79b27034d0c4a647fd8e961ff29a6c71726994dfe22b8672a6fb0af4014537b8b4a060c0e053798b4a4dde0cd81c0a6eb15fc1eb933909d90bee14282fb03614dce07281d29017202c44c53718abe12522b3c24b054104a62aa8567025212029b7c04d0891486e858921b06b12ea61be837917514dae1bd936aa6db15dc5a9536b86f2307a492c2bf06b123264648924a6d303b40da53678b9e172c3b35365a6560baa9b1c04d07e54d864868f1d03e14d7e37585e6a6bb039c0b19204a6b701ac23a535987ae11ea128c0af04a14d5e2d2839d0fa54d562ba86830f354d4e36385e6a67f15fc99f5351898213b29a7c24925014d363bf87790cb235da9a5c74d1e614d261bc882ea68f16440da534586fa06d2495c36111ee24ac4a68333268720341d35341849219ca99fc3d723fd4cf60b7933b8b2206ca99cc55f08f549f6340927ca66f0f5c99ac15d09e54cce397877aa6630f6430a532f87ae13ca996c5e72652087c18c532b869a09da994c7470ea2179a993c28b264b21c444953238b36126a990c4010a453a161c38e84a1db0e248764e498962392298fc05301b53c1e3c28f06938f106c4e34d198c3e346298ec05d01114bc621092f08ce3106c33852678bfa499a06fc42b01bd4c6e21591aea38b10548e251f1871247c28bbc45122ed429e2c490a69077186441d4d0b8b7a342a958c5ed22d528362fd8a0ca51f0e5c9475287898e4ac2892c36f2249121621b848490bb017442e4787806e4a1a333c7870ccd239e3c388e68487076c121488b876e222a444c3b71111113e1db844e90cb0edc432530d8b264c327ddc3851f754c662cb8f1aa62f165c89b4e4586e23912720c5a11c8147a62bd8882850300fc14041a58c6e0692834c57520d1240621691e880cf019c4805315905e4442923c5a3248d34d63078d348b7b0ef42de519b887e466a7c9c07d1f253dfe0298f7ea6270e2c84290810b264c340d9872f02c61482988c56f094e16c2987c80d05bd4c361c587b8a617058c880516d842645b27ddc58f1f754c262cc83970f9d4c0e1af83a0a4d7164c842908103660be43dc52478732042c0e0520f8c7a144420652038b1616ba8dec71909e145de8bb847ca35b4abc8d3c7ef189945060cb91aca26f15ec2dd450d8a1a06ca89ad0810f761edc2a282fd07f139de0da8e77023944be22885830d361202895c5af224320dc3dc50a78a52429a881c37f21d9438e2d2839d0f9d39462a6855710fb1c6443e4e4b830a0e5418b4e458e261eaa720c6c50e921f2a719c4ab0235388e3a587789c2b046c414882b210a22fc80981b49b33366424d4e0180a245d48db4ded8d361ec26eac6bf0bcd36de40781b49b33458403b84949aef1d249014475873a44aa238c47108ea15a26acc609226d34e601985ef1279048e09191a69a6b0144907483b8bd620ea693ca850b3610f43028525233615fc25f849c9a17181421c926b00fa485c7c88cef8afe114492e4ce98c1246f2506c2d703e9271e034867092db0f5c224485990b2083a49ac2f5042123ee38887ac918f067c290480380d224d22efc03f0bfa07ca00fc01f228112d62ae8349069e158c378879f0f9d09fe2f79118834b19a48a2414da1c61e6a097c6010d4104b60d581ad2605025e0d581ad0bbe178401440399c2a159c2ae814d092e00e404b82351c6610c47114039835a06ac01c8d27025e01341dd809700e200a421d814d1a7206a44e3812d025225b407682a313c1025e01c8d27025e01341dd814d1a72025c6cc8ce9034a342c018811500b212d42de8db71baa231c04388131022) (q (ReplayFast.packedGroup 6 0x7fc17282bb16460e0470a81c5158d24a69bd89e706e21eb42c18b5316e615ac3d5867515f22de4a008ae1017e24a270ac0ed1c295116840930ca6f74dec0af5419840e0c6289ac38910e244d29bdc1c526f62dcc57c940115c22ddc4f38ac727361684a0c87dd16e950661c381a707220da43c183670476161c7a188670d524e7414581e710e65064172537ba87a2be291fc15926f5082e1bf83a68413082c104923e86070e04840887b06060fe2a21c23b04b545ce0269172a8831d3418d543f84761e0c591838107f150f60e2908293cf279c0af543ba2c200448b9543988c20a02a1bc3890d660a2aa1ac57f08f550b62d18f1aa80f18f43b149e7838a279a642c381071232124f3c9e7285a26b44d892728b0f0e1c8428871036a0a2c2c39406a4e71f64a19927293cf07144f347f58fea02224f3c6f3285a50dc15d928f286a2ddc1b38b7313ce1a0c421908b0f2d50de3798af9158e50d45bb823b070e2c8c1b382fb16e6250c3418796a107420c5635435a8022b82128c25106b1506e317941a8a1b12f42c8850c925312ac1c486b3125150ce35f9432a483062492053dd8f12438c07285a50c6e4f7231dc63b0d9950ce36292d0a1072de41c3908316e54f263978163279150c6354928ca85f100c24c542d96e62de457c940d158d50ae26287450e0e4e1aa14d37f0bcd509e2289416a5431ff42ce87ef2541509636582a0a78f0e2c2c993c72519508e2488522a6b70aec18b406d80da4d6aa10c3c51fed507e7d19204a83b114424f541b8c621f4aa0cc2b30fed505e20094158b3612529b8c59b26e1504e3188762a8230f042b44dd58b4239046ea87aea81f16441c58fbb02de4f1aa06c3872105502e379877aa0fb168c7d181c10936060c83e540985761d3418c54078d521ebaa02c65f046d500e31b83d30ec55006155815f82be2cd29ffc72f0f794ff64228306a7f7103c326406f80de45720afc39f02bd420e359936921064a329fcc74d21c54fde2c791f0a7eb1d4c0cb831aa7bf427428f53c5a2761bfa03ac5a5073a01d29c5c3610f314dde3ae87d290ef1acc43b509f8a8a1ee20afc15f213e4e2c9c2837f021e0e9c449908521024ddc59182bb07264f129c5d38506fe0e9c9c58893057642144388b7315f22b849b486b304762b1c14382071c954e2e9c2837f0f0a0e9c449887116e62be45708b230d6608ec89a538586be2b8284fc2a3213d4dde8409384a207058c990509fa7be2dd438993911b26057c1bf81f7224a0ba49c581e5068a0aec15e89b115f22c8c5b98b530d6612ac84f86750db6440c493859327ea3e8c563509f96e6364c5a984ab15f20dc408787b3213e153405a914d27ea20a408d937727354fd6842908126d23eec5638f4f16d14fce2c98ac6a7e32be43598b72a7df066c923430386061eda9f6c59b1f254f4e38c815d05d14de631b876aa6570dbc99582e2a5e748bc3bf51838faa31322e8c7d50e9a460c3d6415f96f24f7c1b88b750e26057c9e9810f0faa39143d6854d0aaa160c9f692f302a605640e980e5073a4de433490b11f46174435052f385d20b9c306834525e61a829f6d3df16ea1c4c1b887d50f5a1554722815f27a6043c34b869103a60394871839d0c6e1d0c85889b10bcd4efe38b81ff05d14af695e835f10d24efa9f5c4030885331e2558cc6a6e34dc428f4e15895615cc70a53e980fe068a9f3c4570d7e19ca9f2c40108850bee84280ed05f6150c0da53e38b2242229f0c04d01b54f7e0af8b76a7bb25bc799537b83fa0ba26acc6750f3e09740f382e4922716949bd847512de244a03ac0751ab24d5a9edc71f265d4f662558fd8a7af0904356828aa7ab0d1c13b53d38f161e2467253d18b423c6a9e7c15905c51d5e397877882bf057c3ab810f2699057e3ab8361021e057c1bf83a71126420459193859f762da41dfd3b903a50d4e32f877e82bf043c3c882c7077e4e143ab836115c224ac5918379074e22548458b7916e61e2c1cd91ad189a16843658f310d0626c44d68b530fde1d0c3b687490f3611442b5857516be05740af84f109e6130c1f1923906a6127c7c982a0a79b100424c53cb878a11aa9e4d30d278f420c0d953c5a6622b1c2c98ecba61a3b2c0d953c38a9e157c24153c196463eec9dc8b68a743057415e93a0a77f22541d353bd82163c6a9ddc19f08ea074a9dcc187248d4ebe2338fbea3ab15348ea538585461d5e9b58af927720dfc3ab8361074e2254845810f275e4e1489281d306c20dfc1d3889521164e149c881e5068a0af41bf83a71126420459189b11f762da47d18f4ea70b4e145ba53b98eae2de29dbc78f04920d629dac36f04061c5c17253af86f60d841d38893112a4214840908b16f24ed49cd93aea76b0aec1ca818506361cbc3dc85370f321bcc89242fb834e421443882fb07f14da62c99368a26b44d4143480b901604729d9c3610f8d4ec639792baa75f348c56353ad8306244a9d5c401088d4e8e3a691ca8eaf1d5c9b5539d8d0608ec12e536b821e0ac23abd36b0eae0aec94793a293cf4e7457c4757872e0aec1b7878b0f2206a472581850eae42c41ac820708ea1aa412380e7020e07dc171932502a605644f38028a6d743fc1ce836f03521e2c8588b7526d6054c0ac937913623e8a9b5d36b06c20e9c44a908b06c24e149d4c1f705d1) (ReplayFast.packedGroup 6 0xe743c581a9216216943b6813906b24edc1348265290d04e62bf878b291a04e42298568a91f15fc1c085a5073a06a43c580e521c61aa4397889d02c611d4073828b04720d64a46849ca9170aac05b53f18eba46ca9ecc6ef098e0b12471c54d11c531ae010801501b905ee0bd82a3016d31a61a78f7c85f7197c4b642898142110a0bdc289016e043c15581d282ef3c740f9400782f6001c0bb428996ea0a2457c428d8e22364a144cb7905120a340e280b704a6057c3c28c6918d61fac1b982fb0b3e26ac4d78b0f16462dcc9f8835d056a0c8c1d38893112a225c840913510f220243db82410e5e1cdc399818721be46cc291854f16be10045a284b10db61b7433a85eb0f661724379880121520b740a481f298d731a414480b718d60dcc6f693d8a1530ad419190a8a7b3057c5878b2316e62d4c19193d898d731a414481a902be2c3c5bb8b2316e64fc41b282df064641e444988951bc22d4c840908b18d54dde1b2927c98d741a47dd937716bd31a60e28b3485132de457c81c5016e0a241b9815f18d22cd417d859f032e4dec3a984f7069a0b048d9822b044608a40d1877b02c21e7c024827685f7057c58782fb18d531a60e282fb02be2cd40c28c69161e31ae1ae83a7112642045b993f716d131a627b822b1895319e0c2920498971d4c3be428996f22be40c281c5072a057ca458c6b189631a416f86b311264814840887101ce4fdc1448c67040e13daa45c1c505f606145b986b316ee2cd416f8893112a420484585a327ee1edc8348b690e5e46cc5af48fb8b0223ea9e0c04301b94dde6778b68a4ef172c366458785820c6a05bcae1021e49dc0e99277166a057c58783630b0e02dc9e08c1f0656224c43d93771646491c79881630e5e22729e0cb3516f20dfc1d3889321024cc49e05399a10a4204691928d01ce4e62a3ec0a1034550fe191948aa7eb35dc91bc583246d4f5e02181a2a747114414b849aa737058c39786a921654e6635482a0a6ef4cc42c3536b830a11d28abc25522ad49de153858698871b943b1458795c2310c087858703a548de34a870f0995420e1cb937690ef160c3d887ad0d1e1a5491b4587816e0db462189b1158e26b457c939b16e608ec43b8b790fb20e442c385a110521ebc3e793f50d8a1afc5a985831e6521de1c38876995318cc2f34c858e22132a621c1c526d5307e1918b75164620763ea93f8867342048f842fb86f60e24654428d990a307c1c28c428413421c99e41b1842642ca05bcb77051a043c0e982a715c22dcc341815f161e0d9456381a7135e26ac3c18af9273608ec1c3908327262cd49d18b23056a0bec19c87f724ee20744a1884910e607ac0f480b7273206c49eb82850f3a0594104539385be422444a853727254e8e2d08b75072e1d343ee87cea5370e5c9d1428d851a2dda2ecc23b06f60a143fb82070566392a149c2c122d90a365ba81c5166a2b845b9892b16a61a0ca3e83650bb22c8c15a832328c2224c44a908b0f3614fca1f82930fd60a32149d46715f10a36570947d166a2dcc59182b506460d94a3088930d062254845879b0a7e50fc57c853721020de40af8375051a0a4c39787b916f1176659a8b7315c251f41b285d90fd61d340c2847525560c740738af9040e4a6a3abc29d0561176659a868327f22de410585d9112a4204845879b0f2e14dc3798757244d523626184c10589522e1bc9302866f0cdc164825aa22308c43bf42098dea082249fc7dd18990a3e147893e851b522c8884289851a0ccc144548b8de61de2a44c59b2365521e3b8876d1aee0f8c30a54858e2a1c149a954838c061caaa40c5a323650b6e38a877e81a70d943cb80d305b5244e3c581a9016a0364068811b01ce244a09cc7431aee0b141f1813909e54cf61c1933c85270e6414980e521c60a74376847502fa0b12a3fc6310ed521160b78591060a21140d950a9874242a416d547d82be2c3aa3dc6030e4951e638a85e6a8ef008c00b80dca88b156423e4701a88a224a37ec7010b7e1bf2a3ac35f04b94d4e3609352a8e70d7c13054719e3e3bc40888eaea8df0b9c02782e4a8db1f6462653cf83fa4f3aa35c593071606caa34c3710e3e16043d9526b871649aa691c38b1a4517661b3889304162cd22b3c5d90c6e159c014429383521e2c14980e499971a2c66554678b4a042ca32c4510d96126aa31c407088d51861bc83a0a1eb1bcc87a49298c0e180c174415f9252057aa2fc40127bd24a61538928a7bf166c9ef545d8bba17543b3545b897e51661eb90e4a8af182434f545584964a22a29c45724b940be946838b0b2640ba996c60d0d3d47ae15d87170e0e4cb2364c78f23d51b0e36186c90bcd514625f857f07ae13b20cac5d50d3d063e0ca818f00510bfe1c28593261a0bfc0d949258f1a2492a27c04900960ba297ec3710e264bf2782c57f1e0951361ce85a50fa611d428d8498a7bb160c3d8868f27b9512e46a8508a893131c2b45447875250f61af83a6a803077c0f282e4a7eb02fc71951078936126422b9106a6f70e549fa4ecb8b260e2c84290811d9549be1cb926e9c2b0b8c30882e698631cbc29341bb837630c243bc0ed10ee4da24f3c849067124a60af8af926f624a43ec943c92532be4a008ae126f60dc44f388f50f561eb45af86750a9a160c5a980bf16e624a47a186690d42))))) (q (q (q (ReplayFast.packedGroup 6 0x12b451983d72a9628faaa6c6c50b421252aa5c65308815526aa284032a9155162b68a3729ee53d42b595452a9328ccaa3c4ad147955164af896307ae47fc34a868f0bce41fc9a855438d1e4a0238dc6950e361ecaa86d50d0931523e1c4912aa7b705749ed52f180624bc2a2ac373291d4db62b8936c941b00ec506410382065152aa0c03100094b1e2c992c6829b15c40a6553f96a214a45a7553d870a3062894c58b225216baa9dc37f06f60de461055398c0a10e490b55379d36109c75e553585ca54ce45982e2aa630d9c3cc552f831a4862a96c33b063554ae47b8ad6aa5308041715527aa0a125292fc15324bd53be30294eeaa4b162c2c68589178d548e30783f2a94703b4a515521983230bca078c28aa3f3e4c24c539581da4e52a8ec55b0aca126aa8dc59b0a3d127e2ab849eaa3301ec20655178032004406d5515a97216c2a89c6410bcd54461be943ca8530794a14550f809a0fbaa86d32308194d8e23c9362a8530d3415f9428aa17093c3395365a6ca0fb2a84c58b1f5d541e2e5840caa0b157c2a884f0aa070dc43d954aba9562562890d1210b6144a689488eeaa03162c9134c67872a319aa7fc34506760b92a7ec58b06fe0d7c7d754fb8b160dfc7d754f9a94216caa7bc5711481055e2618156a9eb15bc51a4f7d857e3df2a79c42f1fed53c606c936508fd53be0269216992f15bc2b68c96a9db0d84105525f898e497aa75c37b287953a61af820aa9cf15bc2b68a98a6b706349ad54e5895e12a459f54e38fe20fac78b860f05d1534e301860705c92a4ea698a92a2a7181490b4c9f8ae215b464f4307a2a60c1aa70c1b5210e50f2a6fc37f21b553761bf9380a9b70de49c054d98ade15b45a7536580a64d929c5c54d271544ae2c5912aa9af160c23d5411857a0d4415f9410a9ab058c131431183be0c42175c34505d5534e2508a9ca9a307f402a54cf87de005c2f3514f8a5a453a06ac0d500514bbe15d8397062d055e15e8156a4bf0af492f48c98b964bba25bc8c9096d53361be83a6a99715c42b78b589efb1c347be54c98ae215bc54f54c78026004408654c58ae215b45b253afa75e3f4aa61c3611701530680c903108463abaa5fc60b07d54d8e3059362a40f481c0d154bd86be0d8457354bb82de098aa5cc8410365098e2c68263036552de05f8ac0a3fb1e2c15d91fca96b019449a54b38372068aa58c15902a63e8a9b2c36f009a01449b254af830e147aa56cc29267a306264dc5710ade326a9bed0b126fa0d62a55c8c30b614b7696e8aa4a953175c2e58722a717154424a538186c24e049c554a780e601ac0d154a5993a14bc64854a3870e4b925c7c37b05be50f45c754a191f2203419552c98b1a0df4964449f8abe127a9b9c2e70dca38549b9549f918616ca405c80b065552762c48508a8f3153c37847058e0a51e2a4dc49b0ad2130436153dd873a4f72a4cc5810b423cec26590d720fe0cec36287ae990b160464253f59c8216849fa868f1e752f2e1bf837d17954fd643b93f506761f3aa4bc0790a3d4e6e0e680b714751ef63598593034e0ad41c287851bda08ec4a988430f7921ce85a879a8f7b21cc3de939b050d08760c4821d06391dde30086090eed525630090bea9270d8484451cb8722472a012c0bd004a179aa48c4b12076400c2168ebaa6bf044477e413d861a04f24b7c96f26be15a2012c01f004a0432a47c6970e1e1eaa9eec1a90f1642c49ee413d827a523637682c4908b0ad41c18844a917069c56354878a9e4612149c17f0525226e44d8fbaa8c30d84191906921422512a0cc719250539de0768e76a6d30e249b453f986da23ea9e4c61f0c4a1b5a9d3c59b26254e6e18081b2a64b140c0d9509f84ea0ac2181d0810f0a427c181527786ba0e9a92dc3610f35447e3a284c50a3938ce31e911e9bdb08ec1b187f68f3b0d943ce4ce38caa1df2666c74f0812148a665c0e72735307e1c982130716164c8b693c90631303e43487f705960972601d0bf0cd249da489c23b06ce1e0c43487f705924e7244ec843108e1fdc43a82b328320a12138c271199a30443428ce284e309c43408c0284e3332c607417b86e637b20b8c3730e061eb20b4d08728c102e61b98358816f05ec62680b7291602e41ad8af906e62ddc59a82df112a422c5b9927d16a6057c587906916be09c4139925a8173522c08780b903a5034e0688276817b008c00e810c8173034c05b817b15f2244c9928b7502f6522c0af8b0f166a307c5918b7316a612ac1ae837b0742225c416889310f621c44d789ab073a06a43c587d52566039487188fb16d21aa4397874316be22740b1817102d211d40738e33023a0a2c05e80b90fea08e420783c506b20b147df801507d94c966f689b18faa2dd2489c81d16e909963a591b281a7522c08780d303a504e63a687d281a702dca45817b02be26c45878af9166a2ddc5b9836106f60e9c4498895112e21c443d908b101241a493e8b5f16a6099403a8b23291e1fbc09c93570d52034c3bd86450cbe4e9c36e40d3966a057c5878323056a0d841d38895211649f45a9906916be15fc44b882d10f2224c3c1839d0f1606a485886f30ee61e64854853f03ce0fe411b82390142034c5a284b1122509965bb8b3515f209943f7874d26ae1aa40c28475063a039c134c207264909969fc8b748273) (ReplayFast.packedGroup 6 0x36ca321c617045e39d411886430c6e38ec6898d7f1c12108c46e8861212e465c48589419e52022486e8d2d005e396c13692d31ac1190e30b822f1cea08c41a8834b062e1e2c321894105ea33cc6ba8d6f0846306c3b291c31839306e2ad85610a3d25062ad85610a3e185c8cf90971216217c86585cb046208bc3c787890f161d947e38c1b04f20a8c34f8941190234246878d0d18f717ac36786489283185c11789411a12472468649418b96185c4a08c7b06493f1e30b822f1bfe3f1c86e8e0b0eda381a7e3ccfd1f4f10dc6fe4c1b8f161d9430b919f212e242c430919710be432c1768231045e306c60e4c81845e108c1928dc1058e3dfa63dc2c70056081260eccf31aea108c86e8d830eda35f260dcc1b081e464260dc78b0f12306c60e8d0f1c6e108c8d5832718f24a7463d4c1d8f1630746408fa718f530763598c751f4e31fa60dcc1b183a3e9e2808f9f9c42108c6824f5b9bee105c68b4f379b5235ac6e489031bb93c4e7728d051bfa105c6f44ee59dca33ec2108de29dcb104c2168cfc9d9f3b3c6f484271c1d3b3e21584311bc93a5674a8415083e37a274acdfd0856378a745c63d0a361daa72ecdc900d236a2716c78f0f1a077c1dd86130bcd377e30e861f1b5937066ff8deb082e34226d1c60f25b536062538681029924c64988aad0d162a6a498c6850d062a7a490c5ef082a45f2483c4d10bf21bfa457c61f0c99227e3b7917090b3187c42c432d86f60e9c196828a90ff1acc78344b7896603b425b483386fa16347d747f986ce1a0c0a644b78b1a15c46db423386e215f4925422d88a243ea0a5c1350076052c41987f9212e215448381f4810b1dc40428235096d02163b8889f010a08b41158fb8845b08cc2078419045a3c3443f422d88e608b47d3487f90fe08b46e08d2690ff10cc74591df1a1508ce1158fb4810b1dc4042823508e5021644f876f0ee222bc042887f1c3638b46d184330466345243fc7710ede227c457808510fe08c47ca487f8ee21dbc44f88af010a21fc2198231000921fe44f8d270ee21dbc457808504623a022e1c2f5064a21fc2e19097120d22be83390551cba10cc6938ece810b02143b8889f081e3c3449082f50cb60b442fd88af242e133419285c3910221fc49890970b8524867b78f711b0210cc6938e7c915f00ac41a489f8776103c042865b0ede18c43b883430f1a1e3c7188e5f1c3a179c219841903be0784a008d171c1636946e18a851e1a0b443a98d8305ea27aa28bc051091b011c0d1447388e6145c246902a8a2f1084219902288e73b0c75d84191d5910fe239843e896f12dc7518ec3084a3aea25bc4b7086610b480144b7a01a10a481d448d883a40ea239c4732ac24032239c3f50832559221fcff520561094ab240858ee23f7c6f08ddf113e021421f8e951a4e3f3420c8fd8887f10cc7ec40858ee2021474a843f033e3d6a21fc7711bc2227c6ef80851d2a349c7e6865b1fbe1dbc7f6843f1e6e08b47cf862b249d02163b8889f1fbe3f1c7ad80851f9a14043b78fed0cb608ac7cf913d115e43e4298865f1e6d02163b88fc700fe227c6ef8de10cb618c421c91df242e223c0428fd9022a3c4c03b8cef081902163b88de1113e01fc7e391df1a163e7c7ec87710c62196c44f8fc7087201fc8ef888f27d2117490b8ddf1bc2021423c84731fd245d428b840d00ee12347898feb0c4a1b443328283096e1aea042c89f0cb610e43b8807f1f8e3d6c8ef92170c62223c9f484e30afe016c6ef8de11dca220c0168471010a145c408840d124201dc2468f1324e23faa79bc4cd09aa485c0288f369f8f227c3b88fc71f9a10e47864fc78ee208ac7cf8771237e017c0cd923b1e6d227e3b88fc71fbe1dbc7f682351d2a2404453881b0066557c44f912d1eb5227e3b88fc71fbe1dbc7f682351d2a240444f91152abe197c7868fcd0456559a89ec62b2279559e7bd8f9eaabf1dc4aaf5565a006104c81145c38dfe170c93446fd807e134416886fd09cd44ee89d81f4aac700147eb8f3585ae3cd294ec37f0b1e4a74a765561882240eaaafcfdf2abe3f1aa55c58b2956489aaafc4251fb155762c685b1106e4c32aadc55f0aa213b2aaccc070d16330aaabc595223955562ab85baaaa740cc82484d11ff55546aa88a9109422a6aaa8c4af095232c2aa7c58b2241552e2bf84ec951f12b42598a8eaa8b04c423f54f7895a53d6297903a8dfb44ec37e531586ba1a0c98a52db8af24242912d2db0d3a1e3c912528385764a0a8adc3610d06456ca1e54998e26540a9fac4510b4a06a43c4949901ca438c34a868f0d8a25ba9d8c7d527e9095612a8a3e92c7527c44c4337897e1004a8d83d7033e110a12ac56d146e53dc3c4895f12c653d429b871127f2364c5188a2906be095447d93f5067a0cec1a08a4319de0dfc51e8a390756552a12ad4f729ea15b451b87111b2628a49fc8a3106be551429b87d5147a290c1bf82550cea0e9c44988972102202491393b10dbd09569fc8a310faa290c1bf87111b2628a451e835f0f1214dc2b5946923fe220c3d98129145a3dfc05a833d067633bc0028a392a96256c19b880d04aa0e8c1689048aa9747c47dd9227145628bc397821306310cde1af853f0a7a254c4ad88690fee203419b83a2a7f31f8c9fc554987361f32aa2d5452a9215b451b94f5147a)) (q (ReplayFast.packedGroup 6 0x22ba321c05f1c5a36cc321802d1a3a09b49698dbd0bda245c48591151f0636fc31b8dbb0ce236c2321c73f127a09bc2f692d31b7900be3218d49005e237c39f46438846017c1fa8e2d0c8a08bc22391d3084600bc3218d551aa623348fd8d5b1ac217ac31b89c71ab920661fa8645045e111c726473f9b7217ac49e4643805a00bc68d4283807a08bc2df8cf7045e38b4682841f23f6344c31b8d0f1242473201ece2d0c2e184c1dd822f0b7e1e3c2b283570ab60d2c2a9878b06a2077c01e8cf719fa076471986390632344c68782f71242237c64489f91a1a17ac3328c7b121a46e4398840918fd00f6141803d11be380a01ec2830b7e190c30983bb0f1e15941ab855b0aa6077c71988df1b7200f4712805d086e251a141c5bf0c86019c40c8e2d0c72156c30981df0776154c3c7856506ae38cc03d85eb0c2e0a0c39f86491b7636cc48589110cca10dc48e91971e52022c68e810f1b62045469781b9243a4582141c5eb1c5a185c6df8e571c56017421b91c910b2244414191971a763ca404588e91a5920662f585bf0c8638b430b8dad0e7e382431b8e051032242c4889097232e21746998dfd086e3ca40458d2111d3043c13680a9263d20667d38d188e7f468c8a146439c5a0f0c46f873f1b5a380c02e85eb0d9e381431b86431c111cfe716861307761e3c2b283570ab6154c0ef8e330c721cfc72b86cf00791cfe716863907861cfc7218dbb0bd60174321c819086e190a39fc6cf0c971b4c70b45c1886e4c722dfc067045e33e46d485bf1b8e38b43258dc90c6618e46e98dd911d238b431c8dd90c66374c03d80530776077c2e0890b1222425c8cb885d1a62373c21b84851a9a04dc01480a91e52347a2e0ce2d0c66374c2e0873e8c97192c1188dd28c9716fc6e38e2d045e33e46d4805d0846192a043c02d022e021a39fcd190e7d192e30b88df1bae470c8e445bf8b7e37241188dd3045e34e467c45bf8f1e1e340ef83bd0b7e374c3038ca88b7f36a40ef8067045e33e402e85bf1bba18a41de842f0c9618e46ec890321fa23a6367873f91be375a325c629045e33e4019878f0f1a077c2f3860d1bae192c48690d52402372a2dfc3bd0f1e15943c683570ab6154c3c58f0d0a3618f4719840f0ed61d842f4865b05de08446e94067845e08c40338cf91b52374c6b5805d0c3e16fc6ee873f11d2371c47f85ef0c99240e02e88ff9222465c60d48e9845e33e41188dd30e7e01743c7856506ae156c2a981df0776184c7198dc92386156c0ef83bb0aa61e3c2b283570c2638cc6e4822f19f208c46e9873f0c3e23fc6ed88e904de47246eb48ff922e373a474c55b03be0eec2a9878f0aca0d5c3098e331b924b4c6a6802f260a373a39fc42f0846371c6e4863d1c5916fe117806719f236a402e8d6b0462374c8d28861212e465c48585bf0b824ac46ed92d3247635322dfc23100ce374c6d48d6b234a425c485861f045e33e413785bf1bae10d48d8464b8bde10bc32645bf8462019c6e98da91ad6469442d90d5045e33e4137826d1bae347c17685bf0b8310dc6e745bf8bd636a46b591a5212e242c397861f1e6e192c39f86cf1bb10bb601685eb25d1019e11882ed0b7e019c6da805d228621848cb85c11bd600cc42fc8ff011117061188db5228621848cb885f046236d402e826d1a4a00b404181171c25019e17685bf00ce237c4748db90bd61b3c2e084371b6523a646f861b0b7e01748a18861212e465c4858c7b125a0b1c4748c1b1bdd23a646f8f7f04da34a479484351c2d217e42f8f7e80cf0bb403385be90bf0b1c496406780ce237c47485eb10be36e2474c61b0c92242c84b85c1086a450c4818dba8b83186c32485c100ba20622e0c911232e242c2e08d6905f246ac2818db280cf186c46f885f1b7235a46dd85eb0daa016c481864d1216244488a919700ce306c4744903885e108c474c73f1b59237e3c7878911bd217e02e808d212e242c43091970c3624b4163885f1032022479491c90bd200ac102826f04da34a242fc05d011a21848cb8c1b086e108c321473f8c7238b46f246439bfa37a471386391c5916fe118822f1a1233dc67986430b7e2484687863919fa240c20f8d048b7f469484b890b10be23a417b861f045e19242df873f0a063412490c78f0f121b3c68688df84de4cb2321c22f1c5a33ec46f84271a010bb6118822f05da190c6848cf719e6344c30f88dd0c7a425c716890b19f6442c6824643877a1e3c2b283570ab6154c0ef86431b6a35a46df805b0c7a38cc71686111b5636f460d8db31242204a321c05d0c86185c31e8e3b1afe23744309097232e242c4a084371c55306e21791a88c8701741de878f0f1a077c71685e70bd218443218c1b0c3e017449a864d1ada35f46b989211219306e3218deb1c7200cc04488131c42248686a89008c87190c6f588ff885a3882321c437085e37a2176c23106a20d2c18b822f0c8638b47898e7511fe0bb46848cf719f60bd48d742ed91fe0bb460d48ff8f1a1e2c6ba8d7f1ade35b46ef876b09f20ff48e0892085db0bd417688ff11ba37fa176c78d0f16217c43082ed232e46ac04484f900661dac6fa4c1b9b6a36b469c8daa8c8708bc73a82310c2e190c6da8cf71ad236b42118c1d1836204260ec4231e52022468e802f04da35249698dbd21ba242c60dd11501e6) (q (ReplayFast.packedGroup 6 0x21cc9464d1b8c8a1b7268cc37b074d34061c5912899e74b048084cf186e24912676c5830d3d32a61b0927c82d30c8c1ae81692679322e2b88361106532263ea929a990f15c41b0872c951f55442538a8e9183230447943a588de0e92640c39d256531fe842933c908321042d64c7b870e39da62ec5a10d9a126260ec71926692fae1b491e493f3160c97e49c78e26265e1b882e6928f0aec1cb9440905f0d9441790689283167ca57493da006119c77e4921871a0c5a48ec3892251245e1bf912a921323c48459068906f0e5ca0443bd895216c21ddc1630b690a2641b85aa83bb07741de83bb0511237e2be85990fae16ea0eec1dd132d2336395877e9153165428f41dd919a22a446f823503b922a64668413084a22a246fc3bd0776237c7f984311fdd237e20f84191ff123360ee83bb11be08d446649078b2a16ea481c19f1ecd23fe3b680e491d317ac191936118f5237e0ee83bd11be08a47d248df877a237c7c281dd1f9608d4812819f03423d8c79e88dd2132443246fc22f03b923364668ff7082a40c2466c41b08224012464c59d0ad107760ee83bd0776232474d8ea708223aba464c3bd0776232420e84291fe123261de83bb1fee105c80c48ad8b1a0e0ca8a48a983ba0ef41dd8fef085608d480d41dd83ba0ef41dd88a91d2e106474c48a9884a104c75241dd885a22a20edc1db03ba1fda25bc387096d111632f80a1088922a61de83bb086610847f7485f80864dba2eac5cb0baa1a8242ec40f0c0218c4042866090b317ec01f913b120d214602d88ac90331c7c941480386ce1a0c2b8879a8e7f1db4304879f22e11a96277914909e10f5601f83d48c9318f448246438e9e147230dc0f31ad518362ad85610a3a33dc6898cfd1a0a0bdc27f8c728bf312a466745c18da21a322dfd1bb2186442a28dd2011c1d13d61d887e689d713fc7979104891f1e3c3c582970c750a0e1418cfd1bf210cc6fe42838506340420c8d0488f334246ff84211f3d08468918d01084637e2106c05b183508163c7878d077a544a017c223005d04de3c6878b0c7e0c543b540678f1a1e2ca03404b9a0210c4682402f80ce16fc0178211046236d423c804b1c760834029848f040a04dc6ab448f9c76450c43091970aca154c137826d1a4a00b41e884810fe10f46207931c841b012c6f580331c76450c430919700ba217a102d2d30ef504de484892d1c720b1c95b404b8ab608340ef85530f1e15941ab804b1bd60eec7198dff0b82012c6f58e2d0c6e38dc2ad820d03be154c3c7856506ae0eec7198dff0e9e4ca402e8205100634dc0398137091d08169168d568097083411783c3006608140258e21263a204c86a83d11c6a17d4275815125a6355a1e8c78f0f1209bc35292d308ba0f446ab404b845e0f0c102804b11be38d2102c40f1e1a3702025ce390bf208341a1835109d64e2433a8e39078615942a98561040a013c0258d5709ea349424182d309ae119c62e44eb806601741368d2508ce47bc88c420d80ba08bc3c6878b0b96184c6f58033041a37fc6e0862b09d6467c177876b09f2393c710420d9bd601743c7878d0f163c3428d840f0ed60bbc275919f041a189413c86cd1c6d13ae019918e88f308c4108802f0b7e019c3c7878d0f16077c2758e2d1bd60ecc23c83bd0bce17a4306861103f638d471c861b0a361d8230dcdb503b20d2c3c48351063238ec31482f722861b8c4548c8b17d619ec2e44479846200bc2758e2d1b6a08bc6ff8dc108f2095e3c6878b0ec21d8c27c82ef04ad13ae108802f046236d43c584790c7a18dc6ff8e3709d61d9417790ef0b83108471044eb89f238842108e4f100600ac0168d371a4a09b43114479805e08c46da85bf06960d4418c8e3b05ee237c71a87890f16321c645868317d638fc15587e685db07443f34283884210747074257a1d644f2108c02f045e08c468441ef8f1e1e341de8ca8805f16fc033822f005e084467b8cfb0c3e17bc1418cfd03de00040318cf104ae192449084911a1d095e30f890d21aa08bc17686391a1e2484680822f04ae2144676845d024b012c136812522bd0bb61de878f0f1a077c2f3860d1a1a480468041ef845e0a0c67e861f0f1a1e2c0f7890b212e02348cf8d1305de3a2a0f7c22f03dd0a0e117828303df07bc6824283882a01a48e14211805e084402f91c508461874141842300be470a108c02f0b7e019c0ef82ed1b5601741089143212e242c23c84351bc911e630f8283a392237c6f742119bc61e343c58df50506146c31e8f0d0bd21dac20782ef04210bb62f7842f05da4354486864f115e237c6dc86d51b610bb62df82ed085e17bc23c9197122222bc27544798b7e0bb423c84eb9b7a24046d942ed885e17bc019878f0f1a1e2430884eb0c361934486890b1222435484b919723e644648a184cd08ba1cac0fe81f70d4a36e417680890116347402c810f22be34ba275c611085e17bc3c785650f1a0d5c2ad855303be17041de85e71c66185c3268911232e13aa2e0c42f0bde00cc6d688af1222465c2e08dfc89d736fc23cc05d18350a0e3c7856506ae156c2a98df51bc600f61de8e32805f16fc01e8283005e11e427585eb0bda237c72344eb805a24f2017c02f09d6206223cc6431c5a1e242f585ed1a56391c13684791191190e2df803d050600bc3218423238e) (ReplayFast.packedGroup 6 0x36b402dc0f31ef635a200fc05b046a007a12bcdcf05a238a210bce0705a23722041c047227e485a02fc05f01062f6c3408bde81071a2c3418c5e80bf31845f0868518d9007e02d8067003e341467c802f0f1a0d0c1a5878906a208ac02f8d1108f20bc417186310c6622cc18c8ee50c19017e0ee8cf7005e33d467c878f0f1a0d0c1a583510de60b44172805f1a261dc4318808318ae27c42f386051e25017e0ee872f05ee0c644f582171891007e02d8067045600bc00f8d9504ae0a0c02f8d9e84af00bc219800480bf00bc6c3805d1b1215942ad85530ac222846c5860500be36348fd82571b41017e0178d871b120d2c1a8808303de0c646d082f713e9007e02d8067045600c400f828300be020c32884f51bba13ac6df44f58062017c041865106a20d2c18c802f06860b9427a8dcf1b660b4417b8c4689eb18cc017835106860b9427a862705a224b2328cddb1b7a396c98e91332285020e1a583511e1a0c5c04146279b7a0b4406189ed1b5618140f744f58062376c6d4805d09ea204c04444f583ba17ec3c7878d0f12435478e91bb03e6371c129860507f6179c6eb8a110d06284a02fc03109ea017c6e48da91cba474a27ac0311b9e38a46fe8db324aa139a02fc03100be381c6d684eb89ce213c98e405f8062017c978881310223c7488a84e70c4e36f472d82578ee2095a141c05b00ce1e243c5877309e9007e141805b00ce1e243c584f50c660bc4115878f0f1a156c2a985610ee2196c0f7801f002e3e4427c852109d6485c0cd84f089d713ac328842d1be637d448a8daa8ca338a471589151b6517b66e582d11c3113ae6e78dc7085a33e223cc77328f5108e01784231b12367c1698d448847357c16882d71a990fee300869e864f0be46df42178caa48320a5c02f1b420b3c6b040838ee239d202dc0670296085c0ee802f1b2e34240188dd30f1e1e340f080831aea016c19388511026204486a8f1d222a139c7098e39084608142f38dff0c2e0fea211c02f1b2e183c3048deb287238d2193cd091c2610cc710408383c234240418f0d040a388419384331c250c9e6e98e21005e365c1a18351064e37ac30782e51c721dec1688c56864f00bc6cb92590336355a041c02f1b2e34240188dd30f1237fc02f80830112204c40890d51e3a44542738e39064e37ac2fe91f303ea133416386a71c421db43138e3a864f07740f0802f1b2e374c3c7878d06861e241a888b30c1e0b8c6ab85e70e560b3c31f84cd1c7613ac71040878f0e1d04043414b805e365c6e981a1033e355c6ba82cf0452052c6da421b9bda2252108c02f0be217b46cf404b809610d421b8e0e8107084423c407d8aa6158432840799b6210c46d94067805e36946f08e4f1a2e019c03c807d1c7e17c4041821b1c163c347188d83086e016c4288935232e370c488915d0c9a186414b8e58843700bc7c78da4810701f43be807d1c7e01e47278d17005e36940418f8f1c16085c0f082051cfe38c43048297086e394c72c86cf1971085e0178236810701f471f8de1005e36947278d1706860d4472f82e505a2315c21b8e3080fb37840178da51c9e345c1a183511c6201f473080831cbe0b943bc82d10dc6315c4f8892d10b210846e18df71c161814102408383ba01f47308e4f1a2e38c40178da500621e3c3c686030106179c0f786351c164bb46e1408380fa39847278d171bc238c403c802f1b4a07846e182f7125a27d4167842d1ac622cc6fb407d83ba01e46f0802f1b4a1e3c3c6834306a218c473a865b0ede02142f38e5f05ca0b444f640799c9e345c0418e3f00f2078403e8e0b040a00bc6d28de100620bbc41a8e5f0c1e37dc2178f9309f20d2c3c4878b06a206346c1831b10a21d4c40b8e31197e32f486590f9064e14cc2b894dc810701e40f0807d1c1608146f0802f1b4a393c68b80310c06181472f8df709ce215445289011c6101f603c807d045638fa03ec02f1b4a393c7c78d1680f30bbc0178da51c9e345c1a583511b860c6418b8f0d00f9019e0178da51c9e345c1a5835100ce0bbc03c8dc3062e01ec03ece0b1f0e22c44304079842e019e6f08e4f1a2e1e3c3c6855b0ac2019c03e80791c16360c0418e610a4e0be42838c7304363d6c211801f0c0a38fa041c07d1c16345c0178da50f1e1e343c5863f003e1d8c32d8f8f1c7d019e0ee8057003a37843c7856506ae156c2a98dc30106398473b8e0b00f6019c7198d831c62196c3bf860f05ea38fc98d8df69cef370c6f085650ab60fd43158e7710c249a46c18073092d39de0178da51c9e345c458d19725e238c2041cde1005e36947278d170062370c02b808d10c222c48cb80831d1639dc7054e8b9a2e3e0c7184e7780ee34fc08a8e1c9ceb1e343c594129c9f378472782351c7e39d41148dc29ceb00bc6d285f10c3e1934486890b1e3a425c88688dd1ac606746c142578c62095a727ce1d046a38fc2188e309c6f0b7c84393689c5b12cc7d74e17869a0cfc17140d583ba033c06a4dc19b82385c77884611dd1385e23284671fed37068198eff08c6401a6ddc35d21b5357625994f89ab712cc2d94d3b8b321f2a69bc7e302f50c1e15a83069a670e3493f4d318b1647c2697c4b31a5b0e2443f4d2b8b160ef2694c7d91e8534963f18e449a4341dc4014805900a1e6a68fc5290b5534761c28f0690e7)))) (q (q (ReplayFast.packedGroup 6 0x14c447089111076123c6ce40c38df232f43a98c7907620c8c649400183ba01e4041804b00b6078400f8645005e1e3c2b2878d0ab6154c2b080011b1a18740618137058e052c31f85e7120a17a4211917d1216445407992f71ace067467a414b8ac21594017855b0aa63634061878d0f12147465a877b0c1e1cac26691170a6104de02d8079000215842b2802f0ab6154c6c680c3003e020c025864506860d4409b872f0a3a32d462995330ef504de0ee805b00f200042b08565005e156c2a98d8d0186007c02581e10f1e1e346d0863f0bce17a41fb40c3805e13e427f85011b4204dc6b3400183ba007c02d808300960784017878f0f1a0d0c2ad878b06a215842f880010c1e22cc2f382e30c2e18fc326851d121a3c740618c5b18a607d410c803b188e1ce46b040c383ba007c2f8805b00961e343c781e10106000430785e7116618fc03c80c3029613fc1fb414b9b920b3c6a840c382963772000c1dd003e17c402d80790106012c0f082070c8a00bc3c7878d0686156c3c583510ac20b94000860b0bce185c31f864d0a3a1dec4858cb5197e315c88a858f0432085c0798c7709fe0e141834001805e0d441a182e5003e17c402d8079009619140618dd71c06391c30e917d05a224344858c571e3a44543bd81f501e600046bc83fd09f204da061c01f0be201e402580c3042e108c30e917d1216244488a919701e607c40cd8d6a83e30b449788d7d033a3442061c02f06a20d0c172801f0be2016c02580c303e23c74486848f22fa20ec70240c380961e2462c868318a901e6041804b00b6007c0178d951b9e17c40618dfd22fa243478e910d1aaa22cc71484e7006201e2061c01f005e36546e78ce70106012c02d81e10c8a0d0c3c087890f160d441028f930c16183c71282e51c52095c62d8c5918ae1e4c3bd87530e5e3c3473f8c471ae6491c151838505e62e7c5ec91572619020e025805b03c2007c01780c31b2a37a410682050106204c48682111e1a35cc4288078842300bc6ca85f122d638aa041c02f1b2a00fc2f890d51e3a07d40418256841b00bc6ca803f0be21e343c48dfd24ce45f41638257121a43541ea84cd0e56020e30480828187012c02d801f00ce083410885f10186371c6f1861d22fa243448589111e3a44548cb910d01e64bc46a78d6d033a33ea061c0c31b9218742f88d3922fa20e467c890b1a9a067488a861a818717c43c6855b0f1615840618229050234e4703827f007e17c43c6878921aa3c741ea81f5099a0b1c39586091c0648046fc42818be21e342ad87890ac233f4688926722fa0b1c48690d51e3a0f5414085df099a1cac35386090eda343428e8d130d1613fc65b427f921a45ac704876d12a1084601785650ab6154c2b08d8b1b1a34e41148cf4841b012c02d801f005e08346c5802f1f2613e40f082050bd208a467a80330422193c486890f1222435487c9197223214cc04584a900090846017848f1b3a186436785bf1b3618246cf420d80b60784102804b003e08a41088b47091e08346f886d31bc908362f4803f018609fc2ef88551e3a465c486910b22d618646878e57041a3c346bd427f8bd21e2412982830c121a8c72a845d0c32431413f42838aca154c3c4847b0506192c72142838d0632ca108cdc7007e08442f487891976123c6ec86190b7e43f43238ddb121a182478e8dd70d16177a108c48f1bb2186436785bf1bae18246ed407984523412025c01f00b608a4025405b803e19140178237003e019c02d819f00f101f63b686a722de13ba03cc0790f1e1e2403e8dcf1b6635cc46e885b21aa3c748868d55116637a401f85df04a6515c041c51b1c4901f603c807d1b5235a404181a11a91020e3c4878b221a0b3c9298853073e432c3f383250eda0c9a03ec35100f200bc3c683430f12187c03e8d6b03420b8c6a680830c1e1c943b683f11bb9020e6a688391b8d01f603e80830342350a041c7890f164434167925310a60e7c86587e7064a1db417b8d7e80fb17c403288dd126a216c2188f1d221a3b3c4598d5280f300bc1a183511b1236546c3807905c622cc0ce8d8b1ace17bc21594b480f300bc6c38d891b2a01e40cf8d6680f3187c017878d0f120bd4032931b1b1622cc3078d450e4a462c3b685031b41016e00f802f0422016c6c48d951b0e01e4211819d1ace019449a8431000901e60178d891b0e01e46b382f523ad01e60178d9f1b2a0d441a182e50c8a15942ad85530ac206742788d4509aa3144632841f0ef63c346c6405b833e007c108806700b601e403e8dcf1b6652d46b9407d80f2084403e8ddb1b5222bc4868f1d141a06846a6407d83ba156c03c8211005e0d441a182e50c8a1e3c2b283570aa61e243c583b10fce1fac3bd85a7063e13e403e8dbd1b620b4406189ed18aa36ac71986d50c1636e203ec8af23b6243a03cc78f0f1601e430f807d0c721b3413c808303420a0c2188dcf221235ca141ce191b9635c48ec8d528107095c21885ec80fb3b3c32280470aca156c2a987890f1615841d881330fce1fac3bd81a1038e0c7c278807d264614948bb8d990152208a02dc34b06a20c5c00f82110c8a019c3c6855b0aa61e243c585610a3e0ec43f3877b0ed6172c31b805b01063a5202dcddf0c9a242c84b911505060bc402d80691c1e19c471342f19b9223746b742839b66) (q (ReplayFast.packedGroup 6 0x373205ec10f048202f230ec7890bc2174c30e83b106da0eb485885550d424a4a05ec0bd19d5187608788130e6e313c52c8371073a1b0c0f081e30c3a268408d80e7284a0ac2409c23321fd1cde361878903521cdc1cc89a121620d6c4cd856f131a53ec4e04737933625e439b835f13191cde254898d0ade0c0ca8489c08d8708cc4d6461d9336260c4168897046625e4361861d13591b0e08781e103ca074c4c68e4b287e261a30ec241054e25d44bf85eb8b1a3a12242c1e503be48aa1c7c4010d850c0e1bf837b13d10b762cc87ae846726e4119861c848306a43c4838e83ab17842ed82790d9a174c0f081d503c617940ef87e1140e257450f89f7144a057c359878513de0d7415a8323074e224c44a889721020c0c89a8879105a20249fb87330e6e090411d8a1d13b2283c36d86dd0cea17ac3d9827723721bcc05a881305ba3f747ce8485023d283e25884ab141e509c50a49a79e36268625484b31431264e4bf89b50d66270243dc39d0e96061c7a783a3a8464d5a18bc7db25650c164de8317130e26e44c98305134215d41bc81e503be4e0442786f30df2260c172836f18350c16397837906c2077c9e9861d130626b419182b50ae20e8c449908110f6540418289c10e96269c2c4816f12ea070c7d7895f096626d24c9c9b9062e261c1bc89bd06c20e7c0ef8c6127a618744c189ad064615c463986f30746225444b908b1012496c3bc877b0c8a197c4da87eb13262f6425682ad05461b744af897f0d5212dc9ab897498eb247c35d4c738c3a26b42b8898306460d849a4879898cb169c3f54c61937a26842ba8317130e0de40f281df18c21bcc37c898305ca0dbc4bc915b136931864de89a10aea0c5c4c394db13790c5e4dc89bd03c213dc4d381e51c9625d42c88361062e058c1be87c78f8e06ca18bc1e103ca0c5c18e83970e5e4a744e04c5b8a52436a62cc5990fb644da627c1a9189d286e4e4928d1435315e313889293a30d741af89d098a7162c3dd4c518ae24e02627c78b073a42c2624c3671b01311e1b38683095a053260dcbd913692f6e3dd86d10b610e3e1c7836d21612f664de868312f118764f889bd13e207440e389830c3a26345ed8bd897c30c8c1954bdb86ba0df493b8895211626d498b927d133518764c687db06ba29741d38893112a422c4de8bd9138226d42c9927d0c3a266a5ecc1c712e924860f081e512412e7e000822c94bb0df41bf89ce94b325e405f899a9427005c01180db02f651da506c1d1131927d6050940493e31f843c949ed930e0c8c4c644f7831a13da132c59d04c927ae0f081df13d60b3c6b282f51b0927ae6a382f51a8125c64498537220125463f690d6908b0c8c422493b8e3e4982498c93114a629643408a5c926b006400880dc922b166c2008726922330743f893d2921f1e0c2ba888c92170df43e39394849b0934aa149018a5a12bc2d948dd8ade0df4345884e91634f7c24c81630d524f1a457c60321b12296418811c914303cc3e748778b12191a0c8c4c70322148242cc75b0eaa030a429c5970a42153c2dd48518b1a4e52427c361270520ee0ae93a89073160c38d87890352168c11684c108a2126c39388390c7213843d9483988a2126c3938639286916b6200951a89bb1d2c38187870f9509ae29484bd0b5a09ac26e48238cbe3c4240bc3c508d1204621c877a900b0f5c63a47cb8b3a1f2a3c9c57d24511e1e36286bf0185021e21480868ddb18c437680c28f0302dc4b84761829e48423a0c5a12119024e04d809300511c963d6854d0aaa1f3c85882108e0b1534a2246c3a13a4612338c5ef00ba306c8fb88ae8ca300cc214805d25cd193e216808a818b029408880c482e30dcc0b8945521ae1a4406140f38c6e435c33480f28c9b1d3498443d58bfa21443a083d48c7319a431c80c28c970d84a6646478ada16ba313c5930c39188e05a867523d118761c590852102348c3dd80e70d524c6230dc3510f120d0c01782e30e55185e2ca893a831305fc0c480d48c1b1634a5c85ac8be3168422b86bf093517b63b391fd0ec107760ee93f48bcf0774a6745bf83ba50a2298c1dd2961146e0ee937c89eb07749d844eb83ba526a23cc1dd0e09063e0ee818e87fb07749d643f783ba21da1f8c1dd23d50d2e0ee86c2864f07749a9431983ba5212183c1dd28650bde0ee907c85e7077488342f183ba3752141c1dd283d0a060ee927284ff077491c425783ba3e8a10cc1dd25c5085e0ee921a842307746bb420d83ba4ca20f8c1dd21cd06760ee92d0819b0774066414b83ba451a09bc1dd20fd03ce0ee8f32818707742f3402983ba00a2041c59d0e961f2a03cc04700e210ec206852519de0fba033c5710b16201202dc0490c45012e02383ec803f0a9c3f540018106016c0f08001040a183c025801f005e0d441a182e50c8a019c3bd8c57084615847c9855b03361482033c01f0106016c0f08001040a183c017835106860b947c980790096019c2ad87890f16158478680c318b2315c62d87531cfe491c1518b9f17b24c4c1b3894311ee313c1f18c5126aa3152061cf0d1f260784102860f0c16030c0798911232e04dc6be82d11ad504de2118851026e0b440d08d10826f108c0d08cf881e7078410285e90c9a186407982d1091e3762079c48f1ca9030e01784f90f1236246cd8d9f0186) (ReplayFast.packedGroup 6 0x31c350401d804a043c0f081df08fe08cc0138a191402275c4f1835f06f60e9c4498871005a3ef400e8f98805b08ec33f86d1050e00b412c8e810ca23e02016cedb1cd606fc775402788fe077c0138781003a11942308eea803b3cac7668f03202e018c0434017805a005c2e9801d00460fcc3768025055a0abc4d681c301c500b64cd801d804a04c400e88830b06072200ec025055a174c2f0869f0f1204ac15480a50266008c2ed8017003a031490b802d081a345467740c583c602962f085db18ba1c9a016c025055a19d4228845d014a0aa4157812b0bb600744f089d513fe543411d89cd06f60d7c1d386a9005a224c43880c50515029601282a9025604c409980230bc2176c2e98017003a17942078001014a179c90b84510afe543444186cd0b421c9c2068cef0692386c68a87cf086a217471e40a5804a0ab409581310266008c08785e10ba60294aa280c799da43a2052c5e10ba6077c35082330482405c78a8f811dd617dc12c8465014a031a120c1df08523a04735830508c6275a119cefd000a3c9c801904d014a17f412c893d018d07568088cf3208a10bc75d40238762009409880230392160c874888308a2259c2f085db003a07541a4829b12be156ca8681e388720c420eac025055207240118583110643a4228896702561e243d290b10aba17842ed921109361b343ea91f50621072612082af0049008e1d88241004a008c3eb81e3135a070c4cd80e38ade263411989b5094e20cc4ba402383c6008c0718025039226341198303074d07264499081136a25fc4e08d31039226b2071c2a90049008e01282a90f4e259c0f1896b0fda264c0ea80e3004627444c640e3939228044eb8a1b07525442011c9ad0bc2176c3668023002e038c4b986c3208e129c4da497383c2077c77b84a7094208dc32f8a108d8726b42b7898d08ca29744bf88330d85078e3d3802503c6077c1b992328f4f00942f085d3055a1a822adc5e10bb61264393829b0ab616842cb87a7216125ae0e7802492cf04cc012478183c21e024b2c577109d257e09580248f033ef47da8edd04b211944eb43ad86ce23dc3459060860b39ac12c8ecc804f001476d84651f3100964bc8305004a07840f18c1b004e257c4da878112d625cc4b283ad054a4e644b3894310051e061828c1b004e1e044da495f838a31ca3c0c02505460a9c4e98a0b075f162c3fc402798360c142d38025004e1e0462783af141225ac15189d30ff216248d68a048f03257c60d8781060a009415182a713a62714506c58d0ff11e060128a0907623132182cc61060a1e02012cc7305560092182c027060a28324dec4a91f91072e90b91fe804b257c4bf81cb0bca174c2f085db004a31cc1d883ad075e26f40768974937b34f469f90b084830c144c641cb983609044c681cb135909061208979804e26f2120cc1b186206a463983af048227044bc858b0ff226d2639cc1b1319318660d83b1131930c60e2896a9837009c18247f989661fe2607c16318612f66340857706fe213a16ec39b05b929662b8884e804f009c4af412da2ea0fa40964a25897e166c204864287ef1f8c1b683f69447160c3d9482780c202944134a1f8f3e33a250ec2c1252d28563198cef2a31284e3a382c30635283e260822c85b7196c16d4a078ef202143bf44e9806610b4274497186fa50f44b8915a9407039c0b193de93ef16743a587d507361f3a4f7c89329d927b62ce89ec939f1aa4926455986ba273a06dc55901b5186e3c6861a93db06349f841d586e20752483c579120d1bb62bc922883cb079437641918b3e06424f5c579202920661b888188e37160c38d489f8c06227a326c7db0c9908160f0820493d31a4c9a749e586c6303a2b3c63f0acd276627c914e939f0de485443f187260fc2179c59b05e527361bd92bc937352fc9b249a7869e50424d0c2952745261e1b3939c930733bc90881ad0356102c06a802907ca444a4aec59d12430db41c8875691430b0c3784813897e16b23abc7d9114234a239bc7d511f512161c887dd25650e961d285ae8483078c0f2878b07220d6205cc7890171031e01b80c703e508ce1af897883ab07940ef9274837f17f432841bda1ee1c9a013c233021e1e240138373037a42c41559306837b0eb41bb8485004e0dcc2f085db03c6077c4098399072a06fc0de81d50d9a269c12082770cea26d44e0897f061f162c8764241902606f41cc85e10bb612141bb8395037e1b340ea89a7004e0dcc119810f016a1cdca3b85830d360c3ca4c8f59062201fc050811f105a225c47985b304820cac4f689828e6f08cc08787ed1425075611989f7090a28940af89ef140e0d744f283230742224c51190811f76287401383730bc2176c36680b703aa154499146c3939a21fc4e7461d86ba38b2242c0270556009c1b98c4f1025036e2af84870a39009e08780170046036c013430f8f621ecc3b987ec817b0d7c48540278c3a160c228847d04661874228810f017a4c1c3c485d3002e009c6779217282e1d5c48a40278c3a160c24285a3021e08cc05e93070f1211442b485db003a009c2f283c1218e10343938757061d121605e88128483280c29789fe817b0a9c1d6878906da42c42e981e1002e02f40d0819f046a0284242892113724fe490b8987048227ac4c142419b4e352c6e88dc51b22))) (q (ReplayFast.packedGroup 6 0x26d44df880713761f5471743358f0a201a006c00b05ba26bc4bb83351386003444c88c324050cd600582dd135e0cd44df858907720ed42d788ef11a2527439790e30faa26ea006c97700160b744d789c30f0a0dfc2b989c10e5e26240c2839524fe49dc4c2400b85ba26bc2c483b9076a002c4b0800d131e17140b1850b11b2212c2da81728b8b002c4b082dd135e0ee41da85c5293a23644068173001a27144c745c5801a263c00582dd135e15c44df856d134615bc4ce872f136e26ec3888d9312f617144e189c112f22624a888893210234c495589808b8b1c443ea877882e7070c4bb400d801607344b0400b8016263c16e89af0ada268c2b889bf27f226ea005c2dd135e0ed41dc89c911a252742c4850b136e356c47c880d138a15b44d1856f133a15c44df89ad0b8e003400585c51aba0be41d3817306fe20f449c873a93930b744d788ef1ab626da4e2c2dd135e15b44d1856f133a15c44df837d13761c446c9943d12f50cd62c483349383163c1dc83b50e72512c7dd49b58f06201a19ac3610ae21e0c1dc83b724620cd486d480787720edc0d392308ae716241dc83b5293a15cc4038335253d26b61ae835f130a25bc4bd499b845a130c0df49978b020ff24c9c5a108f126362d083fc93071fac05b497f80e2541c292497992ee25844c485a301f64682328c3b9076e1e142c788b68ae70ee41da857285bb0b7432843b3876633ba4bac45124ba12fc0d681ab12ea062c205911c92eb033401483e509dd0ece0d581ad07660ed46fd8de708160f9401449738c4e47824b7c71f1b2525ae000812b82560d2a470c04d213522c645888bd8a064c32234c0010ad10b760e389b713760b742bd93170cfe1f8423489c329da26fa234c57b0cfe224c4e1862712ed0b7623482dd139511a623489b68f030fbc4f545738bc24772234c46908ba0b72234c1c712ed0b763c0899d08d226fc47082dd132a26ec3888a0688d311a42c989bf11be270a234c46911be26fa234c9bf034e0b741d983b9076e15f44ca89a31386128c2b98785116e22f423486750d0a25ec1b992a713751e063c0836105ba0ecc1db8995133a49f434084a31f2d25a61be884e85bb071c16e897692cf0aec9bd496585764a3a4afc40112812576379879b127b19d49ba492187ae4bd4052869526a20c6216ec2dd0afa48a4470c7e1137522c60d383b9076e152c42581b2913f164c1c588398d86039c0da904b10921cbc4ac943108021926909941689bb1a0442742dd937e073c41c84dd11c216643c181a707720edc324888d108625849ca89810d960b72324c56b0b75137632489bf1072194420785a7113e270c26e856b245113761be8783034e0ee41db84dc913f19244df88390ca2169c2dc85b7113e22c44e144dd911a13744a98843264a489a458c649137e19444d4929d0a0651ac84289ee913f103c27c89c309ba15dc2ba899d1346514425f83d725aa066c0d0815d0a42227c22444dd86c21e0c0d383b9076e223426e88b09073164c4e1859111c21bb441c49058e964612470c7db1375234e281929c91630df42e385c512a6210c44a930d0366488c970485da82e1efc8c248598eba148a324c9bf0c92216441cc65106fa165c4dd89a313521e1c41c859313861f6c3a594870b7521662bc85970ca20d843d289a90f0e164c45880e7211120e60d383b9076e243c42181b5140606ca3d3c09f03451e961d983b5138626a43c3878b097e37ec7f8851d0ad20f7422b83068f0f10044d447818aee26723abc0e70d871004458467f8b321f6c2dd4649937616440d3867f0d8626fc2bb8651133a192462b94ec8d870ee41db888d0f0626fa33fc1d1039e16441dc83b510862254469933d0a121cbc33f89fb12d227cc9ca89dd1e6253b44fe467f912a26fc326865129da270a328c1d1131d19264e1899d06c2073c4b0890b2926260407386cb263118e62cf911c8bcf0da489c428f84260e4c14782a08ba30dc438985d080f318f403c41c185763854099927e833b06740e045e58576265a2f0c3b7077222322edc57f0e22556c27694350982174e34780628acf01dc7c8455d8afa1eca2adc56f1a5511e61c8836d0b0611e2299cd930fd514c644c88c3112642041bf858b0ae22f6c52c44f58fb634ea275c68112c90c2e2cb830a89bb14cc470893885af0b5c9e281f4892718c43b8866087ef18243358062802f005c1fb4479802e1d5a1fec01712410fc600b895c8697005c4c14327802e20e2049c0170125062600b81888633005c31c4311802e1e1a183c01710b103ce00b80f282e3005c0b84305802e137206ac01701a90c0e00b864883bb005c0ee41ef802e07ba17bc01712dd0bce00b853085e3005c27a429b802e13aa141c01708f100f600b803c831f005c0c74281802e0ff213fc0170acd095e00b83f08483005c1a54233802e0c9a10cc0170631084600b8306841b005c17b41f1802e0bca0f1c01705e1078600b828283bf005c14041c9802e09fa0dfc01704ad067600b8218826f005c1084133802e0832071c01725fd033600b81f0818f005c0ce40c5802e0332061c0171209029600b813680c7005c0614029802e00a2016c0170cd218dc249896e804f0d74a7d40258e964d5a011c3892125007611d9436802f00942f085d3004604cc098812b055e0ab41548017003a) (q (ReplayFast.packedGroup 6 0x1bcc33a8b5108a2272c58686f916ba15fc11684c30682120c27980d913910d063c585a5141e0d024e5c39d272207dc89282e9057a27260cd81e0938b1a643914887910e2ccc5b482a5147207144e2858d158923963fd88e4938b2dac3fc8ade91af15c42d888d711ed07061b781a9057606141ca8c67276e0bcc0e0468796d61a1c5b849c383ee270611b877305d126fe3b8865b13770c449ab4933830a251a407c58d101e2142443cb6b14722ccc0e28b6915ee12dc56246bb8966331a343cb691a5e2bda33cc59306fa13ac2bb8361109e4e041d386870cf2224c8409227251a188437186bb110e22e245dc3d923fd1bfe37f8933117525ee1bf837d178d1ebe5a887af16d5246e48d88b8904f25ec90b400b8016209a3fac00b0fe9003e005800e8fff002c3ff48b9801622e2472c00b11c926de00591b88b93002c2e448bb801622ea4dac00b21291fee00587fa8fe7002c3f949af96a224ac56f49ad958a38dc5b849a986c203b49c947af86c215dc3409079109e1aa41bb87ae934747a48db90f2932f47a44cb90f2933b42ac6914997a98e46da4cad033297e3fda4c7c7db189920ae076811b105220ac84288bf20264e524c4d08b0f06496c4c4911a87430d841bd83a1112a1e0c8ad868304764c544c4c53f13c926161bd823b264e4c0a492c56f29f917b649285ec92bb12cc2548cc891fb0d946c0467b92ba1e622f9c00b06ce0e2c2b885b11e0e23bc478908121164c34a98879b0dc618842f9867b11f922761c581a70f0a4da4076823b20961cbc44e41e38b42078a4c0c7d528aa078a4bdc0150781078e3e7874303c525e638f837111d606fc193497786fe0eac8f8417982f605e46c945318a620b7a4bac37b1f5d25867208170927b1bcc49e495f87161e140d3908521020bfc1fc48d98a6253b243fc87f26ad22c625f895e90ff124423a48078c0a0c423d2c60f07d5179638985e48f0f16844cb47418e32514239dc71917d519461829479062119261c8874105b6078a161c2c325f5190e3a7874500c5178605a86751105171e25f93a68b530dfca2391f08a1f114486343b9898a4e1a1dbc6970f650ed60c3826486830f8c1f2831113363c6a16ec57f12e9002e16e800b135d03ee2d080fa82e7166c20486430a4606dc24f411d81320a4c04880288017002c08e856f0ada15c44ce89a3137e1e244dd871108a205cc511834119de26a429692f5132905ce005811d0b5215b44d18571137e26ec2b7899d136e4fe44c78711135a05cc4e1837f074e225c40488932102540439783358cea4aec36f4173823a15c44df89bb0ade0bc44ce411d876e26a42c4833512ee26ec4db8173096616c447788f311f24204468882d1012203408e89c31a623eec4c09331131104762c4811d13023134798810b0eda1dc41da411d801614b44ca852913461624259811d01ca1f743ea898f05be26fa08ec6a90d8a1afc36e82830c8a0ed40738491023a01fc22343b5873a0ee41da920502c64ccc28743b7866a25dc4dd89b702e612cc9dc81c5030e26044c7837b10fe270c1d9c74b07470e8c23a4335937626dc0b984b307720edc0d3858d0b6223bc84288b710a21e143c18981138626fc36585c682e726ec4b081cd131e05cc4e181c312ee16340d389b7076626a419a85e10f060cc44df883305e2129c4ce43b392c207344c781731386070c4bb858d034e0ee41db83b31e622604324898925361f544df8783254a0b7a324c961039a263c4db81c312ee002c29689950a52268c0b788ad02d2129c4c2899d0e324cda1d9c3b9076a1cbc3a6898902de4cf47a0850e866b0df42c689b7108623c40da93110b62039c4ce84ad122a26520b9c96102e6002c19a89a90b161e141d943358b161e144db83b9076e070c4bb81a7071622344a988f10f7647c44c08335262226722e3c00b0ffa26a429489a30b024fe43ea92fd131e0394aa48081130a25dc39788451311171696593228ae710043dd87b90d521cbc32440f38f7e03ca285c40b2a350ece1dc83b7034e3f9c1c588b081f71fbc3e7400b801626a416e89af01f615bc2b68571133a268c4df878907650ff607e834a866b1aa407e924c81f70ff44c782dd135e03ec2c5878507720edc91881a706690ff616e89af01f6162c3c283b9076e0dfc918832f21b503ee00589a905ba26bc1dc83b71386167407d8977034e1634285898f07fa15cc4df87d91c5e48c22b9c9c3001626a42ce850b131e0ff416e89af01f625dc2c689b487fb0b744d7856b0ae20ff44df450b936e270c07d897706fa0b744d7858d001626a428585b311de23e4842880d036a039c2b98961272a260495789ba8ae703ec4bb82dd135e0df42c6878b001626a41d38331100e15bc2b6899d0696268a285c9c301f625dc00589a90b3a0b744d784a7095a26744ca891501ce4b242b5856d0f4a268a07dc00b1352167416e89af0a1626dc25984a7095a25844ce899501f61e1c393450b838a263c1ce800b1352167416e89af0b6623bc47c8871101a0034073810b13020cb435487d30e9626ea006c39d1e9d002e006898f00160cd60e289768017002c16e89af0b12069c19a89c30ca248d219ac1a7001a263c00582dd135e16241dc83b5076e16bc91888ef0f0623444df949d0fb21cbc00691cb131d003616e89af0b12003400583351386) (ReplayFast.packedGroup 6 0x3403a86bf09223ed4183851f204618ac03485e903f6153c1ff800517b622ac0158176801301bc2d387ed001206343ae83a303a500262d3806f0fde1fb4547800109f2074c98381af2772061c00683a300ea1efc9b8848923c61e840048f67206a3ea43128cc71f9e001c41e886124d10026004820d8a5e2d8a004d4a501ce4aa4195880b112e01fc416811b00123f5c0d18f1709d23efa037c5a700de074c0c38ccd041a1d4c96c8c4b18e613143bc865b02e21caa106ca8f0b4e01bc0e98c812772061c10681752075083681d94d90a464dc4397916919f60facab241758b4e2a3c0e981871ede4ee40d784f91cfe3ed467e80650c520c04003883d10c2467a037c5a703a6061c1d987eb06e601bc8a0875325b248641ca93010922040494384c5081208341a689d703f20264903827680df2a3c2d381d3260e01bc0c383b30fd64ee40d794d902ea3cfc0d08f171d5e3f3c7fb8ced0e5e1dc465a8cfa99db3d9c27c8523207239fc17c8fa9000e46248a14175830e0ecc9dc8a8f29b205d43978cec82eb0dcc0c383b3151e5364965852318e6437c943840919ed01be0c3814500de45043a99219072a52cc248928701320832037c1450b4e061c1d987eb277233e47b3813502ea1db43b88fcf034640dc818806f23b23ea20bac1871ece0dcc9dc81af09f240e42918c7321be102473f84c51f52275c03283010f6605d43b9883d206221848ca4cf9830e0ecc9dc8cfd0e5e148c2048cf899fb5364676ccfb0a5e33b45b34cfb969a162c611912099f30dcc0c383b329b24b2c63990df250e33de26282c513ae1ecc3878063049219cc9db86a906ee3c1c5a6852f16cd33ce1b986530ee633ca67ac3730802166c88f85ad0a46153c3b6874f19e7275c3d94ced8b1616c447790810f72489c5f54a15942a03440144ce781b21b143a5859b223e1474188869307ce4f0a66ec35d12e9331e7d482f51f9d32fe53c83c514f532f622384430c0a0fca403c401282e4f94403844699772a3c81d4cb78b1a36da65ac42f206132ce77d8eb902223c92652ce7f046d328e7588eb50d9e3aca3fac00503ae0164aa087f48bf312cc2fc4c93894e20ca63cc323074929261ae872c948f291c2978a4898ef1d5c8254c738a9e498a630c1b90c711a6648b948f14c91a4e34c869300c5285650a802898bb1c4c6c94c4f88fa380424048a5914a16ca618c42b2089306e1bf8beb871254f25edc1bf098e2054a8d4bc78ca61964031419d873206725dec4c50a4120c62d98831023d2ec629785b2942352045088f5894bb3aec9af8f26943719bc4f44a1987c6552a50ac14b1b1d284634b86910c85282e2058522888b10042224a09929a20343254a058b5a27560c589d494071004a9749fd858202e24fdc56d0ade2ef24f9c4bf0afe21f24eec4a11ed527560c0802890032a742538aaa8d7714bca1045c990021722343c8c5110e05ec4f082ff14721a1c4628c4d12ba169c4628a39110e05ec35d89e1158a203c57b46878b4e0a94343495d838a0bfa462c3b105fd23061c881e28d771aec4ae8cdc90f345cc8ff46fb8d1e04ca17fcb6d110e27c417f4559a8aa04da19ac8c108d50bfe17f8b6885b316841ce81a90f1244bc11680d901a2130c14081e083d70d741bf83a711264204986908528d6225443c82d90df607ac2ac42ff96d627cc4438a3909662ccc17f8adf13aa2dc42c5837f29fa50f42b689e11126225c5ae9081101254043dd872f0d522db444387890e222314562833514460cec19f939904561dea19ac711066923160d4810b0b46491c9f7877b283a4cbc50a42ff89660dcc46282ff0b0605ec34d87ed1eb252645b889dd29f615b45ae49dd86ba2c3217fc4b313c22dc42c5837f29f616c41ae88ef11f22c34840880d2a020cac39789dd158a4fbc17f8b6c93bb42140d9926b02c6499459048c593ba05ec6c987ed0e262c341ae88c485ff1c4c9d442d9a1024a34310873302ca0b642e481490ffd0b661b19081251a1884842873324d60bfc0b282d903d207ac47249f396d627f451c8b3313e62b7c4fd835f28ce2b142c6908901ce1684a324a018faa0394871923710dd27fe4d082a093fb27cc15849fb95be11b45a849f396da221c2d08981073a074a4f7c7d512c127561af88c596e2275457b486f8e8608ca236c35f096615bc05f868513e64c442a0846d118a203443789ee93e70d7c47888f910d220344f7c261066650f2130c0bf0d0a09824f1c6eb027e0f024f0c56f16a127765a8856f0d0d275e34b869100c527562c58976939718fc3b548878f5e2dba1dec851210a23bc2c6856f07791ebe44381d10f5d26962e78f8a92f715a437783c092e70f9427947af910e1ebc4e58b33134a0d840e3897b16e225cc56249a584f2071c4d28ac516e219e45a849cb931e2db24d7c37d09d526b669a81a290bf217c8a647af94721ebc4d78887038e26b457b49af8f5e221c51c8ca5194630a4a0681c717611ebe4438b3316da1f6c98b8a390fb616643d74887935e0e7c44349af96d2074c4d78b3316d623645b849af9666272c51c89d528ce26ba4eac2a31395274e0c2874d2555272e5b488871396274c1bd8af693a70d841d3889521162dac4018ade9397074c4e5888693a30d0427949cba60e28e42b8868715ee2dac3c5839d0b4a0dec6288a5909d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xedc28d46158b1615cc1d482de8a3716c42c58b5b05171d2c0c393208473001c11c856d298a53645a08c5d095e08342d942398e7a08342d985af095212bc2c6867304722afa106c20d169108e639e800704720a2c2598698851716c42c586151702364c108871d26ae27a418342398e7a08e42578b4884731e440d4873d0002001c1b785a70b62162c30a82a3001a0e7457e80e7020e040407d837b05be1fbc3ad875518a2224c07286930de621c435494f1051608e428d473d8b4e074c3e1873d0ce634ac43d86148e7b001c62e873d16962d945c284af0b163daa3e1c3610f8619cc2548d2b0c2a1d2c34c928b26ad1f0e1b0873d0c2a162c1bf8e2d0d311cf63a5800d26ae12448aa86e199ce06fa30acb4d0c2a2d9a34ccb470c2a2d82339cb3f169e18562578bb08c2315bc58e45cd8eba0c72245c5711675120e2b68b3087471d741d144738faa320221fc473008e10fa1dac4a9101d0eae1c38cb683ab0d845c241778756489a042d4ed1481001e2d38007097e02140ea8177080225040e94177897e166c2d3800103a64c1c0c3911d0812102c0bb8581030215a20bbc5a70b36000416e81d3030e447416b840b081212fc86f872f277232ec54794cb02ee2dec1d98483020212440669053076a411421584370d9e400c75d904d08ef011c85643b5a3ea42ec27943b38b9e17741e986610d3a414c16dd0450d9e413216bc0e5092200320eac5a70fda1fbc3f480d303a506062c0845708b2029406684f082e3487c4eb40d386e6160425f859b035200342b4845709164d5c3aa875b13ae02943d94085800e169c06980851162074a042c5a703a6000451284bf0b3606a46408cef151e32ec0c390df27724474397808502ee15ac0b894ca82ef2a3c67d4085810a4114215843720063aec16d807881a7169c0038299076a061c3f58373142101960c0818b13aa052c069400780ca001c51f41758a9e05c2032c5a700ca074a037c3611481019603784010b36447c0328c812772061c4a08ccd0a9e157c0b88177282d01be2d381d3000e28ccaa3800714664ee40328c8104aa53d404d40658b4e074c2d3818700de061c66685a702ea4ee4003825507662a3c3f5837300ca1cbc3a9876d0e8a275c3d9854f2a3639fc034809b0a5e1a647b38cc71505026e5538aa31a5a29aa034ca67152e34b45484065830e333412a859b2596148c63985210012131403189d7049219cc35484911e9e0ddc7838a42800f169c0e980690b36026c28f84c50ac615842a7852300ca001c16b81d517b50b5e2cd800d283a450485b41d580d2166c04d851f098a148c00381190c6e4dc204dc5a703a61004205840900ca01a4003809b02f64ee416b862503221cbc2e685cf247a1d54330921708ee06840ea45cd800e102c16b862503221cbc2008001277206a4204809b02f60194353869309061244072876308ee0e5416084af20aa473c177847f1c9a001477e8037106a3f62241c00d22821d8a16bd3b903521004000840900ca01a4003809b02f6166c06c84830e5e14440fc85cf0dc21d5433082d708e211dc257903b1862400a16bc02b0d4e11fc726805108ee12bc81d904d1e92001482a852f0bee0b5a23bd4c5169a202c611912b12b6529440690a5074d07e606c84090d260f9c0fc406580d2001c2d3806503a6166c28f85630ac2153c88f8ccd02322f6c9ef41198a9e1a4c06c888280cb169c0e985a7000e026c03485cd080200042058ccd02f611442cd8c81277218940c885330ea61d148ae873d08ee1f0c05a86930e5e039c24889e900c6196c30a8611194a01fc08c88292102202c2578f6f20763ed49c79003208a019498d480b969a162c61187b88c2b09b430a47c383221d149dc8c81298a3d3c47183770d5245a43958a07169a3c1c2598b468e7b3334205862503221d14349840108fe426c90b862b8cb61dfa312c1bf1429173666680d909061d1434983e703a607e60fc8f4e87cf1a4c06c849108fe27a41f3806283f30cec1a381f904ed120e06c859b18e6148426286931105026e00384510b36169c03481750fd21fb43f7869b1b26160c7a285330906026c29187c303c2074a241c4510802120c84d847a8a6706aca24448381b2120c181887f03a505d62748523199a166c2748521098a1a4c2b18c73250e1144200840b000205d450a81c917b64584240417582ea074a274c74b0eda14ca0bac0d908a2166c0d483b30fd61a6c6c990cf10c6477a04dcd931e8a4b3c34d80d9219e0f9c06187290dce1472003c5a7000e05d40e98401031a16b4263839503c2026c8ef844282eb001c2d3817500d2074c192c5ad098a10042918325216e4dc2192c5ad098a158c2b0855f0a9e00345ed809b100d05d62d381d3277205d40348325000d0ffe25483b789662d52192cccd0b5a153c0b881fb26421d2c200859b223e05da0fdc40126e105de8b4872b06a505d600384010b4e05d43f680690a461efc9b84175800e169c034806fa64233d43a587ea80d3169c2e6400986e61c3c1db4007a9b213e42d38a8f00de002481d81d3294a06bc9dc81871ede01a41778ed9000e3f6441e8885127205dc39e8027064901a62d38a8f0012074c9dc806f2076061c00094d900d205d43978177841a33ea0bac5a7151e074c0c3903b02ea148a034ce1b0b36094c27c80e521c6) (ReplayFast.packedGroup 6 0x532216bc401242210042cd93cd107a427416b48a5955e129c55048858316142a3b1c7630a4519a6334862f0d991fee07580e90ff521fe1688f3490c71e242c0925c90b3063442c414b8f1623220a1c34d0286052a430c5cf217121062b88afe8ec713143b1475d8b36420c3ae9422808b011c02284ee85bb166c16e47c988021f223acc75900c520f62008f8c8327064c50e47c98b36126424b921308ae18dc8a2407d80fa13c226ac59d124639fca4b44d389aa134426981a11e8d13567ff81a109aa3ce239ec54f110519be204862f0abe505208cc563023119463cd864386ca2c4230ac58b0b1a2b3a222c5cb2411001e1558006877f19ac99143258b1a2104428430fa182233216bc66f0d9901ce8b08073141507e6321877c8397443ca414119898a4f649db806281a712cc2548c3681370d9459d4079886e10ac74c4055a5660d14041874b28aa19444b04007800e1cf42d381d3000e4ee403c4007877e0154518809b039605eca6285a7000e074c0698615061e015408c8b3d17d63c1c35481f9284e52920fcc187000e497c895872f05ad072e2d381d301a6026c02a8007064a529465d40d380aa28c42d380550f92046406981d2823312cc59b40d3813611140bd94c5000e50ac02a85a724be061c0e581f9199a034ca8d811913d2078435483771079202e2538d2c888b169c0e98055013611144054093812652ca222c09b030e111241ecf071679111622280a1135a0d4a405ccbb0ffb1ff4596419d8b3e061c0ce43bf8b4e0efa3fec52f16611fa62c0893a85e71104023844681371fa42d380070fda074c00692c30fde0bcc04d47e98b4e1f243f585a7000e1c4c9c881d324be061c0f08345224918e663989d7293118ae2a7933889d30574a2d43b386f20dec53141bf93ae391202ac5a703a64ee402a40d389d2190c034c7170c55015602a806901a60ecc39785a7000e18e40e98255061e06fc3f492dd2806509a3f4c917156106fe2d3800703a601a41d9818724be167ca15874f03f2147c08c81bf27bd07e620581f90c490ece2d381d3030e001c92f82d7a1be148c262840b0812046431241cba1be13140c3852318e631743f587790efa1c5c3198693080204640e540d38b4e074c00380690c721f2430a40698b4e074c9dc806900f3001c2d381d300f20ecc2d3800703a6061c2cf84bf0a3e01e43c582d701a61fba0dcca79094229ea0bac63d0c62111a034c5a703a64ee4034409b830e497c0f082012722385c38e82110f3e4dfc183935680d301a42d381d3000e0c9403485a703a6061c02a800725ba2a3c81d8f670fda259403a8a3729c6331c65f8ff680d3169c0e993b900aa169c00387c903a6061c92f825502ea01a4a2f8101012606e2034ca8f197601a4297809a82eb061c666942b0b4e1fac67a871302ea275c54789b900d20684a4c809b0a5e31cc7578ff70ee232d23e4c87b03a51f0e3908a188dc312fc28e807b236518e62bf84bf0c72074a02ac0550dc21cf62d381d3000e15fc25f86398352167c50d84bf02ba061c86f90e51f120c0c31c46e18b4e0efc2d381d300aa001c37085a70e7a0ece3f688f5061e12fc0c383b30b5a2a3a1d9c5a70fda12fc0c390df0c7216b431e876307662dea39ec0550f16034c2d386e10fde0394006805509223182370c5a703a601540038079835212fc1b7815d183a061ca0c90df274a18e40d1835100f11aee1bf8379175519ce2978bb8861f4504179836f05760e540cb92972a52078211cc6330a450646259830e82eb1c4c92f81872722271c1a281e080ab169c0e98055032205d447c880d11de420400393b9047218560068101020e0dbc92f82f30052080406c939105c64cac15f869b138908e62d387ed02f608e202ac5a703a601540c88007064b10040d4836f030e2504192854f0ac20aec8a093cf17b50a2e07388a500fe06e60dc82f3034501560c8820d29ca169c003925f00aa00343f68cba80ab039c17981bf04024b3445280b500fe538c02a419182ea169c0c8828b03a50a7e10187170cb21f22145c00718ba23e440688ef21024ee443d82398c2a08e446c829e84732df416f8afa8323169c0e981750322001c14593b912ce54ec33982388d3333cc3bd46738e260d4c0c38cf4847323e440688ef210218542c585728323169c0e9817511de420400382390321185658082df170908e611c94e3151e21ec1db858b23e24ee457886bb15e50ede5a686bb16b50a7e5c28d3115fd08e65478b4716aa14bc1e294e31fed06464b38b4f163e2d841bc88ef210213ac339858b23e24ee457a4175800e169c11c817503225314a6c8d9302f6509c10887ec832305d40c8851b053d06460c8817504720edc28dc4b316f50ede00385b10b16114448a84011706553492f8941037e131408c419182ea06442fc829f8b621634565419182ea17e40ba82390b62162c5c18007030e25941924175800e05d4a628c5d29b105d62d381d30472001c0ba83b718ba0a7c259819116fa259c48a810b16fe2beca9d8614853f001c11c8175076e31742d385b10b1606444b38b2b284e24540c387eb053e4e3a0c8c00d0e9606449ab84010dc105d6695851b05162e1420081871282333467a81748ce72d942398b668a3712a44b3851b06c213ac49b837906f61aa459587fd15d9146e1458b7e876f)) (q (ReplayFast.packedGroup 6 0x29f219cca41096616c44778b8506722bfa66cc15d13a13356a6594c502ba1c644e84aa795f62a9c51e4c698e325064941877f0ef20afca3f4bdd873a01a40f14aa790ae1a1c2c4837b16fa15c41b08fc92702296486d84af07fe1bcc33a8529168e4dd45b04a7d8b120e9c86d88930a5242045538fbb14f91c961ce872485c7169c69781910ad619d42f0426b83ee0dbc1719125028a1bcc1354a0f8966162c69790ed12ee15b433a835b06be3d645ee4285850a039ca164913a72e3b2a0c4c18902aa03523bac77512262cd24f7c17f0b0d244e587805516ee070c15682a906ba1f041d38895291627bc5708af912262dca4f7cb7315c20e8457c489b80f2226a4e7c33d233926c600a8011033126061ba835880f3260403c89fc9303109421884331d39254675894c1083e3a9244dd5371d5d082602883ee80ab082444d81cd00a9226e06b912e85830dc46ac41558582055489347cd86223c6a3bbc16f27fa4cf2104c1cd04122cd23bac3b1273508265b9820915c117861b8949912a1096ea3a85e104b51c6e228871a841308243bb447d8faa48dc39b8711190a0cf419d8f0f0d1e04dc03187cd0c5e1dd2104c9810412164c5bc420984120df41cf805508fa50f44499085210206d43dd87cb81ce273a23ec98116f108260d7839f0412039c66a420988fa26041be81af073e01542c18b790b260824a1e83931126421484081b30f761ee40b18b750d521cbc12690b306360874509821f058203548bb80628e3714cc37d447d93024e1423e46fb8b36493439383190816226a23ecb790b2611f225ac583110645dc37d447d96f225dc57c42eb86e216742c1878908a2052c29980f701f20354014888308fa45dc028868f00a6091c18387cb0fa61e7c175414b8b3a160c3c484511e361c9c29985f108160354240917706220c1c26284b5029503ce38d85a10b063c6c2f886c501e60c440528c6912fd26262d080fd28c926061cf805505e22dd24a0c155019a03546c7489b81aa220a40bc23b29d621aca3a45578946205a005c00b0aad1eae1af89408eef070c56346e986c20c8c4c486e880ab01545a9470386fe226a02ac05516691bc611394fe8ab30f2426d4055855201540e182ad15f22dcc9c293f312ed14363ea850c849309249f340818faa020209cc3970271155e25193ca89bb1fcc97c44cb82a6056401443b98faa391438986910ab21de2040d26f0e9a02042ab854d0d8e1b0416180630e1e1ddc2654055966a070c02a8ac716e62ddc1be936d09b9091e35f821106220c1c1dc41bf848e490a02ac1bf16f21bc402a8b748de326c45ba8083a5661d2c041830506761dd491787aa837f33646738b35038606fa286d45506e639044c089ef068a143479d87030f5514362a7869113ae1ea42ac86f0837f2ea45638b7916d22c8c2d08c4d15f205a458788f516be2dd4720871319e239142a786750a1a2b840df86910e86283a286c169161e2dd499e884310d205bc11d947503ce0d4ca7f8b450f9e1cbc2864ce799b22dd494d8b7899b32dd43ea8b7884132b1c5b48ae116460824a884cd5966a2b1c5b48ae106fa1644a704201840200a24a0c94124a1331e3598872928321ac4a04cbf8ace126a65ac57909e1211639c884484370dec19182b504362502646c3730d2e180c3d949fd9ff240c42168eb0848b09141c989fc8a1b14ac28648538fb61d2c4294c818fb64ad227ac74b09e931860698a68989715ac4c64c37a16a200a618c35f1925308eaac8cd88e4b0dbc3c587d50e263914a2a86910e4930161258a7881730aec1ca81a90172091c1b793b718090cfe1a6833f05cd303e1518aea980b1c4c9da946f0266063c93f4beb895a16ca5e6c37f06fa2f0a5d3c37906fa2e9a5dcccd522b630125d8c4ad19192eae1af8ada952f1f8c6784a918d96042ca264a83944a0a0a46bc4a911ad29ee109823694f30e4c89c40c1894e16ca005c0c10015299ea888ad291230d7c55a486d8d0a129c448886d24a122462b788c3112249b2529c4a7095229b250ec9590ae515062b78540943702fc55a48f7979a23dc5c64a118802284250cc7130ef11c0e381806294234204842859b258e51ac986855f181d283e0639386900328ac05f8ad08bf32d542568b3e874717e4400426b8b1209aa18cc3d30631065e0cb83a28ab31f542ac434183520d024b9c15b12e526062d0898090ef14a443b45e7871a179a4bfc78d141d026e1ae809a8d770df435d4687800e1a1a457c43b12fd0b0e3a382c28edf1dbc45745d986be1762392c7d50e4923a630c88e884d715b413541dd8b020772182c7d50609282e073921526250b5e9e682d70c6e0e3a4f4c37b06fe0df45ce49c586be1cb24dcc37b06fe29ba4d6c00714a50e962b883610749259e1b08b588a4f0e2c200859b210a42040da81b301ce058c9e6909d0d524ffc29348e58ade15b466143058e1e0c121e5c56f15e50f261e583c911c9258e1bd896692931a0452c40558faa0152345c963074d150646b88f70d1615044a449678d1629624b0d52b1675251606387aa92830d7c4a2493b95362a843598a68927350ac38b806288b7116ca854319a2d20c6249bd4bd01362f5a338c42f0ce1248e0cd8812923b18cc28e48e3808e0fca466c56f10152326359891c916312b469648ab8f1e514a41ed4e727f2) (q (ReplayFast.packedGroup 6 0x31848428f89036a130407387cc80eb01d455b471f8a521cb203acaef06fa15c4403871f122e01d429494d5128d245e61f915b17a91c7e577874b0e3d201e5e9915b18791c7e57d837d0ae2456c5ee93b30a5e16d48818bd088f738b461e42bd8e96148c3bd92cb18e6120423d944f2a7105ce57e806d057a05cc57f463987b600a22f2c09f100d15661be8fac82e71c7c1dc8c5d07962adc31c817306fa16340d383cb12fa2bd457d8af716022bcc5ca8529097a21dc3c285e52592098c48b9129246223c40a2806102ce1cc439a86ab014e08842ac4173844e0df42c683b918ba0f2c57d8b0115e62bb42539311115a3474aae88ef02c61aa4397908502e518e62c681a718ba277c6138c2d184a129c98888ef11e242141108b91185e1e141c5946b2aba3c1c691816300c21cbc35486af0d5605cc61495210a5212f439881670bca48c40a280a70ab105cea1581730c712e4638987d50ba2388ca5642bd954e2bf403682bd15fe027496f816306e21cdc3f4881917223064a904b9197262e445c342bd80da2bf455b82bd15fd2e56580940f15d90af65778b95057a293457b42278e260dc415d875309ee0b94113877a949b0df42c68bcf15a22bd45268b0106be1cb4449852f210215cc5784c198b6a42144498a4c972b1c4c3ea8e23057a2bda03ac52910ee098c47c816f00e92e465ce89e9172a2e44a238fba97d715c440184ad20ed2f8e2c68a1595a22bec3fc8a2a811f023c50a4bdd8b1a15c42d788f12116200c5684bd78e5e058c6998aec8a4f149c4494bcf8ada2bd215eca4d057a2bd2553c06d05312a062538a6280eb203403a446f88de5442320c18d0ebe0c74320852294fb23bc1c682bb1d962c0203ac0751831298e0b788ac8f9734043e592e494c30d7c2b6872c949b54445684075aa222f3a036c07500da071457743af96022bec56883af15fd283e2c18a969387071458246ef8dde0b1203ac1c500ea01b45824191962a2b4c3fc8b1080eb070c0e28a0f00da064403a815d167224ce38c93a880eb01d459c428b857e0c4203aca4d05fe01d42948b3080eb28c45ee85a7166e12cc145893300ea11d49dd819b138529360038a0f838a0ac20c8c1c3032126fe6988fbb18dd0b8e1c48b3715ae0ce4597419180da07140c841c18a522d8a0c8cb3914622cf40c882e3166d064659e8a3116760644003836f03822ccc58c8fbb12b2230c5998b3b0ae22cf42c585a70fd62cdc63484b31a3e2cc20c8cad7166e1a0c0c849bb8e722a024bcca3d148228a461b8d3090af28f45208803145120ee6988b7a8f4333bc19b800080db070c0364473961a14b458343398b161acc3429284866314bc5f5432f8b061a6c2f042bd88e62262108c35f288501b60368afd042201b45894211842201b451f426b84aa436c1af8a288423215c19c806d0b4e001c4dd837b0e3e20eca6c86870b120e8c7d78331065e2d8c29484bd2462112c1ce85a303ee09ac15e89a712f21e8410880e492f34e444e482e890771a1c1d18979057609ac5b1471f8e3e20ea4ddc5a30f1206a42c1869b02f6114489794692586269c8e74979a9b20dec5ab84a91706293459348d5a9b22d3c5b389bf15b91c962b78b56876715b45b1433980da28fc03688570d0e2e041bd85710b120d8486d85291f9212a42578a590cea0b065ab8b63267e2d220a9c7391f76235485340b98eda26ea036c06d05821a1c0a9833914c2317405c872504aa29a41d98a6314de294c526433982a60b040368a2d18ba1c9412a8a3d146a202c521415385821a1c036815315d6317405c872501a60f2ca9d8aed149a2c020a9c33902a625e42868b1692f30dcc69781910ada19d47ac8b0a82a71c4c9c881f7275253fc0a989c886732c441bd868718ba02e43928b7f16aa0ffc592856f14990b060368339058228ac5168a2929d6224c8408d31141e290a160c33900da0b0457584b3141e2b44580846d29fa2bcc2b6897915e9283e389837114f90b061608a0f162e2b4c23682f116110b061b88713058229f63ea80e527ba4bcc72242c18e260dc41bd84b3073e0b8c574835f08da08eca1e85a316b6225444b858308a2288c434880919e219d434a868f058251d436f82bf03ce191403193d30ef61d3c4d34339867228f2526c7392a9d0ce619c8afa937f12a4a7e433980da0ce45884473918621da19cc37106f60e7c19c84730faa4bf457182ff27ba15ac1af85890c4b0ffc7d74339873e0ce417f86250ade15b45aa8b6112f34e844bc46258b120dec5718b7f06be53f486d84af07fe14a45a393db16c116165748fbb15a90ce61bd87e915c62dfc5b0835f29d6162c2b6889321b642042978573168d01b6553806d06721a1c5168aeb09660dec7e48b1486732a9c0368339149a29d45308803214253aa19ccaa700da2bac259839f17ae0dec68c8893210234c458a85711f92456c17f887b17c501b642b8687000e0dbc0e0833900da16141d983610d0e16246c085710352314486d86f30a5228dc66c8a348b0b0d842b886870b1212cc716897506f22bb2036c8570d0e001c1b781c1067229040e0807515fe06a466a858906f62f7425985a50b4e38b42d88331065e23bc0fb93d316ca12f413588b7057e0af422589bf134e08dc2c2806d0132189219cc589073e169c3f5953b18d2531419c83611c5a) (ReplayFast.packedGroup 6 0x2dfc5a384a113ba52ac45682f9294102f638989450fd2239414c83a50179025604a8028817b2d545bf8ae3168e1284a7e406580da023c12381bf166e50ac56482bd017a1a1c92f806507ce1aa416b889321024a345bf40bda856497c228859b0b1a0dec16b8893210a42040da85b501ce058c99184970d52102c94680bd01aa1b845bf40bd8b1a28f405e8ae285af0b7c5be41bf848e023c03681bf05ae0cbc14c83b70bc224421dbc741100e202c06294e30ffa0edc25389669017532c2c6837b297a1f0c4bb84a71771201ea65942b0e9625942f2891129c61ff41b090a512ce2d9459484ad078a14bc4568fc105f2402a3fed4cb0ffa20ca3a0c58d0e261fa44a294d9120a1d041d294e3076e1ff625385f8876f536469683b716cd1f0e4198d2d06be2ba23a0c007148625dc69684a717550cbe197837b100d0cbe38989450fd227ec560880b159d0b5ea1585a705ae163450282bd24be27cca6287410d0e01943f5832f29ee42944bb8b4c8e8324142c68a050b360deca5e8833074e25dc2568893210a06d42da80e702c64934393840b146603543708c0122b63302370c74b062231cc8bb432f968212b46458b6485af497c4f982bd05ae0a641978ac30dc20b7c56646e19126226484088c31a620cc45dd42d7857a0a640328b8f112a422c10142bd8b4e1b840e94203956a200c56641bf848e023c0368abd04060af43e18c9b037e1d02062c59b24be50ac20082d7013e0e9422380f927ca34d45e380c520e620fc99547418e82100404f83478cbe111a0dfcc9b057a497c1c3858d28561d2c2f28a190b6223bc4799085101206cc0b18ccd0a46102c1a380c5037e132c014809503450d1e3a586a3068e1aa435f89391a361dea1a3c74b0b3650ac3e9834506760d1c9bf893900c6534c3bd47c3857a1c4c3f48945192e0e943a0ca191a5a2cf21d2c40105ae027c22180f901ee41cc26582e8857b163400382bd193624145288a8718922a2a15ec007070e1c4c3f48945192e24145288a8706722a32101c06d011e091c55e85a7154e0af41d2925f09061b843f5832f0e82080c65088b1191d1d06464903b095a3252370d25f0e26160c0a580f901ee132c06a802905d2014c87443a58e8225aa15ec387285627e43708c9f24be17943fe83a4840714bc5964065a856497c370836f07ce1b1435f831112721a4c101939100ca0af21f3c0d7037e114492692bf282a00a420483e6874b1d2c3c584510b3650ac13192e502c6039c6668c730a4249341d285f11272158c18880d50ef6313c49446e18e961e2c2cd942b0e3212fc5128cef11d61b843e1809700c529363418367198d2416259880e8bcb24142af85e4928b1f54711463986e23cec4a2424796da023c2038aa7048e2ce431c8b7a89d313a4522c00105b918e631c8387148a2d5c4a48b80948b1634502800102560832502c387122a509c07386a9036a1c6e423908510ea224c1964639990e2e022f0c4bf0b36100404f844307be281422c80f7092d10fe3d0835702550cbe200809f122a110c07c80f70c71091e2038aa71672091c5bd42eb8ada2d82123c08f05d60cbc3f494d9070e0834200809f088e110c3028b57094e32dc69680e7048e2e0a197c7e929b21cb41af82ad15c90bae1b88789011e0e1c2c685a70b06166c0a582eb08a20cbc07380f901ee1fb42f08533036a035401487ad0d1e421442490e9018e224c4ac83db081253ac698843f1801052e2cd87890b06052c38d4247848e4f3250cc4a71761277e3d0835705b9201e56089491599101e0368aca865f0bac19743a58b364a520abc9b7123e1af2047caeb00eb2bf40368075011e073455b89df074a15c4203868706d2201c0ab8b94942b0aeca0c4807a81e0e2c294880693bf0e942038b9d188a07342c685710d0e29bc25985b111de29f4842933d184124ce0e68686900f098c5eb912a880f0e9420381cd17c511ee5298c60880f0e945c38b9d1732162c3fc81cd14890e9655b8aff16022bec0b987e3141e15b457984a72aba1cbc50c408f80ea0aac03a8afd00da0734242808f0f5e162450a408f811e05ce57f93f915e9023e0e68ab7090a023c57f85d115d9023e2b68aff14562bdc50783ff14c501d60b98075011e2bba0abc2bb28322bd2047c9df160101d60368afd02e62adc577840715da2bf40b9806d00ea2adc57783a508f624cc0478807187d023e1be83610b1a36049d985b5036a4cf40b180e7187630d40ab815d0e3223ac04781a292672bf40b9806d00ea2adc57783a506fa4ecc2da816304ca2bd21d2c407074a2bb2203c37d128e058c9d985b4874b0df42b883a515ee14a4a5d43a588f61d2c57d83a50a5e50ac1be83610b1a36049d985b502c62bc457980d7080d0e96177837d0b1a15c413183a502c60be417a85231cfe3eda23dc68706fa0d842c685710e5a14a423d815d1265201e1be87cda7664cf223dc47b14d5101e9658c730a461204203869280eb05cc2b88afd00da169c03a87cd15de0df440387190f221fac1a98a0717a2456c61948078f9a2bf40b9806d00ea201a48bc3610ae21c7a403caef06fa0d842b88807149a1c7c48b4b9182b2068a4efc8d915f51f360368ab680eb2adc2c68aef06fa01d40ae8e5127a61c640ff87cd013a4b7c0b193b303651f361be83610b1a322c1d38a531126)))) (q (q (ReplayFast.packedGroup 6 0x51f44ec46afa81e2ca22ffd08b0bdb2ca44018b248bd723dc5df45cfa81e05bc0f682628a972fec5f28bf315022fda267c2bb22d90f36294940f17cd07b66058529181905965fa852917ed035e06b8ace81e315b41be835f0b1a069ca1e8e2d0e5a20cc4498895101a14a429784a7210a42042da81b502c6039c2a08785251a4c340ed86ab0d5e1b44369872f01e22c849908b1a81e34204986878500c2069c4af81650e6608f4078882511121fcc4db854b079a07b426785fe8a832dc4a2f8b4c8a4f0df42c6856d138a083413f8b830a4e50f224ecbc70ef5002e342800a88ff295452d8a510a52121451c43f1957a2b342d38ac922b60de49a58aba81af162c1bf80d6867f12140e9401f803e169c79142e796c21fe45b242818d760e9a13fc1c116d9092e2d985af09660baa119c87715b9085663f8b2683fb15c457341e58ff6090a0ddc52d03821b245c08b490cf62d5a0ceca1b296e2e22082c4a90a8103fe15d92410996031e0d68c04803f070c063801f021603fc1cc847503360ba419f93bf044608c4150886f0ef503fe3838232818f007c06381c50b4e042c9dd40c7803e04141b881bb033a03fc23a819b03ca4d5c36386c1018e0b9c17482bf0b9d079623a819b06e24d9ca2e81e503fa48fc1f880c683fb060c0be839903520a0413f824b0bd907961b885a50732506c0f282e6820b07141db801e81ff03fc08284cb296506ee15d8185248211d4a5980ff0995007e99881bb0b4e0854070924727724fbc081819f050248fc0fe94d108fe1c1c38c801f0cbe538a23fd247042a03840818281247e4fbc0cf94d103fa385c37993b9021606ec0e2839908fe12741ef951f054106760c38b91033908560dd81c50b4e08549f787eb277e1b841208707218216fe11882e8876b0ed43bd401f846e007c2f54215837607149dc93ef05fe1d942c486e1093a0ba40ff82411efa531410a85bf0b5d12769dc81bb038a1bcc24e847e8dc3168c9de447f85fe162410a847e833b497c0ce46c98ae22e022dfc8ef21022e0c7dd8b2689d33eec517447fa98a11fc2d741bb83761c4c1cc923f0216491c2d193ef0502271c9df824b02060afc12089ff01c10fde050865f219a1dec1da83f2861315b443b84bd061108560e082fe83770dc43c481c50732169c3f688f5277213a4070810b248e040c140923f279e1c74385834d04820a8410a85bf07ee1ea40dd44e991ea0dc43c484e888ab44a489592e51996098a07ac1a70b5e23bc84288f1071644a48958d2328d6076c33286210e62141445c9231014e222a067cb67281e2c7a059c24b01ea115406780b28d7f03f448a4673857629e401782e488f30dc439b42338e2e11e411980e48caf40ec7b78501204518e620e90248bd7272c3be44798e2e1c1c3b684788b9f07fc119447f88fe23c2283cf670a0e4062274c5830f5a491c22881ba89ab195c32e8062893b1c843868240837706a40dd42e7873206a436480c705cd11fe8458b812a622b9223cc23326ad0fc610a908e87731d8c28f43b78b4e469a144c58909660a249fb43b58b9e172c3b543398f16168424e41df8fb223d207cc37b29d6234c9cf406580ca24cc047806d00ca03e456281df15be17ac19c41df80da023c03280f9158a077c66489e10769077e0ef81cd110d0ed64828339839a28e20efca0f16d903e604780f900ca077c19c81cd0ade0ed451e88cd14850ce604781df0ade03e41da858d00ca0ce40e68007076e23c49888a3c876f422c42b43398b3a0e443ec8d29039a1f3c354875b147a129c98888f310121b6c33a863881f301940ef808f00da0734003812f01f2289c55a9299159904be55a8acf15920e2419c40f9800e11741c8859d12ca04ba04ac0f901ee025216bca3516aa34bc5ad41df80ca073416b8065011e0edc0ef83b929961fa4a6c43b98b1a0ee454d893b135a2a8411d8d2d00461d5c54741df811e077ca658a3507730ffc40741df92ca16741c88007025f0fc43ec8d290a9e1f3c3ad87550622077c35f863903fe04bc17481a109aa08da1dbc08f00ca0b5c1dc83b709d2531423c83870b1a28f45bf93952946212450e80c488f3001c48283e792f2290a1dbc06505ae023c1dc8a0f0fd20edc2b6825516ce50345b043b9811e1e2c242859d08f20b74a6283b7947e24145bd43a5948224145be432f870e16340da92e5109215b44ac8b6725222d8216bc065011e01b456581cd158227cc06a8a0f000e121456782d7065e291c697867317890cbe48a9427080250ec60188830a9e16b40cf8346864b080c56442d791922b22095c78b02550af6566896315690a7e2578324848f02a401442278ae22b3206bc89121b503562b68ac280cb01945b58065048e023c03680d5158a0e1c06b8b3316de25245a840d793c22ccc5a880d7094e0ee46968b7081af27845a88c3115bd035603282ff048e023c0368ac5070e2ccc06a822701ae16345b78c8b11b2314452c93b3095a2dc43798675036a2d0c2d0824908fe039c14f8727026e2042113c1bf0ae22dba0dfcadf22b62dba06ac58d18ba27e405ecb710b522b7a032c247011e01b40df8b3700ca2b2405e94cb0b1a0dec16b88931132421446181b50b6a16bc073816328be2444062cb610a5e2d1a05ecb3715921c4c11387e9128a02f434380c511ca16345b08b55164a) (ReplayFast.packedGroup 6 0x42042b98a32880f15b42c485291b750eb61bd837f16010ea60e181c507524ee417f43a9838a007c43b88ef11f24204406933105131614197828906d32cf47dd8b18865f2c5c7dd8b0285132f84a748b2a84673eec1d48be0842b0c8c5934211896634820efcb7d096629020b2cb7d15fe0a24520415396de3eec5c240f982de054a00fc2c7003e01b40ef80f902ca15ac10892fd044d08460b2856b01f2077c163801f00ca16240368075044e2a5c55a81ed957a2b3c2d48ac882cb03e4163801f00ca01b410a852915860b1c00f8065042a14b411981ed00ea059411d80f903be1624036815d0e324f4ca8281e7065e0dec1af94eb1f5e205c10888950cea02d4232908b1b5e17ac8ad8bc0865f2edc5d683ad265e2eba119c2c7003e019410a852903da059407c81df00da01d456193d328d2079c33a88171579085616381ed02ca03e400f80650b1201b438e41ed839a0b1c00f816501f201942c4806d065e06720d9c58918b5059607c82c7042903e620382c7003e01d41c381df00ca162407c8571298a07f4a65815d0e324cbc878852d140e059424594bd29d6242c135889326161b1a0b2c7dd0e761abc5c240f9880e0b1c00f8075070e01942c4816501f207b4294823306d21b1c0b181b310864214845889329d60f3659d8803166d0da65988b6522b62d82119c2c7003e2a9c07cc0f9058e077c00f806500ea1f740e681ed0a52155451b890516c107b616380f903be0594203801f00ea0e1c032858904c616bc0b1816f11e2251c2ff40f982ca101c163801f00ea0e1c032858903da08cc2968529079a0da407c8963109e4e045b38b4d127a2d6a1b4c40703be2cc41b48b2c879b077c5b28b4b06d31c646328352846716242d788f111f2422c40694eb16762cf44b0878306ce019c34480f483db059420382c703be007c032807506d207b415d838d283208cc29481cd16ca2d9c51b8367113908ce1c682bb058e01d40328589294616bc4778ecb039a290a0f6c2c7003e01940f6852906d2059420381df00ea033c9e9941903ce0acc0e6823b070e069c1d2878306ce1fdc1fc884310ce4cf49c6898714fd07b6163801f00ea0e1c03294a304c605bc0e68a2e82cb101c163801f00ea0e1c0ef80650b1213e41e681ed128e1d340b18263036614b4842889304660594a5e83a682cb05944118bf0846720dc3ee822b26b107b61e68407058e007c03a81df00ca162427c823308f214b429485a70fd611fca5e81ed0e320d4c5ff8bfd0a6230020f6c1ed12ee301a23fc16517e21c641a94479879a08cc20382c7003e01d41c380650b122b5ca5e90da84670aec16381df003e01941b4941904660e3415d88ef1d962ba21e6c3cd080e0b1c00f8075070e077c032858909f201b42d3847908fe14b42e7815d0e32152ca5e81d30d8e058c3e3454b8a964cbc5f845cf8a5213e40b28c090f9a2f9a23fc3870b12098c2d7816f11f22fb49878be488f30b1c0ef801f00ca01d41cf87dd039a11e4294847f0aab1c6488893d288ff11fc4828c0688f30e1c37043cd8b9e101c16381df003e019403a85a70fd60f3423c85550e3214b4363877906a6058c39791871801173e163801f00ca01d40e685558aaa503c527940d17d1155652f8905182911e61c3826302de15521e6c38709f20f342e78554880f077c163801f00ca162403a832f080e11e42b5856d25fa1744364881909062d9c2d482ea8ba32b745748819281e2b5223cc5dd065e077c163801f00ca162403a85e70a5211e440c85d116ce2d842d48b3088f30b1c00f806500ea077c19785dd0bce14a420386c908f227e458f8b6115022d3a364c2c7003e01d41c380650b12033c363816303664214424889312b253ac4df8b3c8cdb330c8f88cc48bcf0e1c2c482630b5e05bc47c880d29d62cdc58c88c90ba22cf22eec2c7003e01942ee85290a5a0cbc0ef807515ba2b8c56b8ad908f21f0c25393db15b50f3627c83cd03d91776163801f00ca01d41c3826302de077c5718ad511923224574455597d223245f74407858e007c553832f858e077c00f806509f22a5c2aa854d141e1f8c69287130f121de43bf865b245e34a42ea86a10bba19b42f3876a83bf077c163801f080d085600f806d1569077e163801f00ca0cbc10a81df00ea2b945c08367167253ac4b188950377422c0dd432f865e077c36446c188a21e9c97785a11f26125a197c2c7003e01942c485af11f2203403a821503be1c3457382df15ad08560e681df058e007c03a8b81147e12dc5bd41df858e007c03a832f00ca20640ef8ae5167253ac10a889283bf0734163832f03be206400f8075070e057403285890e161b040d9884912b220ec5c1470b8e1609549c69085109223bc4ac85b310761c862598b7e8e170e1c27c94a304c62aa40b788c916550cbe163801f00da2b2c38582c7003e0cbc0328b631702245c59c470b839a0b1c19794c50e151c7603a85af11f22034a758abc865f0b1c00f806d15960ecc163801f00ca13e413f832f00ea16242d788f9101a2b94386d4eb16710846a75886b04210cbe0e682c7003e019427c827f00ea1c34a6c8255132603b4197470d858e1c2e00f807500ca13e413f94a3147d1b86a51826302de293a0cecacd15921fe45134105959a289c560819d02091b1e04e92de803f0aa400f46c182c6)) (q (ReplayFast.packedGroup 6 0x16d4a8087bb0b66058c39786a9095a171490a824d16822d7404f80cf0766080e16180fb178e4b5a0bec20302fa003406a8ab515862b245658ac10a5214bc2538ac5157e53f4567874b071d05f6101800d027a05f4060c00d15922b040c180c0840700341038ac30a5214bc1014207801a04f400680d515862b2406b8183066221dc101cabf122a2b120fdc685044222fc2ab83c50a8e15244f284d883bb0df400f943d15a506f600f8ab883730df40d38a490a7a14e42b694c515ba50f44498895210a21c446885b502c626242d08f1b0e4e052c5e786a907ea2d7411d821b1bda0a1ca4e8b1f0566081c39783970641060e0068ab511e223e4845880d04062f84a758abb156e0204565417d81aa035a09ec01f16162b4c5308ab8821705840d591b481f708741c989ef005100360e281c30b4e007c00681b901f60ac45488f310d96313408593ef2662491c070813d030605f40818029037a51743f792570b020f7c27984ef014a100c24f41bd873a1e2c0d487d5037a1d0c3a4837509e60fa410b41bd83f608649ab40fb838a00340d487a1001a15fc0dc839d0b4a06a42d3833912fe130c0de80b901f61fbc07286c50ece061413540b9835216944bf839d03ba1c5405c81e283bb06a42bf833909860e744e88973139106f60dc800d003e07740d4857f0672130c2288341073a09449ab81bd08ea07840ad84f30e7e433c02194b2837b09449ab81dd05e206a42bf83390986519c1ce85a50f1606140c18f1b037a04043d180cd13a109460d485a512fe0d0422883110d2a535a0fdc21911fd06f6a2e948d04a106e60e2839903f606f40e1800d03520bfc2cf8187097e147c8d9863d0a164ee4409818103725394a65872f2956553c60d8753167106e61cc800d037a070c17f859f030e46cc9dc806d10261cbc0fd83a903721d4c54941b98b16306c0dc87b912b620345f08a3087530e6400681bd03860bfc0d484bf0b3e061c28f91b30c7a142c0c0872f03f6532ca558a3083f707145748399035200340de81c305fe12fc2cf81870a3e46cc31e850b03024ee40fd8b8516024a645ad4181897e06044314399837a070c00681a90f422572049c18518ce05540808107019a024a1c0ca4309522d6a144c233164d09ae0f0815b07ca4f5c8bd41fb8386290a0dec1c504d606f40d781fb07fe0a245aa8ae3124a2cda144c1bd04d60ffc0d781fb038a16240e1801f07024c4446688ef11e623e4840882d101a0a24633933101ce200408d438195b62c245978363046625dc58e933115e509ae0de81c3003e071412a8a43145a28f451a8a31094e009a0fdd0d315d22dfc2368b5a837b07140fd84f9001a09ac0de8b8316f62ce4572858906be25dc57e9331164d09ae2c481c3003e24dc1358381164a4cc4158438187022b5c3fc8b3a87030c9c4bb88d9075e0cae9988b28864f2ba45bf87f9170909ae51783e7266228aa0fdc26b003e07140fd8b8304662ce2162cf6d20721404810426b85de070c006801f0b4e07140fd826b056106f60d485a30f121c444b9899b037a481419d8326837b1e242d181a90e2225cc4cd818303364cbc0de8f1a84d706a42d1897f038a0e64085924727de05f4162826b0fd60dd4195871504823c6a195c4f308461dfc1f18655042d09ae9f7810b08a2168c2bf81a90f121c44279821587c60a6a0fdc2ef162e2b4c1978b05070a511a012c52d1971008e388809f26ea0f5c9f586950bb50036006826b001a2d8c011887b004a003401181c312ba2b742c48a3700da0d7457a837b29d622644618b61049611b4716953f05e25312012c00d04d64ee400681c312ba16245b1800d0046070c51b8add16c21fe42368b6514022d3a006c1fb038a008c006887b167100360fd802310f62b94195806d0386008c0fd800d01ce009443d8381030e1d7410a8afd0a362dec4c285b308da1aa4106942716ad0e061ae88f9101a346457e4025945228ac1bd94eb112621c48bc86a9004a28fa195d3b903f707ec19581c515ad0cae0e2832b00da07ec01181c305fe2bbc43b88ef11e221c4468908b20d22cec59c839d103a1f5458c80e521c60e04354872f22f24d74853432b83f6008c0e181c5003e270c17f887711e2422c8348b3b050b460c59c41fb83860e7c17f887711f22034478908b004607ec036906906ba2f8468c8aed15fe207457e41fb83860e7c17f887711f22034478908b03f641a45f0802306564cc46268b290faa08520fdc1c3073e0bfc43b88f9101a007c569943d06f24cc458140238046007c5858add16ce0d8c2c581fb038a2cc49dc8af512ee2d820fdc02303f609ae0e28b3083f7008c5ae8b67038628dc56e801f161623541bf8233287a2c7c4498185210221c4a808c530e5e1aa418e820726622bd411d82848047008c1d4856d038607145778a31167a06ce6978b3680470ea4036835d075a11e463380e7074e224c44a88710046150c2a2858b15d217645804023875201b41d6835d073e070c23c818518ce039c203839f075a06cc17f8a43145228ac2c5823b004609ac354852f03f628ca0d9c56d036511e61d4806d08f2150c2a2858b15d22cac10d8b0088f30ea403683ad06ba0e7c0e18479080f0e9c4499081080e0bfc2b68dbb1c5a2dfc2b980c488f30e7c1d6840705fe15b45218a2f0b162f846dd88930a5e) (q (ReplayFast.packedGroup 6 0x6fc4bb83a726222ba44498adb025616848428f1b0be22b7c362852d267a2b9456c8ad508fa1d34141933f07f61dea05dc58d06be544444988951132421484588c30b6a200c988816301762d64579897716b602f45a8826516ad02f699e80d68177544444990850b6a058c44a908b10060d7c2c680bb017a033c0958b6c819f099423e8b6e817b033c05e897702962e12067cb010b8e2bda05dc57f2a2222548458803112642142da90810a5a4cf405d80cf01e62e040988b4881e70e5c2da816308fa1d3418d8b4b069a027c1eb87a7088610144a040cf8bda2c6c0118b268177140ca8080bb170900960128ce0818b051c28740bb8a5a140ca808b8300462d32059c00b001a02cc56480bb003e003455c835d01822ad45608ab7094e04bc4ba85430a8a162410d8ac513da2aea05dc00d156a2adca758893112a42048458d31064a2b3c23e8aca8167003456480b3001a030400f8ab9156a2b042538027159e0fc462687d5159502ce030800b001a02cc1bf80ba8167003400f8ab906ba0e9c44988952102422c1928789016602ee4c48ace816702cc2c587bb0d520ff490a8499158a06e42968abe80c3018415480bb018a033c078c56f16a903162c681a7003e031429e856f29960f2c5d58b0915b625dc10d8b5b01af2c746448b56819f292407840bb801a02ec060c56f158102ee00f800d1572030406b40618016043c00f857f017603ec0d3858d06fa03cc067853d15f626cc5718b1104760d7ca1e8893112a42141fc88690b6a06d415b806101de096c0f482c909ba027474840cf801602ec07d80f30b1a033c2d740f386fa16340d3857f018a15c409e835d037e0e9c2d98893095a421484085b502c6060c0be80f303fa04c456c40f386ba0e9c44988d1095a15fc22885a1025617c478d87270d8a03cc0c4c09f07ae4cfc2248921292903ce1fa85390a7a2bc48788f931686086c079850916361cbc4e74183a5222bfc578802315f904f606285710b1a15fc00f8a6715a6023c58a889906be25dc4618b170b6611442d085f11e361c9c25686c512422c1a07dc00d1592003405d800b0afe007c07d8537044e2ae455a8ab703da060c2d984ad157e04c604f83d708a216842f88f1b0e4e4fac49040fb801a06f400680d70f16060c1a585af0b122b1205dc00b0176031409e857116fa1e2400f8b11016626241fe8b7f16d608cc5bd8b250e2225cc07d8131096904f60628571027a06240fe81bf0b6612b456c802315c906fe1ae8558831303142b8813d06fa50f423788930b66421425685b502c606244c4817c83130df4a1e8893210a16d40b184ad210202cca80928d0e5e1aa478d924d242a12640dc8b4302d206220dcd459080a03320c4d3ed21662c6a0bec541169a05a404f83d70a1e2cac0a3c443080a062209ec01f14ce2c5444c88c30b6612b458380231625033e524801f08de2f7a062c58d0b5e23e44068a4903b902ee005800d018a02ec1138abf00462b2a062c00d018a12b456440c5801a007c2d988f9101a2ae455a8ac9030653a456740bb801a262406b40a78cea4cfa041c00d1579002e0628b31017614a4297800d018a002c0538abd0b1a007c5828b3716722cbc5778b2d166623f41718b3b167a1f2404140bb814e002c0628483001a007c55e81a70b1a16bc4788869160a2b5c59b8b2f15de0d8c34284a710da08ec1c3825d0c1a32dc05d81fb03ce058c596945f013e2ccc75781670fe9029e00580c5001a2cc4053852f0a522cb448a8b32814f120c55e858d0b5e23c48458ad7166e2bbc1e688c9167a003e1788b3880170314006800f00162cc4294852f003e2c1455e8b3716722cbc5968b330b1a23f459d89f70d862cf2005c0c516620314241800d001e2af42c685af11e2422c13c8ad7165e0f3414280c5166e129c56b8685090616342d788f121160f344c5801f160a088445f88ef2102421408785a7167a348ca35930d0e5e002c596903b20661fb43cf8a2080171a141e285570016151c0a384da801f03140078b308057421484088bd28d5003e00780c50a5214bc59686bf1665003e059845d018a120c006898b16622af459b81a70b1a191c47790852102262459e878507163404691946b261a1f2c35580610e5e2ccc25e836902ce48c407d80a7111600ac00740c582fa033ca6c80f106ba031456d8c9315c50316a6c80f1149211bc09e8b61018a14a45b58b7b0d860e3c3a58b7e827b53642c685b12a224c44449953f0bf242141dd945e81e3007c5888b0918622b4a067c17d019e03c456e85290a5e2b7c48a8ad881e305f406780f1027a2d84a8888952116200c5b2898905e2052c13f413d819e04f41ae837d0ada14a429783a7112a422c83481bf03722df20dfc98905e2052c5b641b9969624540df40f182fa033c1be858d01e22d9ca888893210a42042da95010f76058c281872f0d5217145ae40f182fa033c09e835d06fa1634294852f01e20e9c4499085210216d40b185412a021eec39786a90b8a2dac05e8af681e314bc294837d0b1a09e405985272a22224c44a90852102422c2da906902c61504a8087bb0e5e1aa42e2921516d62dbc5a180f1049a027c101413d803e2c2c294852f161a245458340cf86fa1634006813d06ba29240dc856d298a0bac5b38add2a2225dc4498899179e421484088c30166) (ReplayFast.packedGroup 6 0x51c4c68b4c828f50341538af0825f002c095809f002e051c5bd8b810b0204bc4c68b82825f28fca06812e828f002c00b809f025616349fc8a41028e0c9c1c887dd140e1c540f14147a7f2290409ecb7d281a051a098cb470ff228ca06bc12b013e16346238a3d136612bc06b8165064e24fc5bd4105a7f22c4a04fc1310256005c0068acd013e0674082878b0b120b743d74131801a002c00b93f91595034e0058787002d020684281a70716348c0f283f8802f00c400b8adc8063002c0e680170ada00c45148ae3120a0a9c5684031801a2ad400bc01716c6005c095800d006228dc561858d05cd00c6018800b002e00345618081090a034a040c00d0016005c0188ac3026216345b08b5d0966020484288ef189616c2040c79110a24cf40b98081163d04c600580170062003456180d396ce1e445b0940d054e05ca018c017025628da00bc01701a61634018813117021fe45bd4131807600c606980170ada04ac0058131027a00c424288870a520074a518146806304ac018801701a604c409e858d064e052c834801d12862844443414b8ada034c00b800b02560e940a3c2a715fd04f62c6801f01f104c601880d3002e04ac005801f027a051c24287dd110e14a451e8a410df21a0c0984147803e002c0958031002e034c09e8a4310ae29044a1801d142228e209eca7514e6200c4a1894b118621dc51c8485142229da069c00d1596005c2b6812b00160034513809f090a221c2c48529159a0844564409f8c2a067200bc01716f6027c2b680d3120a005c0a340d3801a005c565409f825628fc00bc0310ada04ac005809f0296055409e8165095205f4242801705ae034a0bec56d16d62bec29494a282cb203c57d41558b1a002c3f1856d120a12cc2d888ef210a0554242816515ee4cf4864874d15d90596a36800a82ab12cc2b689050fc64324153872f2aba2c0200bc7e306da005c91b87b10d1e194c0fc414b825600c400f809f001a2ae4564800b073e00340a5858902aa121456241558b16434a0a5c4b306c6002c3f180310ada00342d888f110d243241538ab7047634bc1308acf15821d2400b409f8016007c0068a27013e14a451c87e3027a0284864865f219a111c3a98f7f194904f6153800a813f16343f1856d0b5e23bc840835321921c3c397930d1182290a018c031041a00c45a4809f0062002c006813d1595051e097800a827b15b414f812f854e2bf204fc031007704ac51f4031801a00c4005812b0a5e15b45198abf168e0a9c4828af08063002c2b6812b001a00c401d809f090a18542d7819d11e2422c8348857074a0a9c1d7409f807600c4095800b001a221c04f87dd003a2b3443b88ef11e2421499e929b0bfd027e09588870ada002c00e8b85054e059201dc0310256002c3f18cbb002e3f7c00f812f19c619547ca863f059e08dc0d08f4a8063002c00f809f073e0ec47ef832911023c740978f95027a00ec0188f4b03423b0a09ec1f509ce17dc098d0672572418a097cf7f044608bc118900d1f723b0c338905e81f30644516409f8ada002c09587e31976005c2eb800d003e0a9c67186550e921d3c3a8937920be03e404f90650da6315207ccce30caa1d3c31e905f013e106c815409faa4a16ac477908101f2027a095c1cd001503e658b8b0b161a03e458140fb8ade16342d788f3101223c44348363095202fc342826101f6097c36f8831066610bc1ea826281fb32741e28c9081f7129c19a931081e70e2c97285032095035e2c687f9101e17ca067c59d0802447c2f240c586f62e6a041c35d2685007648488768017002c0068298801f40f47fc84671de5002e041800f165e2cdc253800d157a15bc00580e701fa0eac577400f801a020c55e858d15ae002c0738b37003a2cf407e8aef070e06d4421908b001e0f3200ec0e71a46211c43a80fd003a2bba05ec17f02a9027e5d18ba51a62023a041c00d0b4e074c04f800d156a0d7c0418ac10182007c55c800b1592129ca7d80fd159e2adc15e8975159632242a1854504362aea041c00d0532020c04fc58d0016039c1be81b5210a224c00f927714cd020e006801f15722ad400580830a8615142c58589159e2b1407e8ab704362aec0c6875c8107003455a800b010603f455b94eb112a422c19282f11595020e55a81ed01fa2ada005c00d0b4e002c0e94061856a279c99e4023928600ac033400b80c22cdc005806101060aa4011809f0b1a007c5828ad7165e1a14253931111fa23cc59d88090dbe191459c87110faa1dfa04fcaef05c62cf2011c061166e018456b809f0552020c030800b003e2c1401185a10be204ac3938f1b16661b1429680bd1659008e577857f167a1acc69887bd278e254c58c8163211605541e686fb004502ee90a83192139027e154808300c2002c00f8b0515ae2cdc577809f167a17c42d08f1b0e4e1b1405d80bd88a215fc0c440bb8b1a2cb45f5800f1675027e69887bd12b22c6446185b3095a2cb404f83d70189008e599852d1672008c59640b3910a0602041c08300c3002c03080b3055202ec00f8afb15c62c44a75835f112602f45bf80cf16aa15bc46e883316fa12845a385e116d605a45bd8c891649033e0958b6b0a5a02745bd82fb168d02f684285b52102171ca80850316d502ee15480b300c2002c1be858d003e02ec5698ad106ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1e14047858d034e16c4aa78cb70c3a3c1c47780e90d564214a358505116e21941218aff15da2bbc1b2838d1225059e0b380250102002c1468afc82cf03bc00180250102059c0478aff003a2bd20b3cbcf00160e2c047858d0c3a2bbc69b8afc81df0624012c08100062144424895901de5034012857105d603ee005883b051a2df2012c00310a221244ac80ef251a03b4825940d10860204a51880f095e009407d4149835a0432012c6b50d6e1e142c681a70076002c343873109f6223422581490f121a6c14692f500490526845814918da3154321867a8293422c1c3845d034e0e941b287990ca2076c0c040fb90a2503484288ef00161a1c07ac87716c103be07780f381ae2dfa018c0d719b600c4294868681df000c0408905096e15b4065c0410117035c0058b85051a2e0a020c0d716cd000e5158a2d02aa0644040845d0196290451e8571003a0d943c283870b1a069c8f886b3149a34b4464895312aa256484093c710e612b4281850109fa422c0ed816d02ce03cc33e86770daa22d43cc80ef089e222c37a881b10421ffc45188b900060f3c316827b0fee022c16682cb0081032e51e82550b1a47c44ac88c310ee34b4256800b08ba1a6c51b828d058102062c681a7030603ec0b9808f08f602043c187910ae20d9444385b111de23c484587990f361bdc37a80cb0716553c783802b03b6188433280f5136e23f463a40cb811e035c61c88fd188902060c48af303062bdc2ad88ef210a51ac23d838b0ade32dc783954f0c421cc4282855b11de00ac07480eb011e032c577808115fd032e2b7838b0b1a36ea040c08127f22bf2040c03b034e15bc2c6855b11de00ac3c29231089a4214a35816711e208840478af512fa0f2426d80cb02920b3416a80808313035c58041738306035c42883bd01da210c424908b12b205cc3c88571096e221c4078cd318be285c825928d06ca00ec39887350d6a1e643cd81818dee246c2e0417390a221244ac908511de03b41de858d01ae0594a06904b19a23324397873910ee24040058c7d199e19b4658837311f61c442c0921f0d3105961de80d716b503ee2c680fb02ca023c53688fd14d1059651a80fb0b1a05cc466816482e7035c5508a7711fa2aba07dca2b030628e40c0818901f605cc41e93f90322059446688c90a522a620c8c0d7148503ee2c680d703222a8453880fb153506460058373030628e42c6856f03222334a078a7306ba1c7c4198aa3151e3d64388869114fe1a5c0998a208323035c53b88a519b9062606b8ab11556233454e418181ae2acc55688cd153d05ce06b8a8d15122a1c4668a6481e303c40b940c786de031c07f82bb2442490410040d781ae0a8c00540d781a6035c036818881af06440dd80d300161a1c0df801d037a0a8c1ae85890302035c51e8afb16c20dec05c862481af034c0058687037e00740de82a3030214341ae858911fa06e405c80d7146a0ffc4ba41b9946e06e457a41bf837a002c15181810a1a0d7406986870b12077c4ba8afe837b002c0c0850d298a02e4a6541bb8322052c069800b0d0e06ec00e858903022cdc59888fd01722cba0ddc14b001606042868b3a83730dec716418181a6002c0c481b903020b64005814b16720d740c182ff0e4a05cc47c880d1a3206720dcc14b1672002c5bd8687147e16241ae83b31c5a0dec0cec2a315f90646069818982960a620c1c007001503161be80c4830306040a583b6830306045c0814b01a6002c00382ff147e2bf41bd89bd0b120d942b8837b05be22540dd90da8303052c59c417d854a002a0b9c589074616c20b2cb55147a2bec1de8ac882ab1a1c005414b8556002a0a3c635063904f613e813c80c3069c0304141896612a45df413d856a0e0c3bb41318e961df2097c33d2a5904ae99f8b4c81f70d744bb40e58b4a039409c87ee81f3487c24e40d795fe23f457940d3855a002a065c529061103261bd8286813f06ac122403b84a600ea032c2c700c901d60a086ee80cf0b1c03a4023808e10ec84d84e100e2038c307822d07dd005e0d48bda8007032c00180c88017003401d809f003e2ad42c6800b002e2b9a005c03b00162b6a00bcad311fa2b8a005c03b15ca002c00b803b013e003455a812b02622ba40118887258a2912011c03b0016005c04f81fd15ce04c4574801f15a60d940068ab508ba019c56c8023267d019e01d800b002e04c4574801f15a60d943c1800d156a1634296806701ea19f4571409f8076002c00b93f915c900ee07c8b7b025600ec07c809f141a28fa01dc03b01a603e45c0403b81f22e0407c8b7b003e005c266809f01ae03e40978b8300764b14259858d16261c945ab8b6d0b6203ec01588ee807703e401d412f825603e400b80d7013e0f5c287933f016a19d43478b8316f60e2c2c0858d147e12cc4ce894f01ce1aa490a942f014a13b207cc09f025e002c00b93f90b1a03e419381318fba192207cc01f0256002c00b93f9013e04bc2c680f906c6035c098857111ae1fe45aa8337267e221c011c67b0cea008a098c00b002e4fe404f813d025f002c00b93f90256027c42b8943210a04bc24287dd110e4cf494d8a2e825f005c00593f902560f9c1538a2a804b2a3c16e802481af04ac04f858d025e04c409785710f22035c005412f801604ac04f8017025e2d1c5198b4b0b02) (ReplayFast.packedGroup 6 0x2458580030012035c2c5856d145a2c4425985b111de4204065803b065d003600480d7162d0026069801d019614b400580090006009c0338025054a0034036857101022cb407a8b4681030d942b880cb010208cc07a8b250ae2000c998867b14122b22040c0cb0b122cdc25980a7029901b651888d914790036005800303be0a94065800301362cec041837f074e00349988acc804b019c06585290016000ca628a37004a03d45b04067819614b4294858901ae2d9c5c2836501f6053433a812a804f007406585890012532c033806d0102009c0e283ff0b6223bc0158ac111fa2b22013c0cb00ce0204a65858907fe16c447790810056009c7dd858901ae0da40798b24804f000c99880271579020651a80cb0b1223f451e406d8196019c0018b591482156c477908100563eec1958acc80cf035c0478b848013052c0698009010201b400580cb051208cc1bf858b00ce28bc592828d0c221872036c01d010200245188b3901ae002c065852906d22cc44ac828d1186156c597400981a6055400e852d0a520204001800b011601b41ae837f001228dc5b084b3074e00349988ac280130dcc2c087111eb200243488133243e1dec32a89d680db0dcc598806d1659022e00e80811672070451f80e901a90206069801d0116035c5958a43167a0de406b800b019616242948b8316ce0a345bf80810c39022e00e80d70016032c1b985290a5a2e0c5b38b4d00db1c447ac86970d2204cc07c401d81a60074060800300160a9403680cb0b12035c0418571011616ba041cb3b04662ca2036c0cb0b12035c5958b850ae216bc47788f9210a203499e8be121a50106259868a803b052c00e804100da020c065800b01ae03a41ff85b3011723bc47c9081101a03bc1b440838196162c12a85af11de4204274406d8006002c152800b003a03a40368041003a022c1bf83ff0b66020c47c40d58e4a03d45bd408b80160dcc0018b2f0ade12a49988abd0716557422a8b390e5e087c38881711eb101b6020858b04aa28c41ae94de8083007406b8a43019601b447788f900824214840880d16562f8499e90e106d101b606585890016035c2d7890101021a6c095404180160dcc06b85810f2223cc4048b8301161c447ac800907022dfc33a86910dbe04cc95d401d80820072012c2a51661007601280d716ce2e1400e80ca804b0094020c0c101960104033c233145e2c7c2b680f5164901062c58067008223ba033c877049628da020c0030016035c84082a506d100ee0be8066804b035401d80cb06ba00942c4806d06f231e201dc15503220354020800b1b2605ec2c4839f004a000c06b85a700761fb4567876d030a4aaa07dc0d70e42290a06ac00301ae05f459e4041a9b201042c585af11f2203406a80ef86ba082a06ac0cb29b201042c585af11de42047dd80c102962c62060c14b00cf000c2d3934c8083536406585890b5e23e4406814b00ce2f84020806d81ae2caa020c0d701960644a6c858900ce00ec5679331000500ee06b837d0c3a2dfa018c4512415009e0a08026801b224c44c802b293d000e060803b008203bc06a800300620034074806d01f62bfc57d857101e903ee0188aee81ab00c41e580d481df03bc0188bcf000601b457780f58b1603ce1bf861c81df00c457d40d58b1600c4001806d15de0dfc30e8afa8197034c0aa40418062034c515403b81ae2c04018c0c10082043c01883890b16000c036803b00161a1c0658571003a34bc06a806519ba5374427929d112612bc25486f50dee19d439a90810f761ad43468919136a26644c8933f133d035602080cb006215c40d940cb821e002c34380030062162c03680cb01aa0d744bb80651126226484088c310ee03ba078c185063903be01880fb16c10356065803100160354074848b1a5e32b206ac4830365032e087800b0d0e00c41c4858b000601b4065835d12ee019411988931132420446187b90ab62404397800b0d0e21dc06b8cd118fa03c43368cb106e616043888395030a284c34c88fa819700c459b88cd165d010601880d30006162c036804101a628c2020c35d12ee28f2018c003038a034c00586870b120354001806d006215c406b806706f6032c66e884f095e19d409580d300161a1c00e8040811f035c06987910306221c2c48b5b11fa2dfa018c0d5000601b406b800b01a6023c0188b85073e03a606b85a702f100c61ae837b0d0e162401281910c3a00c486d40d5800601b406b80d30102002c3438589011e0dec0658cdd0c3a12a466940cb81a60642060c1c50005023e00181c500cd020606b856f16b5000e069800280cf035c59e402581ae15b45b34003804a000c5644025811e019c0408025000603041138d2f156d0306005828d1595023e06b8003159d019e001802500ce2adc06a8d2e810300940018067156e0304697406781ae2b3a032c35d1a31009651380038b1a000c00f836f00ce0194012808110a20ef4842884911de256443b890101e6503c04780cb16f6506460e82bb1009032e428908511de03d2047c01f06de035c63e866d142a333a040ca3d004b000c0338025281a241425b856d01960592012c065003e0dbc0128191281e28bc50a8a3e804b0194033858d032247c44ac88c310ee28da001c02515f6055400180ef004a02040b3845d108200ec259940f0716)) (q (ReplayFast.packedGroup 6 0x3dc0e786f301ee0c5c1a4878b0e9613d406d80b30fb64c5c4298377012a16740cf81310396197c301856b01120fac9c094911481020e041818081ef005c07b833e84ff1f5405b418f8aea04aa07bc081012b063c0ef8485031e05040c781c3012a0ab407d8255030205b40a5809d0346033e0b18970812b063c04a80cf03bd02560c7942b0e96077c04a80f70cb60c4207bc59d0fa64afc1a2833b0996534c07b81f0812b063c0ef925f28561d2c3bd871711660c440f880950055063e3ed818e84fb1d145de427b97f6304c5c689db0cf23052138c4c9048107b60f680fa84d71cf48ea84810a42114c3ac42699ed2140c821426598e21e92131c70926a100ae015844901110986251808884bf02ec120921484b711949d7425580aa077a0d4c1a90afa077a004c0091471071622381c5011109461008edf08c23b82126c3c50111042622885970d963cc4185849b0212483a125c53721110916843946a83c7079444181e32631090e22887891b261a6c1b9888323fe036463881f8814b4b6c20480a483971de40e5877c845b1a148fc40c7a146031a110c54f2aa9087e0248b4e832f38dc33c407580ea2602044c0891692065c4f88b4a832f065c59681d1011108667269534832f086410f8b4d04420de41be8b1b032e2afa110c21f169a02245a384eb167e31645a4421f8112087c1108a331c6e264404494ed0cf2224c3138b3e84332d0c0448221168e086410f4221839e022210fc1c7157d08662c8837d06c228cc00384eb21120e9c5788b3f01ce224c2cb86271e361b2c5a6421787de368c1f640c3a136183c0618c7108a60fba108c6a904d108360fb821a840f2c4c5b186f9170107ee03c835d0281078600b81d2838b083410b821104323a9a0d4c57d00a900762bd84510039061e052810682cb1e04083c9eb00a24b6a080cb0516062c5c58a838509d502ce2bc925c809f07ec16d86d10da641aa024c0bf0295005e00b81c70241009e34a85d2802f06a40c38ccd043e071443d81c7037e013c3c481c32772167c083802708a2160c01885330166005c04c81a300924f0c34d82b0802f061c10f81c510f6071c0df81a9199a013c9dc81070f12009c228859f0b0614cc0598031002e114405d94d68167145c0fc833b03c1009e0e28187038e087c08381a9199a21ec0df804f044e009a027c4bf0165009e0e381c5043e003408081070112009c0278221028201e4191817a809f087c0e2887b038e06fc3c480b72772061c3b9877118e6437c943801703c202ec19d87b2804f07149dc887b038e087c0c381c3001a04040838089037e02dc6668099034600ac024804f0cb61dc486f82b1098a0dcc4eb8207004d041e20080a1068d04060e38187072a45043a98a030202041c0b285170132022427b822b0055089e78b848d07d908861108fbf1f8210c47e1422184423f3c2138fda844310ac2128fd0843f071c0e18118810732a4041421d9faa08747f286d51fc508767ea821d0da63f8210ec6d11fa9086e1b782bf0e0e0b9210cc21708363af210bc20d042210c420c8ea8842310d42198638841b2544a6084370842406a105c6e30b91081e19d93d4840715f464642019f8a3f4c2318ee283fb2df457d8b2528c22d820fdd07520da1b5482941f9a36e0fb484d8a2283db073c51e418fa85613d43a5877d0ef2180c1884165831e161c014415f82be01540b2414b83da2ad40e3814a83db2b940a581ed0fca2b5c1be8ae30fc252f457387db15d213ac1d38c5715b507b657181ed15ae052c1be81fb15ce13ac0fc41fb8f26052a0fcd31715b507b60e8814a836f0a840db831c837b0ec40de40ff81fe48820f4c4510b2e414418c849a83cb15ec43c91e883c7545c87b9050832b172c0ca414983520522043c57b23fd017602e808683bf003408c41dda6da213a0edc36122fd073602a81808383070c0b6400380061f0202ac00300a906fe0018982837b000c9cd40b7800602da0ddc003179506e6001948a8367000c138419180062ea206fc00301bd06260018b968307000c620418180062dda0bec003097105ee0018b2282f3000c641417380062da20b8c00319bd05b60018ac682cf000c5d941658006295a0afc003182105560018b8a829b000c5fc414b80062b820a0c003166904b600189aa8257000c5af412180062dd208cc003147504160018c2a81f7000c5b940f980062f2207ac00319c90106020909081e7164c41c40ef8ef61f9a074c0a902424f0200cc01908b204b206bc60111b5035600181cf194d034e26d90f509b1032e2be87e10b7503063c6878f00c5029e3ed80a707362a52053c86f2545024e0018b78811f01c4206408b80062be2044c0031689020e0018b528103000c3ba407980062c3a036c003039e0152033c3d725ea1e7c276404191562a0a01dc7bf08b60c1a015c89b00f200ac4fe8429200900ae21a94f2804f166c66681190a4100962ba915a803f1d1c450401d8b2e15a2006c00302bd002e2078088801326ec55840078b22242a001c007003e0a8c001400781a6052c006800700122c4446c8b04800f00740048b15020a00940048b05145a2c4425980d7162e007400580cb000e03a42398b090ade156ca5588ef0e7200ac58180931571009606b8009162e2c141bf8a2d1622000c13c804106be303c569401d801a) (q (ReplayFast.packedGroup 6 0x27acaad84f3034204ac2b3849b0d960ac209bc14103a204dc07d86070c0a1804301865b0fce1e440028fd31ff6412437e9032826f196c0a082ed0c0218140a080870c0e03ec00281390c061e4410181cf01c205a409b8ef082d3038409b81579df21bf477341418cb606f43f6413981f6181432e8235026104de12c814a82633efc7e780891d1d04860908ffe825b3e6c7d88f551f660be441a412b82563fdc74c82b31fdd04ae0958089053e4062095cea5051a3aba090ceb7011240da082c7d723d903ee082865d01f62d5416481ec81f718043028105010e03ea08cc09b05863afa082c00d0cba098416381cf146a1814300808681e30a1405b86b920b1039670682851c3d033e75f82a7204d03263f08c848007073c00140c5a0e610e411b40b9a73e0a0205bc2c3057a401a049d033207a0aac80e403f800a550401f8e988117080412d825081070d7c0a54079a0be0a1481d406580ca1ae402a40658af2078202ac055201a40ec1618ec280ab015480182bd1d45015604d80891d7500de09881cf0a9e06342a681310a4215ec2bc822703520aec0e8803700561dbc8b69125056100de09881a90af206342a7854d0a421d4c15d81a126e60cec114935a801b000c01b8093037a046400681fb028201540b6801702e6163c08280fb12ee4cc40454055837a1da201bc055037a00dc0bd936b01ce169408c81410242274c13f874d027203c40458211030100de0de81410232003403c803702da05a40b98095024100de0de81410232003403c8be1112a422c09080fb037a05041918379006e052c2868181010620bc05c812a806f04dc07d8037024101560de81d2806f06f40a08003023202dc02a816300ca024c3ea8181006e25c40b64037806e06140bd406582c600dc0bd8185037a05040b682452a21015601b817b00aa0e540de8141002e4814923817301ce022c032837b1126420443893f722f2024c3548c8901c901560de90fe806f06f40a0835f025a0de401b818104aa015403c8119056a2f8444990852102048413f80930f0a08cc0b980170b3606e40b683f9261a51ac11f823d0e5e058c0b581eb236604aa01bc0fb037a050401b832300f2077c0de8141006e0c8c03c8379038605b4062818f22b5031604e80cf25bd00de34181bd02821e443c1837906be04b498181db1126225429b853f26da063c2ba887110d2422c3cb8037018a022c1d0823b130e0fe406485fb05721ab435886fe818b06f40a083792606224c8408157037a05041bc9303112642141af80c5254205cc99e946702d903160de81bb028100de0de814106be1a0c1bc9303112a422c3cb88971012076c0c7936d0f2204b49e481c1006e08fc09b86f70dea26dc486891f018a07340ddc1bf0126046438181ba839b1ed435e40c5837a050436d86d7018a04649fd82c682af1aa43dd86cb012504de03c8131801a000c08c4037825a06f40a081c101161a0c1bc9303112e20249e4835f112a422c3cb8869112642040ed936d0a7e14dc2b5853b0f221e0ca39813107f2097405a803705720bf42fd9227012607340ab81bd0cc63cc46269177026e1fba0e6d3c911ce26d48c941c18d060de4981889710124f241af889521161e5c43481db0a7e14ec44987830f560e8411d8987006e0fe42fd82b903ea21344da86ad0ccd06ee21f8172836721c40c8c80d0659002e8fb800a831316548428a0b1a45060e16285070a0613fc7b04179859e3d1a0b8c06b0389059e0e4801d04e20c2a0afcef11cca0a1c77941559dce3bcc1658ef0829b165c0a690f7231905362cb8727230244c2082c079046605ea07cc5951e0903d611088a881ab41c482b86d320f5031ea1d89968103026c74840258726031a001c1c1010206f406a80030282073407d83870049000e06a81af037a020402a80fb0552060c082800300490356156814a818b03140408575055a0dec06a40c5838602042ba82ad037a03140c481c302aa01543418167109e06449a581ba818b0ab40408575018a0df406ad15b029503160de8140810304ac0a680fb03860abc154808100aa0ab4045815f01aa03e406294bd074e10fc4498171210a420499d933d268e4a440b1817901ce03d40ae86c082bf0abc0a080fb03860aa400182ad029a022c0a5868306ce15fc02a83a722b627344498537016a05b4842908123e24d1444190e90126039c8b193d0829b03ec0e182af05520154156810f03660b8c0a6815f00060772171c0550302070c9b681410006456a16fc36702950b6e023821685b328c44d78a4085af011c1f685790d490b56807809b20b905f6207817c811310b404442cd885e0222165c42b01110b262528088858f12c404442c388520222160c42701110afe1e38088857b10cc04442b78a560222159c42101110aae20f8088854f107404442a588360222150c41901110a7e20b808885331054044428d88260222144c41101110a1e21b8088850b10d4044428388620222030c38300c1098e2c08262841314544f141fd8352540a0e5c05107de485c2718b9e82630de437440f781820bda06dc6050411026e2128088812b121404a80f709ea072c18280db166e1f6c98b86a9039e2c145188b2f1676026c83c40db83960c1407b831706921e2c3a584f501b602cc640864d012a04c40fe8b10839703dc3ed8e228263) (ReplayFast.packedGroup 6 0x12fc10f89231ee9057607982010c12062415481f9097e08fc442879f0d463d3434e922506de057404b834f2a510aa650f8ce903ba07aa0c4c60901e608040ed821108a21e7c4ef94a921b21c8c262910f230a231c0c280e482ef03cc0e38aca81e7071c10080cb05522b3404a820101960aa45c2838b0b260aa40bb82010196074433a8b7d1676503457f80f3058e253c35481891126533415194bc855319d40bb82a9055a0ad41c5859303a22cdc079940d058e2bbc4a786a90312250c15c8b3103f212fc43e89df160a4ddc59742b98aea1e6c15182de856b53b444982afa1024a343548188855b0aa404a81d10cea2cf41be884f0aee15d45ad89df16cd0aa604a81c7159e080c0e3867506fe213c2bb85751586277c5604101a75204020bbc2010196071c0e880030cea02540bb8a351482289c5188a4306c25334113889282ef29042bb8a2712d228c20b4c4bf04b904c60bb82d505060b048044081826205a4161808082d33a3415e8fc0824304840b48ec105864022152cf21050e39b211cc18502d608e214cc299054a40d4155901e854b0a0c15290288533416c81682a1207d05060a08ff71fe20a9480241418282406414c903082830a241609024801b050400640bd817a0032022c0450019021e043800c81930324006429f85b6003213fd557001903d607a800c84e30b5c006425da3a2003207cc0f9001905360a6800c8313062400640c7818e00320b3c16700190426084800c814b029400641e383c6003212dccb5001909668f3800c844308840064187830e0032083c1070019085e10b800c82cb05940064257a2620032059c0b30019007600e800c83cb079400641e983d20032065c0cb0019029e053800c84ab263c00642518cfe0032125c30b00190916828800c847f241c006423d8dda003211dc64d001908ce30b800c844f189c006422591be003210fd2db0019085698c800c84234c5c006420ba3d20032103d1590019080e476800c8403165400641fb8b2e00320fcc579001907d63eb800c83a3074400641c7838e00320f9c7e1001907b63ed800c83d716ec00641e18b7200320efc5b7001907762be800c83b715ec00641d780da11120e9c2bd20b1073e00684510b2e15ec10a41cd89920c420b7c16f1655070e006857b0d2a22ea0e0c00d0b2e1c9c14e830a837f067ca3141bd8d3e06ee30086090ef506e620084408177023405d8a34835348a40064193a1e600320c7c1d70bf6082c273418580ae19820c0cf91002246620bec17d0a324baa0bdca03006d05c630588e2828f443c20285e282830e2c2c993190c4e1aa4414894f0c46047a097c78f06aa0d5c1a182570ce502f626388a8808b1f6c02281cf147d01162cc804516ae052c34180bd13521b2c57e40bd86c23c6c05e80e727c62db205ec37d06c249340a580e70496456a022c92b029500de0c68037008a145c27b80bd045600aa05ec099006d02ee130808d1479011601b8099031a051c01b818d0a2e00aa01bc18d006e4344205875326e24f7c0828170806f003401b8221008a063405d82bb017a13dc3a99301025e050410c81a100561dcc37840bd92ca003411081d1031a051c3f380bd06e206840a040bd857601140c681c5005614440978218817706340068037017a153c02285610abe166c08584c7005213140e88003034602ec05480af02f60dcc114822f063a09dc3af89d682f7072415840bb801a08843eb87e10abe01142cd818d27be126c28892ab063a04bc05d863b1e8a157205ec0370a9e01142b0855f0b36042c0c680bd09ee08a40d140bd831a051c02280370a9e15842af859b0216131c014800d031a02f44d180a920a214440d18229063902f602280370a9e15842af859b0216000c1f68a3f00560114353818d017a17340468225000a05dc43f8b12817b00341768220806f06342858037017a05ce0d68065835600a201bc00d0b3606342908753008a16ec01b806502e505de8208fff059640da0b9c59b0b7615f4353820720de419c141905480cb003400181d1262e166c2dd804507da08d4032802a817b00342cd818d0a421d4c454850b008a16e4000803123c60fb422c8029032606840b5802a808b00340c680bd097e142c0008045005206b422c80b2808b00342bc818d097e056c02281a282d305a4090414780ae05ac0a3866082db0af4150809b1d2d05ae02b90bc82d30af404d8ea0818700ac06180e581ca05a4708828719fd05a615e82831a0d03960728d0282af011c0fc4141903e08bc91041398482505a09bc58f06fe05da096c3f30055043e2328b54820b015c92440fb89ca4592046c2c705922d5202bc2350c0a015c32e805480af04dc00686030c02041407d86070c0a197432d85e9000a021c02b808d046a04c401f812109ce21548cb810f000624c2087cffb2066193c759408d855a1974301860501f6181c2f4865b0c0204dc0068a3f00af04e41298087020a2dec02b808716ae2d8caa986811701015e08780050b4227acaad84f303360684098803f025607cc7c98f910ace213402b89350936425c3df812d011a32ca09cc10f010e1f7c082813902822d540ab80e100923bd477c8ee709a2308a0abcb5520663fdc1268c228283043c00280e1029608d4098815702823bc20abc2592aa6087a0a0cef50d06055a09cc10f0b42)))) (q (q (ReplayFast.packedGroup 6 0x401c08c9032811702447e7406d805a02640ef808b013a041403680371ea652fc0c284450f3e549a04ec099011618040ef81f3107e1a72036c0990116180424981df107e1a7403680bb118a067c0c14099805a029404e879f0132077c0f080e5005652fc2709224814b02743cf8071088a103204ec099013a172c305802b00e2003420640a3838e043204ec09903be027401594bf1ea642b40b295050022103487b81d70baa126c0e382a3298d027605180bb01460274006831e814701c409381d7081a01b434e88db077d027623b80990ef604c400681a1118a13cc5b182b71e7e135c7fb409983be18cc300818503e61a7406b866b005a32fa048d039206e3ea4314818e8117003c23b81c4801f003c0a04075800200dc0e3804303b609148ff806b22c218040a78166806f04ac0b6812b006e3a6c1448ea6806f04ac15382c31fe100c643f81788047459c36986d120b1003e00782830185003e00782a101363fca007c0c71ff100360458091001e02640cf802d001a546c05e873d005202a4122400d8142003c0ed820103d6000404880e31a4e00b401b80990342071c0e8800300fe277c018820b00463934263851105d200a43bd80a90156034478d8075044a055c1ad809d14622ed46558caf058e003204ec28111262e0c1578aca80eb1f9c3e28074811700b4043800e802f0b4c2e1400f8342028404c821702d2022c007801716ad022e00b8065800628fa00bc003002e28f400b81a10142026410b8169001e2d5200bc0a10132068410b8169002e025410080cb006e071c0e88b5b165e2e9c4b383a711260abc5604017802e022a018c20101fa0194018407d840207e425f823f03a2068446380a5237a01f200bc0a1005a117413086810096005c7fd408b8402032c007809d1481005e04e800f0142093451b400f846a028422e804b005a02bc0078dc1059603aa007c0a10116117402582c9015e005c016800f014603ae11480a1059213e47d0861f1f7e06840cf8f3923163d72051c09d08ba038412993c1014631ac05082c901320afc12682cb15863c7c07580ed04523ea40ec861f041e216c78e87f30bbe00140fb81611e7e04d448140af8142117402582c91ff2093405782291f5502be05080371fa2067c7b482f5163d003e22e849101d2030c007408b814211740258037005a0804057808a818f0a3480d408b81420b2401b809d0122026422e802d005227549e084c71b82055400782cb009202fc7fe8ffb0342050c04540af8592117422c849b015e03a46e08155001e0b2c02480bf1ffa3fec045c22f0d9e001413b836b166e022c4748b248187050415582cb1fdd01ce039908f025901ce0ff8057046d00ee01d89290076030c92f80a5005a080407a80730c6239d4621816b077207f40634073838e000c052802d0402148c28e9213033e13140bb838f01ee531c039820b197903de09c817681eb00ec0528201044a03d428e84c50e4616fa07ac2250f16497c0b5947d018f02840c58443040214543b782e920e603f478c403b818602940ac802d0402000c0d0819b2a3603d4291854f0abe158c262863122a20ee411c84430c0a00ec07b83f309964d04a8b873c818702940168201038e00dc0c688590c820aeca8d80f50a4612ec2a7855f0ac2158c262872f018606840ac84430786181407b83f304d61f9c8b681fd0de6051413392811e021aa41bb891501ce031c63b8b6716022cf438d81b50a6e137c46581b3119d031e1018acf156e1edc4ab895b10ea0642061c18d28f902c60d0802a814b12fc10089df014a06840cd815b236609fc31e80b100020ad4061802b02ca221400cc019019902c649180a593be08fc25f802d043e097430780a507be02c4447823304fe18c40c689d50076310a058c4bf014a100415c40a5897e097410f89df047e07e401b82b5053e1fc415c80e51156029418187e71e623292016c20101e602c40ae8027097e5144aa5821f00020ad423881a101c9009e05881890d2a1a6c112878903b6071c0018451055a158c262802704be1024125802d048219a429181bf018d062610080b103b607ac07981d100061f9c0c486010c160ab48bb81b90212427a0c4c1d1040202c40ed81eb01e61f9c0c48451055a131434984092a9906260e882010162076c0f580f30fce1a7c85f80b108a6071c00182ad0be2505c08480c681fb076c0d690ae8163023407981d1000619d40ae80b1031252fc0bb80bb0056326407e82d71939023607980030cea05740c4808d147a28d405894bf04c205dc01582db154905de15a866f030902c607981c70006080420082a9059e20fc442851d0c020b1435081dd016207aa046c1c70006080416a81dd03d605dc046840105520b3c41f88850a3a180435080b185460694058417785c6191416a822502ee03cc33a8b7b17061b7c157892685c705740c480f30cea0b3ca5f802b16ae2d8c16dc24d05af134c4ca42d582ee0df40798b57170213ac5bd42cf88020aa415c42c5888a180406b81850d3a19aca0b42b9aa36067c0e242b5840206140b5891c855b11440ed80f30006080444282ad000215a429981ad0ec200a4204818501ca038c0218192855b2214228821103b603cc00182010802509c8c285ad10ba20fc3b08637031a218407b42a9898a0804200883f014213549d5418983f2) (q (ReplayFast.packedGroup 6 0x422c404879d0de63134577877f0c8a1de436c872f0279009659b86810aee080c59c802504aa03a2012c003166e080c0348aef0092069c25585770f22025411d8887018e164401288cf18f6210c03f81f727a62cc425e890f08be034c15b865f194a0712034cb3903da01a405340e9966e12ac4158aee8093000c59b84ab0d021e4422e8048818f212c101802580061e2c25586810f22117499e938d16322bbc012804981c21a8c0248ef481771ed40d780c7101a212c32585930f6a12ac34090ed15de03a41b282df160a03f405d80250fce387207ed40f163103a625586810b26253c35490ed15de1ed493e894321024c341b4872f07260a3c1098291036d037e34d92f481af000c5608b2f12ce28d4a6688952116224c840908506fa2d648348b4f01ae2d6c0618e3728d6164c69187bb0b8e1cbc579816301ce1aa417f884503622c7206bcac1165e259ca66889521162d648348b4f047a07b45ab40d583f6032a05dc12f004902ae00193e0814b092c22881fb092e076c0e28037020a53bc1288481053a19a2051c1fb08d10266125845103f6125c0ed81c5006e18bc302809900c620fc240409b813602ac52e81171ce1026e0558ed2800f0d840034097a2ea0fca028c0510c161a7410383f3012e138c9124099809a091a03cc1f9237901d63c684c9003901760ed81cd0671004e05080118006017402a801100ea003c038800d0342088404c825d00260c7c87b877d056e140c06a8cd680eb015403a800d150901d6001805d00aa003400986570176076c03a870503d5017602a81a1044208441384055814a015402e80790136411415e8ec681370a1c1418eba80f3029402a805d00f23b0a02ec05d040208fc0f581db0d7101761088180806b145c8a9401383a20bfa008cf6f00223d7c1088013000600447af803501360bcc0e28f73042208f412c8171229a017204dcf7300223d7c01a8211087639f411e81a903ba026c7bb93630c163b5c46d81171ef21b4c0be409b842200d40088f5f08763dcc0018e7d0daa2d5451e8465022a3b5c42f8f0a80bb3b5c7bb86d5021d00d601a8f7305063dc201ac2110022004c7af40118422017401a809b087a00440d48b5503ba4e2c23080d71eed026e04d8f7080bb084401a8f731ee2037c0d08f2c806b000c73e803305860f0c01a8ed700ba0454785812502463d4479685fd1ee200ac0a8822b114e3d5c40d83d080bb39f451a84611eee00d476b827501c100d608b84631469004e7b881fb03d607e400981dd2336181421c82071cfa4e2c02680d71dae3ddc08b8465000628d2009c28301363dcc35c8f5e802301747bb86d11ef2000c05d823d006a3d7c302843907e609640098011053a028a01ac003017601747bb86d11ef20f0c23085f5146a03f421e82291eca09640d08f5701d23cb472480351dad03f673e8037022a1244785405d800602ec0fd81eb0aa2077406b86a3008209d4137822b087210f476b8f511eae3d7c02e8e7c81f33ae473c83011d0d03de887860f0ad231c441340f59d723abc27f8ea4808f32cc0238ed1022a39a2078c361165103ae06083d90001038e0fd89a0806f110c01b400b80164fea067c07b038e066200dd20f003649e2064d1751e2d031e0e88b3716fa2dfc56489b3032d030e5978ac116b6259c3808bcd074d02f616c8a26803307ec1f6801907dd02de3198184816749ec00e40af83f615a2055ca5d0226045473540a9844a2e02049c00305fd023e0e88a3080fb01f40478eed05663992047c2bd0542398a03ecef11dde0a9c733406b80f63e42021c003126a10347c885cb2a1e00ac07480430299012e8a98533038a102c01440479966044c08b8e6e80470744011804700e200347c880e3115e0c7c3bd81fb08a2000463840478046011c0e3804b03b60944122824b01ce1aa45bf902f1591012e0ed81c704a2000c16382450496039c3548a43205e289a023c19f001a000c17f80230306011c31b824a808f000c17f81830046076c128800303f609141258451019601ac0a78001038e15a4375876b008e1a4c8b1404780d611440ed848103c6034408e91608047000c023804b08ee46643f883ef03a224440fc80c90b961c54128807d011e0bfc0d0819f09e2541426180bb000a00c4588802322d2072412b402381260a643678023203614047b4409188ae018a018c0312ac501060fd84948073454c026820a802f005c01c82a7056640ca00bc0170072407415e80ce8073005c7558eb30542033a00bc0170786046404880891d65005e01c80a9002e02bc02081db03f611441058087009a02ac302863322a6072c92e9519034501060548041015f38d46f7860503dd010600b8041016e3fea020c017015200e402080af01661ae481e82bd01e1010600b80a9008202be0c080aa8083115c24384890aa2005c054840900720104055c1d32079010630291990d72036c0f88187020e01043728f7d2175005e05480391d3e3b14302801707d60fbc06d81f900223e4402091f4802f18cc3028d0d007207ec228820b0396013473992171a16133407c8c711d1254647648e7b002e3a4a054c0a91d7e0a0c75940a9850a0a1c81940a5814a02a475682a11d7502a615e82b32045029681d8ec3054e40aa04ec09d1f420224743409d81360af47414099a0be4034160903a8123) (ReplayFast.packedGroup 6 0x58c00f90732a461dec18a89f4803f035403c802e802b4eac223807b0892058c0f680d5002a26c41ef804d07b6014c1f0804908060e7c0498027003d012610483c10dce031a00fc0c1003e02440574027873e02f401382a301f9007e06a801f0e0e00be024805d06fa00ba024c39f009d00be99d908511260e9c1ae83611629009e53d8026802700240f681e1004a001c050802f2756111c22480970a2e068c06a839f002625b41ec804900a2018439582e113ea16f4102801c80a30f644b6877b02ea1dac075806308a603ec06984cf224a009a024c39f01260144383820d0ef6020c3978747026e1aec0248ace80a301a40b040498b2207540b780b880270e7c69a80130ef500be012839f014200bc9d58092805f00941cf80a10892145c22381a3001207b40f0800709f21014024802f04260a5414b85bd01c6547402a8d3507ed00be22482a3034627d401780c525a64b7c03984cb0ef606b40594049888e101422480d5004e01244fa8ca50b7a0bbc028806706860d54102848f0c1602fc13b406780aa02bc07d813b04360f02028c00508a2121c69a805119460874aa0883520824124367904e80ab033422c80ba8093111c2028449005e184c111826f04da082c05380cd035a116403340138e5e030a008cfbf1fee3d747fc8f391f42140c8ec90010eda3ffa004c0090022012402a801308910156004865f0021013e06b8b08809300440d480490cb2145c10340498352076c11e85172a461dfa004c025000e067c0cd809b001206a40ed823d20e603541cf80490efe4304027860f2a461cac120804d2656009a024c65f00a900260d481db047a41cc02a855301aa0234305804911b61a8c9b189b1001209cc06c80ff271610e4187409b833e433402a400981360022028c1fb00a103260fd80c8821b07ec13240f783f603da001c00310bd042e1168008820f07ec1214105858e0022080c1fb04f903f6001814881f707ec0854047808e0022076c00318d503a6a38800881c326a400440df800624d206ec1fb18e1036600194c681a707ec4d3403d83f600f2065d40d001102fe00181fb1b3102f66758008817707ec8ba40b18006452a055c0ed0011027e05f8008812f12ac004409583f6126a047c00301c1021608f800880df046c00440658222002201dc00301b9009e00182b0800f00945bd81fb00062b241cf80cb004e025412a82ff00122df40038afa804f07ec065802715922df4004806516fd009e564802705462dfc1be8227112650f40a5402783f6032c5aa800904f20e7c1518b7d125609ea012c1d1166e074459c81fb01962ce455e8b3b004a2cbc01380fd1679009e004800303f6076ca068aef044e11444a1802705fe503c58c8293183e0a8c1a7835101a6052c16f86830f2e1bcc4b981c9039e0a6c27980570161009e004940d15de277c006889f004e005c34182a30295009600180091676117401285770d022cf401d82ff001a05ec44f801700da1a8c0088163033651ac421908b0f2a4ddc37981008077002459d8025167a0e2c3408577095602ec01d406783f6025a01dc95b129a24bc986879500761b7a032ce3715f501765648acd17b22b3a02dcb7f09d62e1201dc72f0c8a502a004c1d1000628c40fd800901960192004c1c7000628f40048a35073e02f2010c06900ba018c201824a8013000c00481db04a228fa004c009007600841f186090c0202c4279403b8006002499f806f147d0086004805b0042000c02d800913be00ea02dc009011e0e7c10887e700ce1e2434d879f02960d7c02d801d04b6068407481c1016e039202dc08f073e08443f3869b02960d7c3cf80090982130c12f805b07ca0724074405b8326016c27940678422114428781c3267e0f5c06f80670f3e098c279805b04bd01be004800105ba000c01dca43000628e410881f3011e03ec1518003011e08440f9803b1472076c0f1804b0e5e04da025c1fb042207cc0ca89a5037606f4120883f255a3c6a01dc00300dd008605082fa801300ec0e3809f001200840fd845103b600340138087041603640688085113e0004025402183f6000c22881db001a009c094808704160794055804d092e2454010846902c203be28981a2807707ec001800900760844228808f073e076c0138129010e082c0f2804d092e245400088e122a6478c0fe80ee80770844006925f004e082c06c80d10052434420581c50ee200ea04fc003148500260018a43038e0024042c003144d0026047837f044e224ca1e814b020a023c1138893010a07ec00180cb1b261a6c043820b0c1e0134470810701ce0724825809f0011041e0fd845103b63c6c24b8147048104160fd8003011e0dfc1138893287a28e422880fb0196052c6c9869b010e082c30780d11b32238435483d3205e4f1c39480e702c6125c20285250996068a07ec1ed0421023e001808e81f7000c51e80fb0d6628aa07dc0031372163c3dd895b101a0216001808481d3000c0e3802d118a07a407393e31495034e0fd835112f502e60d780b8818f074407740c585463dfa053c43b0189019e0fc80668077074401d403183ce00c202ec1ab00b9006e288801a80eb10e40c04069835601d2030c6e701f501260fc87d0804b080c001823b16321e4404a888703da00945828365166e12ac34085770f064cf40308843108e))) (q (ReplayFast.packedGroup 5 0x2c1ad835d2986020c589869b020e25bc043834f0431002e003810500061144002802503b60004a668893112e089c416800b110602d4037808501ce02ac03f8245016e03940518afd02122e0a005d4cd112e20241cf8675005a1b6c04986a927c6039c10a400380022d5c012800506fa0004003800302960024012800506fa001c2758001015100265c180cb033900160008aca8007001c04b8025287a1a1404f8895112e22fc416880908d60214037810b0dbe00cc2f782cd00b218640054001801200043b8877300060014079800d0336087c32f8039010d003607985230a6a52243158439006900160128007001207b400087710006001406a839f012600340c1865f0c8a159c7c98215063a1aa436e8927125e4204406828106c2054c078400d8002000c0cf865f00d6029400480010ee6000c0cf819b0cbe01ac12d84c309820264a538244800b197c08240038002197c00480010ee200941cf8007020a000c006819f150a060c0494003801201b4003810500021dcc3b88025073e005c0018037001e066c00280930086159c07480470a0639e478480651da90016012800700120004007819b0ee21dcc03680170006041408080370c6604840408057046208ac031803f000a198c1688835011603e4044809d125a4002007c7710ee601b400b80030242020408281ed01aa08c411589c1000a0b4402f8b1505461a0460b8c6301962e82001c10501aa0e7c3f886050d72036c002950f043e2444018809300ea2c5407a807d06c21a0403293e31741000600481e1004a0e7c003800300020414009806d001e0714072802b002a1dec78681a30a2e0064064807701be004200ac02b01ca04143078015021a543c40a8011890e057c07482a500ca328a007c105001a067c0d080230126003c7c9831f00e2004487b9167059609a2009c013001a008c007831f00e211440c9808721ee02fc13a804a802707840e280e50056004c00a877b00363c3427181a2802b157c45980ef01ed004e072801c800700240f681e101aa0094009819f03361124223807b27560054001896d07b2007c0b9801d0aca1e3c30d803d0ef5007e09f8048800707840cf80152756111c03d844903da035400f80ed011e000c058803b015a066401380af009213843bd8313061a473a013c78f0806025415186cc803f0e7c0f0819f033600549d58093088e11240b181ed004e033c09f801f07e6548c1da4027873e07840cf819b002a4eac049844700f611240f680d502fe00a40d680270abe158402480dd07ba1dec3978313061a04cc081824f13d20d64944835b01ce4f8c09b805b1785009e1cf80930892) (q (ReplayFast.packedGroup 2 0x2e0c1128b81008a002c33a80e10339002e0008003000a00940038009299a224c1138b83042208945c08045112a422c005845106fa076c99f8087110609245b183d907b60344010857520d200a49c08b13080a1bcc020828b2249002600180250422001400080072986020c0fa80088017000c01281db0002) (ReplayFast.packedGroup 0 0xe38005004a001c00494cd0006224c11382110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36852 : (runProg 6 (evenMask 217) (s36852,get4 s36852 0) p36852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h84 h88 h92 h103 h104 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R Z7746 u104 104),(R u1 Z3 1)⟩,⟨Z926,Z4518,Z926,Z926⟩,⟨(R u103 Z1796 103),Z5472,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),Z6582,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z148,Z3582,Z148,Z148⟩,⟨Z1166,(R Z4846 u60 60),Z1166,Z1166⟩,⟨(R Z1974 u104 104),Z5697,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2748,(R Z6805 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u103 Z341 103),Z3771,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1380,(R (R Z5114 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2198,(R Z6000 u104 104),Z2198,Z2198⟩,⟨(R Z2972 u60 60),Z7029,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4135 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1564 29),(R (R (R Z5190 u14 14) u60 60) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),(R Z6290 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3105,(R Z7530 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3380,(R Z7774 u104 104),(R u65 Z28 65)⟩,⟨Z988,(R Z4696 u120 120),Z988,Z988⟩,⟨Z1827,Z5531,Z1827,Z1827⟩,⟨(R u49 Z2586 49),(R Z6632 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3633,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1200,Z4875,Z1200,Z1200⟩,⟨Z2041,Z5737,Z2041,Z2041⟩,⟨(R Z2783 u120 120),Z6845,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z380,Z3821,Z380,Z380⟩,⟨Z1412,(R (R Z5132 u14 14) u78 78),Z1412,Z1412⟩,⟨(R Z2238 u108 108),Z6068,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2992,(R Z7146 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4162 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5238,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6396,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3196,(R Z7589 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z61,Z3460,(R Z7805 u104 104),Z61⟩,⟨(R u29 Z1057 29),(R (R Z4766 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5579,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2617 113),Z6674,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z266,Z3675,Z266,Z266⟩,⟨(R u93 Z1292 93),(R (R Z5064 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z5788,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2828,(R Z6866 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z452 65),Z3868,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1487 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z6170,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3024 u60 60),(R Z7266 u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z776,(R (R Z4186 u14 14) u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5283,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2494 49),(R Z6446 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3243,(R (R Z7690 u92 92) u108 108),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3505,(R Z7825 u108 108),(R u1 Z99 1)⟩,⟨(R Z1119 u24 24),Z4813,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1936,Z5623,Z1936,Z1936⟩,⟨(R Z2675 u120 120),(R Z6712 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z3730,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1353,(R (R Z5097 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2170,(R (R Z5857 u60 60) u120 120),Z2170,Z2170⟩,⟨Z2893,(R (R Z6984 u92 92) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z3979 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1504 29),(R (R (R Z5174 u14 14) u78 78) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z6228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3046,(R Z7362 u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4382,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,Z5441,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3302,(R Z7718 u92 92),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3335,(R Z7751 u108 108),(R u1 Z10 1)⟩,⟨Z953,(R Z4538 u120 120),Z953,Z953⟩,⟨(R u103 Z1808 103),Z5492,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3591,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1171 u24 24),(R Z4855 u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2016 103),(R Z5704 u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2752,Z6813,Z2752,Z2752⟩⟩,⟨⟨(R u103 Z345 103),Z3787,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1400,(R (R Z5118 u14 14) u78 78),Z1400,Z1400⟩,⟨Z2210,Z6008,Z2210,Z2210⟩,⟨Z2978,(R Z7060 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4143 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1568 29),Z5213,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),(R Z6360 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7540 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,(R Z7778 u108 108),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4753 u14 14) u78 78),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1831,Z5536,Z1831,Z1831⟩,⟨(R u49 Z2590 49),(R Z6644 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),(R Z4890 u120 120),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z2045,Z5746,Z2045,Z2045⟩,⟨Z2787,Z6850,Z2787,Z2787⟩⟩,⟨⟨(R u88 Z385 88),Z3827,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5136 u14 14) u78 78),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2243,Z6084,Z2243,Z2243⟩,⟨Z2996,Z7165,Z2996,Z2996⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4167 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5253,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2446,(R Z6408 u92 92),Z2446,Z2446⟩,⟨Z3201,(R (R Z7605 u104 104) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R Z7809 u104 104),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4777,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5595 u60 60),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6681,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z271 u14 14),Z3694,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1309,(R (R (R Z5069 u14 14) u78 78) u120 120),Z1309,Z1309⟩,⟨(R u109 Z2128 109),(R Z5803 u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2832 103),Z6875,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z479,Z3877,Z479,Z479⟩,⟨(R u93 Z1491 93),(R (R (R Z5154 u14 14) u60 60) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2309 45),Z6184,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3030,(R (R Z7271 u64 64) u104 104),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z812 80),Z4218,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1729,Z5305,Z1729,Z1729⟩,⟨(R u49 Z2505 49),(R Z6500 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3255,(R (R Z7697 u92 92) u104 104),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z7835,(R u1 Z104 1)⟩,⟨(R u88 Z1125 88),Z4817,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1945,(R Z5643 u120 120),Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z6729,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z302,Z3739,Z302,Z302⟩,⟨(R Z1357 u92 92),(R (R Z5101 u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2180,Z5935,Z2180,Z2180⟩,⟨(R u113 Z2928 113),(R Z6994 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,⟨(R u93 Z1527 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),Z6244,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3050,(R Z7371 u104 104),Z3050,Z3050⟩⟩,⟨⟨Z900,Z4418,Z900,Z900⟩,⟨Z1758,(R Z5450 u120 120),Z1758,Z1758⟩,⟨Z2522,(R Z6544 u108 108),Z2522,Z2522⟩,⟨Z3313,(R (R Z7726 u64 64) u92 92),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R Z7758 u64 64),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),(R Z4574 u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1819,Z5501,Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R Z6606 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3613,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u88 Z1177 88),(R Z4864 u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2022 103),(R Z5714 u60 60),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2769,(R (R Z6832 u92 92) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z354,Z3799,Z354,Z354⟩,⟨Z1404,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1404,Z1404⟩,⟨Z2229,Z6020,Z2229,Z2229⟩,⟨Z2984,(R (R Z7120 u92 92) u104 104),Z2984,Z2984⟩⟩,⟨⟨Z551,(R (R Z4149 u14 14) u78 78),Z551,Z551⟩,⟨(R u93 Z1583 93),Z5223,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),(R Z6370 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3158,(R Z7544 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3399,(R (R Z7797 u104 104) u108 108),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4757 u14 14) u78 78),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1835,Z5545,Z1835,Z1835⟩,⟨(R u113 Z2603 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u88 Z1251 88) u120 120),(R Z4902 u60 60),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z2049,(R Z5757 u120 120),Z2049,Z2049⟩,⟨Z2794,(R Z6857 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z3843,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u29 Z1472 29),(R (R Z5141 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6128 u92 92),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3011,(R Z7207 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4172 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5262,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6420 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3208,(R Z7609 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R Z7813 u104 104),(R u65 Z70 65)⟩,⟨Z1091,Z4802,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5610,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6686 u64 64),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z283,Z3716,Z283,Z283⟩,⟨Z1322,(R (R Z5088 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2150,(R Z5812 u120 120),Z2150,Z2150⟩,⟨Z2843,Z6899,Z2843,Z2843⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3881,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1495 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6200,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3034,(R Z7319 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4318,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1734,Z5421,Z1734,Z1734⟩,⟨(R u113 Z2509 113),(R Z6510 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3261,(R (R Z7706 u92 92) u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R Z7842 u64 64),(R u65 Z118 65)⟩,⟨(R u88 Z1135 88),Z4829,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1956,Z5665,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z6747 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3759,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1362,(R (R Z5105 u14 14) u78 78),Z1362,Z1362⟩,⟨(R Z2185 u108 108),Z5960,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2942,(R (R Z7009 u104 104) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z532,Z4030,Z532,Z532⟩,⟨(R u93 Z1533 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),(R Z6264 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3083,(R (R Z7382 u64 64) u108 108),Z3083,Z3083⟩⟩,⟨⟨(R Z905 u20 20),(R Z4458 u60 60),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1762,Z5454,Z1762,Z1762⟩,⟨(R u49 Z2526 49),Z6556,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,(R Z7734 u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R (R Z7769 u104 104) u108 108),(R u65 Z24 65)⟩,⟨(R u84 Z971 84),(R Z4606 u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1823,Z5521,Z1823,Z1823⟩,⟨(R u49 Z2576 49),(R Z6620 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3618,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u88 Z1182 88),Z4869,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5722 u60 60),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2779,(R Z6840 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3810,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1408 u92 92),(R (R Z5127 u14 14) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2233,Z6030,Z2233,Z2233⟩,⟨Z2988,(R Z7138 u108 108),Z2988,Z2988⟩⟩,⟨⟨Z564,(R (R Z4153 u14 14) u78 78),Z564,Z564⟩,⟨(R u93 Z1593 93),(R Z5231 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2411 109),Z6382,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3181 u64 64),(R Z7560 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3422,(R (R Z7801 u104 104) u108 108),(R u1 Z42 1)⟩,⟨Z1042,(R (R Z4762 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1847,Z5558,Z1847,Z1847⟩,⟨(R u113 Z2613 113),Z6664,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z251,Z3668,Z251,Z251⟩,⟨(R u29 Z1267 29),(R (R Z5060 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2055 u39 39),(R (R Z5783 u60 60) u120 120),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2809,(R Z6861 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z440 65),Z3856,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1483 29),(R (R (R Z5145 u14 14) u60 60) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),Z6150,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3018,(R Z7249 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4178 u14 14) u60 60) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5273 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2477 80),Z6432,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3234 u64 64),(R (R Z7617 u64 64) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R Z7818 u108 108),(R u1 Z89 1)⟩,⟨Z1114,(R Z4809 u120 120),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5615,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2668,(R Z6700 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z292,Z3724,Z292,Z292⟩,⟨Z1328,(R (R Z5092 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2157,(R Z5848 u120 120),Z2157,Z2157⟩,⟨(R Z2863 u24 24),(R Z6951 u104 104),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u76 Z499 76),Z3885,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1499 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z6214,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3041,(R (R Z7345 u92 92) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4350,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,Z5433,Z1750,Z1750⟩,⟨(R u113 Z2513 113),(R Z6520 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3294,(R (R (R Z7711 u64 64) u92 92) u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R Z7848 u64 64),(R u65 Z128 65)⟩,⟨Z1148,Z4839,Z1148,Z1148⟩,⟨Z1969,Z5670,Z1969,Z1969⟩,⟨Z2742,(R Z6771 u104 104),Z2742,Z2742⟩⟩,⟨⟨(R u103 Z333 103),Z3764,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1370,(R (R Z5110 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2189,(R Z5988 u92 92),Z2189,Z2189⟩,⟨Z2965,(R Z7013 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4130 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1554 29),(R (R Z5186 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6276,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7394 u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4499 u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1787 u39 39),Z5459,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2530 49),(R Z6572 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3324,(R Z7742 u104 104),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3329,(R (R Z7747 u64 64) u104 104),(R u1 Z4 1)⟩,⟨Z927,Z4526,Z927,Z927⟩,⟨(R u103 Z1797 103),Z5476,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2550 113),Z6584,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3585,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1167,Z4848,Z1167,Z1167⟩,⟨Z1975,Z5700,Z1975,Z1975⟩,⟨Z2749,Z6808,Z2749,Z2749⟩⟩,⟨⟨(R u103 Z342 103),Z3773,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1382,(R (R Z5115 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2199,(R Z6002 u108 108),Z2199,Z2199⟩,⟨Z2973,(R Z7030 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4138 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1565 29),(R (R (R Z5191 u14 14) u60 60) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2363 109),(R Z6292 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7531 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,(R (R Z7775 u64 64) u104 104),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R Z4698 u60 60),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1828,Z5532,Z1828,Z1828⟩,⟨(R u49 Z2587 49),(R Z6634 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z194,Z3635,Z194,Z194⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z4885 u120 120),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2042,(R Z5739 u120 120),Z2042,Z2042⟩,⟨(R Z2784 u120 120),(R Z6847 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z381 80),Z3823,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1414,(R (R Z5133 u14 14) u78 78),Z1414,Z1414⟩,⟨(R Z2239 u108 108),(R Z6070 u104 104),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2993,(R Z7148 u104 104),Z2993,Z2993⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4163 u14 14) u78 78),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5243 u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6398 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3197,(R Z7597 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R Z7806 u104 104),(R u65 Z62 65)⟩,⟨Z1065,(R (R Z4767 u14 14) u78 78),Z1065,Z1065⟩,⟨(R (R Z1866 u104 104) u108 108),Z5580,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2626,Z6676,Z2626,Z2626⟩⟩,⟨⟨(R Z268 u14 14),Z3677,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1293 93),(R (R Z5066 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),(R Z5798 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2829 103),(R (R Z6868 u64 64) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨(R u93 Z1488 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2304 45),Z6172,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3026,(R Z7267 u104 104),Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4187 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1712,Z5284,Z1712,Z1712⟩,⟨(R u49 Z2496 49),(R Z6448 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3244,(R Z7691 u92 92),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,(R (R Z7826 u64 64) u108 108),(R u1 Z100 1)⟩,⟨(R Z1121 u24 24),Z4814,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1937,Z5624,Z1937,Z1937⟩,⟨Z2681,Z6722,Z2681,Z2681⟩⟩,⟨⟨(R Z298 u78 78),Z3732,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1354 u92 92),(R (R (R Z5098 u14 14) u78 78) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2171,(R Z5864 u120 120),Z2171,Z2171⟩,⟨(R u49 Z2895 49),(R Z6987 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,(R (R Z3980 u14 14) u78 78),Z512,Z512⟩,⟨(R u29 Z1505 29),(R (R (R Z5175 u14 14) u60 60) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),(R Z6232 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3047,(R Z7363 u108 108),Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4386,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,Z5442,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6536,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3303,(R Z7719 u92 92),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3337,(R Z7752 u108 108),(R u1 Z11 1)⟩,⟨Z954,Z4550,Z954,Z954⟩,⟨(R u103 Z1809 103),Z5493,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2554 113),(R Z6600 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3594,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1172 u24 24),Z4857,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2019 103),(R Z5705 u60 60),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2754,(R Z6817 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z346 103),Z3793,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1401,(R (R Z5120 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2211,Z6010,Z2211,Z2211⟩,⟨Z2979,(R Z7067 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4145 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1569 29),Z5217,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),Z6364,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7541 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3393,(R (R Z7781 u64 64) u108 108),Z35⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4754 u14 14) u78 78),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1832,Z5537,Z1832,Z1832⟩,⟨(R u49 Z2591 49),(R Z6648 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z4898 u60 60) u120 120),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2046,(R (R Z5747 u60 60) u120 120),Z2046,Z2046⟩,⟨Z2789,Z6851,Z2789,Z2789⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3829,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u29 Z1468 29),(R (R Z5137 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2244,Z6092,Z2244,Z2244⟩,⟨Z2997,(R Z7166 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4169 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5257,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),Z6412,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3205,(R Z7606 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R Z7810 u104 104),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R Z4781 u60 60),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,Z5603,Z1871,Z1871⟩,⟨(R Z2651 u20 20),Z6682,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z273 u14 14),Z3707,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1316,(R (R (R Z5070 u14 14) u60 60) u78 78),Z1316,Z1316⟩,⟨Z2133,(R Z5807 u120 120),Z2133,Z2133⟩,⟨(R u103 Z2833 103),Z6876,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3878,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1492 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),(R Z6190 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3031,(R (R Z7277 u64 64) u108 108),Z3031,Z3031⟩⟩,⟨⟨(R u80 Z813 80),Z4219,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1730,Z5306,Z1730,Z1730⟩,⟨(R u113 Z2506 113),(R (R Z6504 u92 92) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3258,(R (R Z7698 u92 92) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R Z7836 u64 64),(R u65 Z115 65)⟩,⟨(R u88 Z1132 88),Z4819,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1947,Z5645,Z1947,Z1947⟩,⟨(R u113 Z2713 113),(R Z6730 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z305,Z3741,Z305,Z305⟩,⟨Z1358,(R (R Z5102 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2182,Z5954,Z2182,Z2182⟩,⟨(R u113 Z2933 113),(R Z7000 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z529,Z4006,Z529,Z529⟩,⟨(R u93 Z1528 93),(R (R (R Z5179 u14 14) u78 78) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,(R Z6252 u92 92),Z2329,Z2329⟩,⟨Z3051,(R Z7373 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z901,Z4422,Z901,Z901⟩,⟨Z1759,(R Z5451 u60 60),Z1759,Z1759⟩,⟨(R u49 Z2523 49),Z6548,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3314 u120 120),(R (R Z7729 u64 64) u92 92),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,Z7760,(R u65 Z20 65)⟩,⟨(R u84 Z967 84),Z4582,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1820,(R Z5504 u120 120),Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R Z6608 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3614,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 Z1178 88),(R Z4865 u60 60),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u103 Z2023 103),Z5715,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2770,(R Z6834 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z357,Z3800,Z357,Z357⟩,⟨Z1405,(R (R (R Z5124 u14 14) u60 60) u78 78),Z1405,Z1405⟩,⟨Z2230,Z6024,Z2230,Z2230⟩,⟨Z2985,(R (R Z7127 u64 64) u92 92),Z2985,Z2985⟩⟩,⟨⟨Z554,(R (R Z4150 u14 14) u78 78),Z554,Z554⟩,⟨(R u93 Z1590 93),Z5224,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),(R Z6372 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3176,(R (R Z7545 u64 64) u104 104),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,(R (R Z7798 u104 104) u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z1031 84),(R (R Z4758 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1836,(R Z5547 u120 120),Z1836,Z1836⟩,⟨(R u113 Z2604 113),Z6654,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3651,Z244,Z244⟩,⟨Z1254,Z4903,Z1254,Z1254⟩,⟨Z2050,Z5759,Z2050,Z2050⟩,⟨Z2796,(R Z6858 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z3847,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨(R u29 Z1474 29),(R (R Z5142 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6136,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3012,(R Z7219 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4173 u14 14) u78 78) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5263,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6424 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3209,(R Z7610 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R (R Z7814 u64 64) u104 104),(R u65 Z71 65)⟩,⟨Z1095,Z4804,Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z5611,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2662,(R Z6688 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z285,Z3718,Z285,Z285⟩,⟨Z1323,(R (R Z5089 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2151,(R Z5813 u120 120),Z2151,Z2151⟩,⟨Z2846,(R Z6900 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z488 76),Z3882,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1496 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),(R Z6204 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3035,Z7323,Z3035,Z3035⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4326,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1735,Z5424,Z1735,Z1735⟩,⟨(R u113 Z2510 113),(R Z6512 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,(R (R Z7707 u92 92) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3538,Z7844,(R u65 Z125 65)⟩,⟨(R u88 Z1136 88),(R Z4834 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1957,Z5666,Z1957,Z1957⟩,⟨Z2731,Z6759,Z2731,Z2731⟩⟩,⟨⟨(R Z326 u39 39),Z3761,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1363,(R (R Z5106 u14 14) u78 78),Z1363,Z1363⟩,⟨(R Z2186 u108 108),Z5968,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2946,(R Z7010 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z533 u12 12),Z4046,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1535 93),(R (R (R Z5183 u14 14) u78 78) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2334 45),(R Z6268 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3089,(R Z7387 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R Z906 u20 20),Z4471,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1763,Z5455,Z1763,Z1763⟩,⟨(R u49 Z2527 49),Z6560,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3319,Z7735,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R Z7770 u104 104),(R u65 Z25 65)⟩,⟨(R u84 Z972 84),Z4618,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1824,Z5522,Z1824,Z1824⟩,⟨(R u49 Z2577 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3619,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1183 88),(R Z4872 u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5723,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2780,(R Z6841 u108 108),Z2780,Z2780⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3813,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1409 u92 92),(R (R Z5128 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2235,Z6036,Z2235,Z2235⟩,⟨Z2989,Z7139,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4154 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1594 93),Z5233,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6384,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3182 u64 64),(R (R Z7580 u92 92) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R (R (R Z7802 u64 64) u104 104) u108 108),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),(R (R Z4763 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z5566,Z1848,Z1848⟩,⟨(R u113 Z2614 113),Z6668,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z257,Z3670,Z257,Z257⟩,⟨(R u93 Z1281 93),(R (R Z5061 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,(R Z5784 u120 120),Z2083,Z2083⟩,⟨(R Z2810 u39 39),(R (R Z6862 u64 64) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z441 65),Z3857,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1484 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z6164,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3021 u60 60),(R Z7257 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4179 u14 14) u60 60) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5276,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6436,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3235 u64 64),Z7625,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,(R Z7819 u108 108),(R u1 Z90 1)⟩,⟨(R Z1116 u24 24),(R Z4810 u60 60),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1917 109),Z5616,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2669 84),Z6704,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z294 u78 78),Z3725,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1329,(R (R Z5093 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2158,(R Z5849 u120 120),Z2158,Z2158⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6958 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z500 76),Z3886,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1500,(R (R Z5164 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z6216,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3042,(R (R Z7352 u64 64) u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4353 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1751,Z5434,Z1751,Z1751⟩,⟨(R u113 Z2514 113),(R Z6524 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3296,(R (R Z7712 u92 92) u108 108),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,(R Z7851 u64 64),(R u65 Z129 65)⟩,⟨Z1160,Z4840,Z1160,Z1160⟩,⟨(R Z1971 u104 104),Z5671,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2743,Z6774,Z2743,Z2743⟩⟩,⟨⟨(R u103 Z335 103),Z3765,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1374,(R (R (R Z5111 u14 14) u78 78) u120 120),Z1374,Z1374⟩,⟨Z2192,Z5992,Z2192,Z2192⟩,⟨Z2966,(R Z7014 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4131 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1555 29),(R (R (R (R Z5187 u14 14) u60 60) u78 78) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6280,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7493 u104 104),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u84 Z922 84),Z4507,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1788 u39 39),(R Z5460 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),(R Z6574 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,(R Z7743 u104 104),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,(R Z7748 u108 108),(R u1 Z5 1)⟩,⟨Z934,Z4530,Z934,Z934⟩,⟨(R u103 Z1798 103),Z5480,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2551 113),Z6588,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3586,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1169 u24 24),Z4849,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1976 u104 104),Z5701,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2750,Z6809,Z2750,Z2750⟩⟩,⟨⟨Z343,Z3774,Z343,Z343⟩,⟨Z1383,(R (R Z5116 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2205,(R Z6004 u108 108),Z2205,Z2205⟩,⟨Z2975,Z7044,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4139 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1566 29),(R (R Z5192 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2381 u78 78),Z6350,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7532 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,(R Z7776 u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z1018 84),Z4706,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1829,Z5533,Z1829,Z1829⟩,⟨(R u49 Z2588 49),(R Z6636 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1229 88),(R Z4886 u60 60),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2043,Z5742,Z2043,Z2043⟩,⟨Z2785,(R Z6848 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u88 Z382 88),Z3824,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z5134 u14 14) u78 78) u120 120),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R Z2240 u108 108),Z6080,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2994,(R Z7150 u104 104),Z2994,Z2994⟩⟩,⟨⟨Z618,(R (R Z4165 u14 14) u78 78),Z618,Z618⟩,⟨(R (R Z1629 u16 16) u64 64),Z5246,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2424 109),(R Z6400 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3199,(R Z7598 u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R (R Z7807 u64 64) u104 104),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4770,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1868 u108 108),(R Z5583 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2628,Z6678,Z2628,Z2628⟩⟩,⟨⟨(R Z269 u14 14),Z3679,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1304,(R (R Z5067 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z5801,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),Z6869,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨(R u93 Z1489 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),Z6180,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3028,(R Z7268 u104 104),Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4210,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1723,(R Z5294 u120 120),Z1723,Z1723⟩,⟨(R u49 Z2497 49),(R Z6494 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3246,(R Z7692 u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3524,(R (R Z7829 u64 64) u108 108),(R u1 Z102 1)⟩,⟨(R u88 Z1122 88),Z4815,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1940,(R Z5635 u60 60),Z1940,Z1940⟩,⟨(R u49 Z2682 49),(R Z6723 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3733,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1355 u92 92),(R (R (R Z5099 u14 14) u60 60) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2172,Z5868,Z2172,Z2172⟩,⟨(R u113 Z2921 113),(R (R Z6991 u64 64) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,Z3982,Z524,Z524⟩,⟨(R u29 Z1507 29),(R (R Z5176 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6238,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3048,(R Z7369 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4402,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z5443,Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R Z6540 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3309,(R Z7723 u92 92),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R (R Z7753 u64 64) u108 108),(R u1 Z16 1)⟩,⟨(R Z957 u20 20),Z4554,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1815,Z5498,Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R (R Z6602 u104 104) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3595,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1173 u24 24),Z4858,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2020 103),Z5708,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2757,(R Z6829 u92 92),Z2757,Z2757⟩⟩,⟨⟨Z347,Z3794,Z347,Z347⟩,⟨Z1402,(R (R Z5121 u14 14) u78 78),Z1402,Z1402⟩,⟨Z2212,Z6012,Z2212,Z2212⟩,⟨Z2982,(R Z7087 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4146 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1580 93),(R Z5218 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z6366,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7542 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,Z7783,(R u1 Z36 1)⟩,⟨(R u84 Z1025 84),(R (R Z4755 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1833,(R Z5538 u120 120),Z1833,Z1833⟩,⟨Z2600,(R (R Z6650 u64 64) u108 108),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z227 65),Z3645,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R Z4899 u120 120),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z2047,(R Z5748 u120 120),Z2047,Z2047⟩,⟨Z2791,(R Z6855 u64 64),Z2791,Z2791⟩⟩,⟨⟨(R u80 Z390 80),Z3830,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1470 29),(R (R Z5138 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2247,Z6096,Z2247,Z2247⟩,⟨Z2998,(R Z7187 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4170 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5258,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R Z2457 u16 16),Z6416,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3206,(R Z7607 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R (R Z7811 u64 64) u104 104),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z4800,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1879 45),Z5606,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6683,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z276,Z3708,Z276,Z276⟩,⟨Z1317,(R (R Z5071 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2136,Z5809,Z2136,Z2136⟩,⟨(R Z2835 u120 120),(R Z6877 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3879,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1493 93),(R (R Z5156 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R Z6192 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3032,Z7285,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4238 u120 120),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1732,(R Z5308 u120 120),Z1732,Z1732⟩,⟨(R u113 Z2507 113),(R (R Z6506 u92 92) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3259,(R (R Z7704 u64 64) u92 92),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3533,(R Z7839 u64 64),(R u65 Z116 65)⟩,⟨(R u88 Z1133 88),(R Z4822 u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1948,(R Z5648 u120 120),Z1948,Z1948⟩,⟨(R u113 Z2714 113),(R Z6740 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,Z3756,Z308,Z308⟩,⟨(R Z1359 u92 92),(R (R Z5103 u14 14) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2183 u108 108),Z5956,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7001 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z530,Z4010,Z530,Z530⟩,⟨(R u93 Z1530 93),(R (R (R Z5180 u14 14) u60 60) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2330 45),Z6256,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3079,(R Z7375 u104 104),Z3079,Z3079⟩⟩,⟨⟨Z902,Z4430,Z902,Z902⟩,⟨Z1760,Z5452,Z1760,Z1760⟩,⟨(R u49 Z2524 49),Z6550,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3315 u120 120),(R (R Z7731 u64 64) u92 92),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,Z7761,(R u65 Z21 65)⟩,⟨(R u84 Z969 84),Z4602,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1821,(R Z5505 u120 120),Z1821,Z1821⟩,⟨Z2574,(R Z6610 u104 104),Z2574,Z2574⟩⟩,⟨⟨(R u76 Z178 76),Z3615,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1180 88),Z4866,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5716,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2777,(R (R Z6838 u64 64) u92 92),Z2777,Z2777⟩⟩,⟨⟨Z360,Z3803,Z360,Z360⟩,⟨Z1406,(R (R Z5125 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2231,(R Z6026 u64 64),Z2231,Z2231⟩,⟨Z2986,(R Z7136 u64 64),Z2986,Z2986⟩⟩,⟨⟨Z555,(R (R Z4151 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1591 93),Z5229,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),(R Z6376 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3179 u64 64),(R (R Z7551 u64 64) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,(R (R Z7799 u104 104) u108 108),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4759 u14 14) u78 78),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1837,Z5553,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3663,Z247,Z247⟩,⟨(R u29 Z1255 29),(R (R Z5058 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2052 u39 39),(R Z5776 u60 60),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2802,(R Z6859 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),(R (R Z5143 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6138 u104 104),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3016,(R (R Z7240 u92 92) u104 104),Z3016,Z3016⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4174 u14 14) u78 78) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5265 u60 60),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6428,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3211,(R (R Z7611 u64 64) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z87,Z3495,(R (R Z7816 u64 64) u104 104),Z87⟩,⟨Z1102,Z4806,Z1102,Z1102⟩,⟨(R u109 Z1906 109),(R Z5613 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2663 84),Z6692,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z286,Z3719,Z286,Z286⟩,⟨Z1326,(R (R Z5090 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2152,Z5816,Z2152,Z2152⟩,⟨Z2852,(R Z6924 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z489 76),Z3883,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1497 93),(R (R (R Z5161 u14 14) u78 78) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),(R Z6208 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3037,(R Z7324 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z830,Z4330,Z830,Z830⟩,⟨Z1736,Z5425,Z1736,Z1736⟩,⟨(R u113 Z2511 113),(R Z6514 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3291,(R (R Z7708 u92 92) u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R Z7845 u64 64),(R u65 Z126 65)⟩,⟨(R u88 Z1137 88),Z4836,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1967,(R Z5668 u120 120),Z1967,Z1967⟩,⟨Z2734,Z6766,Z2734,Z2734⟩⟩,⟨⟨Z329,Z3762,Z329,Z329⟩,⟨Z1368,(R (R Z5108 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2187,Z5976,Z2187,Z2187⟩,⟨Z2953,(R Z7011 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4122 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1552 u78 78),(R (R (R Z5184 u14 14) u60 60) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2335 45),Z6272,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3099 u108 108),Z7390,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z907 u20 20),Z4474,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,Z5457,Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z6564,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3320,(R Z7740 u64 64),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R Z7771 u104 104),(R u65 Z26 65)⟩,⟨Z979,Z4674,Z979,Z979⟩,⟨Z1825,Z5526,Z1825,Z1825⟩,⟨(R u49 Z2578 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3620,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u88 Z1184 88),(R Z4873 u60 60),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5735 u60 60),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2781 u120 120),Z6842,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3818,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1410 u92 92),(R (R Z5129 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2236 u108 108),Z6052,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2990,Z7141,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4155 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1595 93),Z5234,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2420 109),Z6388,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3183,(R Z7584 u92 92),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3428,(R Z7803 u104 104),(R u1 Z44 1)⟩,⟨(R u29 Z1050 29),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1854,(R Z5568 u120 120),Z1854,Z1854⟩,⟨(R u113 Z2615 113),(R Z6670 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z260,Z3671,Z260,Z260⟩,⟨(R u93 Z1286 93),(R (R Z5062 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),(R Z5786 u60 60),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2813 u39 39),(R Z6863 u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),(R (R Z5147 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),(R Z6166 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3022 u60 60),(R Z7258 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4182 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5278,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z6440,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,(R Z7626 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R Z7820 u108 108),(R u1 Z91 1)⟩,⟨(R Z1117 u24 24),Z4811,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1924,Z5618,Z1924,Z1924⟩,⟨(R u84 Z2670 84),(R Z6706 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z295 u78 78),Z3726,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1330,(R (R Z5095 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2159,(R Z5853 u120 120),Z2159,Z2159⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6970 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z501 76),Z3955,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1501 29),(R (R Z5172 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6220,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3044,(R Z7354 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4375,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1752,Z5436,Z1752,Z1752⟩,⟨(R u113 Z2515 113),(R Z6528 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3297,(R (R Z7714 u92 92) u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,Z4842,Z1161,Z1161⟩,⟨(R Z1972 u104 104),(R Z5676 u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2745,(R Z6778 u64 64),Z2745,Z2745⟩⟩,⟨⟨(R u103 Z336 103),Z3767,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1375,(R (R (R Z5112 u14 14) u60 60) u78 78),Z1375,Z1375⟩,⟨Z2193,Z5996,Z2193,Z2193⟩,⟨(R Z2969 u60 60),(R (R Z7015 u64 64) u104 104),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4133 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1556 29),(R (R (R Z5188 u14 14) u78 78) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),Z6284,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z7514 u92 92) u104 104),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u84 Z923 84),Z4511,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1789,(R Z5469 u120 120),Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R Z6576 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,(R Z7744 u104 104),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3333,(R Z7749 u108 108),(R u1 Z9 1)⟩,⟨Z936,Z4534,Z936,Z936⟩,⟨Z1799,(R Z5490 u120 120),Z1799,Z1799⟩,⟨(R u113 Z2552 113),Z6592,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3589,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1170 u24 24),Z4850,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2015 103),(R (R Z5702 u60 60) u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2751,(R Z6810 u104 104),Z2751,Z2751⟩⟩,⟨⟨(R u103 Z344 103),Z3783,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1386,(R (R Z5117 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2209,Z6006,Z2209,Z2209⟩,⟨Z2976,(R Z7045 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4142 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1567 29),Z5208,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z6352,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7539 u104 104) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,(R Z7777 u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z1019 84),(R (R Z4751 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1830,Z5535,Z1830,Z1830⟩,⟨(R u49 Z2589 49),(R Z6640 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3641,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4888,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2044,Z5745,Z2044,Z2044⟩,⟨(R Z2786 u120 120),(R Z6849 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 Z384 80),Z3826,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z5135 u14 14) u60 60) u78 78),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2241,Z6082,Z2241,Z2241⟩,⟨Z2995,(R (R Z7151 u64 64) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4166 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5249,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2435,(R Z6406 u92 92),Z2435,Z2435⟩,⟨Z3200,(R Z7604 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,(R Z7808 u104 104),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z4774,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5588,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2649 u60 60),Z6680,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z270,Z3691,Z270,Z270⟩,⟨Z1307,(R (R Z5068 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5802,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,(R Z6873 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z469,Z3875,Z469,Z469⟩,⟨(R u93 Z1490 93),(R (R (R Z5153 u14 14) u78 78) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z6182,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3029,(R Z7269 u104 104),Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4214,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1725,Z5302,Z1725,Z1725⟩,⟨(R u49 Z2502 49),(R Z6496 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3254,(R (R Z7696 u64 64) u92 92),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,(R (R Z7831 u64 64) u108 108),(R u1 Z103 1)⟩,⟨(R u88 Z1124 88),Z4816,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1943,Z5638,Z1943,Z1943⟩,⟨Z2705,(R Z6724 u108 108),Z2705,Z2705⟩⟩,⟨⟨Z300,Z3735,Z300,Z300⟩,⟨(R Z1356 u92 92),(R (R Z5100 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2179,(R Z5926 u108 108),Z2179,Z2179⟩,⟨(R u113 Z2927 113),(R Z6993 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z525,Z3990,Z525,Z525⟩,⟨(R u29 Z1509 29),(R (R Z5177 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z6240,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3049,(R (R Z7370 u104 104) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z883,Z4404,Z883,Z883⟩,⟨Z1757,Z5447,Z1757,Z1757⟩,⟨(R u113 Z2521 113),(R Z6542 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3312 u120 120),(R Z7725 u92 92),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,Z7756,(R u1 Z18 1)⟩,⟨(R Z959 u20 20),Z4570,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,(R Z5499 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R (R Z6604 u104 104) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3596,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1175 88),Z4859,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2021 103),Z5710,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2768,(R (R Z6831 u92 92) u104 104),Z2768,Z2768⟩⟩,⟨⟨Z353,Z3797,Z353,Z353⟩,⟨Z1403,(R (R Z5122 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2215,Z6016,Z2215,Z2215⟩,⟨Z2983,(R Z7099 u104 104),Z2983,Z2983⟩⟩,⟨⟨Z550,(R (R Z4147 u14 14) u78 78),Z550,Z550⟩,⟨(R u93 Z1582 93),Z5220,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),Z6368,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7543 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,Z7789,(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4756 u14 14) u78 78),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1834,Z5541,Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R (R Z6651 u64 64) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1244 84) 88),(R Z4900 u120 120),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2048,(R Z5751 u60 60),Z2048,Z2048⟩,⟨Z2792,(R (R Z6856 u104 104) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R u88 Z391 88),Z3832,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u29 Z1471 29),(R (R Z5139 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2253,Z6120,Z2253,Z2253⟩,⟨Z2999,Z7206,Z2999,Z2999⟩⟩,⟨⟨Z724,(R (R Z4171 u14 14) u78 78),Z724,Z724⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5259,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6418 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3207,(R Z7608 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R Z7812 u104 104),(R u65 Z69 65)⟩,⟨(R u93 Z1088 93),Z4801,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1894 u39 39),Z5608,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6684,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z277,Z3715,Z277,Z277⟩,⟨Z1321,(R (R Z5072 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2139,(R (R Z5811 u60 60) u120 120),Z2139,Z2139⟩,⟨Z2841,(R Z6882 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z483 u12 12),Z3880,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1494 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z6196,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3033,(R Z7312 u104 104),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4250,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1733,Z5419,Z1733,Z1733⟩,⟨(R u113 Z2508 113),(R (R Z6508 u92 92) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3260,(R (R (R Z7705 u92 92) u104 104) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3534,(R Z7841 u64 64),(R u65 Z117 65)⟩,⟨(R u88 Z1134 88),Z4825,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1950,(R Z5659 u120 120),Z1950,Z1950⟩,⟨(R u113 Z2719 113),Z6746,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z314,Z3758,Z314,Z314⟩,⟨Z1360,(R (R Z5104 u14 14) u78 78),Z1360,Z1360⟩,⟨(R Z2184 u108 108),Z5958,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2939 113),(R Z7002 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4012,Z531,Z531⟩,⟨(R u93 Z1531 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z6260,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3080,(R (R Z7376 u64 64) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R Z904 u20 20),Z4450,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1761,Z5453,Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6552,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3316 u120 120),(R Z7733 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,(R Z7762 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z970 84),(R Z4605 u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1822,Z5512,Z1822,Z1822⟩,⟨Z2575,(R Z6612 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R u84 Z179 84),Z3617,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u88 Z1181 88),Z4867,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5718,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2778,Z6839,Z2778,Z2778⟩⟩,⟨⟨Z366,Z3806,Z366,Z366⟩,⟨(R Z1407 u92 92),(R (R Z5126 u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2232,(R Z6028 u64 64),Z2232,Z2232⟩,⟨Z2987,(R Z7137 u104 104),Z2987,Z2987⟩⟩,⟨⟨Z557,(R (R Z4152 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1592 93),Z5230,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6380,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3180 u64 64),Z7559,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3418,(R (R Z7800 u104 104) u108 108),(R u1 Z41 1)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z4761 u14 14) u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1838,(R Z5555 u120 120),Z1838,Z1838⟩,⟨(R u113 Z2612 113),Z6660,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z250,Z3665,Z250,Z250⟩,⟨(R u29 Z1260 29),(R (R Z5059 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2053 u39 39),Z5777,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2805,(R Z6860 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z434 65),Z3855,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),(R (R (R Z5144 u14 14) u78 78) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z6148,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3017,(R (R Z7247 u64 64) u92 92),Z3017,Z3017⟩⟩,⟨⟨Z750,(R (R (R Z4175 u14 14) u78 78) u120 120),Z750,Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5266,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2471 80),Z6430,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3233 u64 64),(R Z7616 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R (R Z7817 u64 64) u104 104),Z88⟩,⟨Z1112,Z4808,Z1112,Z1112⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5614 u60 60),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u84 Z2664 84),Z6696,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z289,Z3722,Z289,Z289⟩,⟨Z1327,(R (R Z5091 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2156,(R (R Z5847 u60 60) u120 120),Z2156,Z2156⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6931 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z495,Z3884,Z495,Z495⟩,⟨(R u93 Z1498 93),(R (R (R Z5162 u14 14) u60 60) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z6212,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3038,(R Z7331 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4334,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,Z5432,Z1749,Z1749⟩,⟨(R u113 Z2512 113),(R Z6516 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3293,(R (R Z7709 u92 92) u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z7846,(R u65 Z127 65)⟩,⟨Z1146,Z4837,Z1146,Z1146⟩,⟨Z1968,(R Z5669 u60 60),Z1968,Z1968⟩,⟨Z2736,Z6770,Z2736,Z2736⟩⟩,⟨⟨(R u103 Z330 103),Z3763,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1369,(R (R Z5109 u14 14) u78 78),Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z5980,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2964,(R Z7012 u104 104),Z2964,Z2964⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4123 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1553,(R (R Z5185 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z6274,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3100 u92 92),(R Z7391 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u84 Z920 84),Z4494,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1786 u39 39),Z5458,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2529 49),(R Z6568 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3321,(R (R Z7741 u104 104) u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R Z7772 u104 104),(R u65 Z27 65)⟩,⟨Z980,(R Z4694 u120 120),Z980,Z980⟩,⟨Z1826,Z5527,Z1826,Z1826⟩,⟨(R u49 Z2579 49),(R Z6630 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3632,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1193,Z4874,Z1193,Z1193⟩,⟨(R u103 Z2029 103),Z5736,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2782 u120 120),Z6843,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3820,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1411 u92 92),(R (R Z5131 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2237 u108 108),(R Z6060 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2991,(R (R Z7145 u104 104) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4161 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1606,Z5237,Z1606,Z1606⟩,⟨(R u109 Z2421 109),Z6392,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3195,(R (R Z7587 u64 64) u92 92),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3430,(R Z7804 u104 104),(R u1 Z45 1)⟩,⟨(R u29 Z1051 29),(R (R (R Z4765 u14 14) u60 60) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1860,(R Z5573 u120 120),Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R Z6672 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,Z3672,Z263,Z263⟩,⟨(R u93 Z1287 93),(R (R Z5063 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),(R Z5787 u60 60),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2827 103),(R Z6864 u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),(R Z6168 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3023 u60 60),(R (R Z7265 u104 104) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4183 u14 14) u78 78),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5281 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2492 49),Z6444,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3242,(R (R Z7689 u92 92) u104 104),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,(R (R Z7822 u64 64) u108 108),(R u1 Z92 1)⟩,⟨(R Z1118 u24 24),Z4812,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1931,(R Z5621 u120 120),Z1931,Z1931⟩,⟨(R u84 Z2674 84),(R Z6708 u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z296,Z3729,Z296,Z296⟩,⟨Z1351,(R (R Z5096 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2161,Z5855,Z2161,Z2161⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6982 u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z505,(R (R Z3978 u14 14) u78 78),Z505,Z505⟩,⟨(R u29 Z1502 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6224,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3045,(R Z7361 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4377,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,(R Z5439 u120 120),Z1753,Z1753⟩,⟨(R u113 Z2516 113),(R (R Z6530 u64 64) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3300,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z141,Z3581,Z141,Z141⟩,⟨Z1165,(R Z4845 u120 120),Z1165,Z1165⟩,⟨(R Z1973 u104 104),(R Z5694 u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2747,(R Z6798 u104 104),Z2747,Z2747⟩⟩,⟨⟨Z340,Z3769,Z340,Z340⟩,⟨Z1376,(R (R Z5113 u14 14) u78 78),Z1376,Z1376⟩,⟨Z2197,(R Z5998 u104 104),Z2197,Z2197⟩,⟨(R Z2970 u60 60),(R Z7017 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4134 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1557 29),(R (R (R Z5189 u14 14) u78 78) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),Z6288,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7523 u104 104),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u84 Z924 84),Z4514,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1791 u39 39),Z5471,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2548,Z6580,Z2548,Z2548⟩,⟨Z3327,(R Z7745 u104 104),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36852 ok36852)
