import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s31824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522861) (lf 57349) (lf 57349)) (node (lf 1044936279761125512) (lf 123155906297886) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13758980235) (lf 8855355999663247949896) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 7674521151578461880332) (lf 15772246187) (lf 15772246187))) (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1044920335097200652) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856721) (lf 9076861011850404134926) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 864785697394393132) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 7822338308443889827870) (lf 12416639157) (lf 12416639157)) (node (lf 2056403) (lf 1130537657895387172) (lf 2056403) (lf 2056403)) (node (lf 136905775308983) (lf 9076689887159191650340) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10551960982613777399822) (lf 8855211853688846254096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864796144030826654) (lf 8855355985369596788782) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852630117) (lf 1130538762373087342) (lf 7852630117) (lf 7852630117)) (node (lf 141304224751809) (lf 8707908152260916215888) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 138550008840236) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 1080976069211586636) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823949) (lf 8707800028486463782924) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702591025331) (lf 14228111444) (lf 134702591025331) (lf 134702591025331)) (node (lf 7986667591) (lf 1130512367651176462) (lf 7986667591) (lf 7986667591)) (node (lf 16577880243) (lf 8707908119275567382548) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283283) (lf 1135006073083625524) (lf 117110136283283) (lf 117110136283283)) (node (lf 516139) (lf 1080950780444147742) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 140754334040102) (lf 16980353237) (lf 16980353237)) (node (lf 8121131113) (lf 8707755006783841157158) (lf 8121131113) (lf 8121131113))) (node (node (lf 303139) (lf 7379508356586416799760) (lf 303139) (lf 303139)) (node (lf 680003) (lf 9298059832039456702516) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 9002650693891923230728) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 1153056760107286632) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1220741) (lf 3539279) (lf 1220741) (lf 1220741)) (node (lf 34637770711055) (lf 109963242962996) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965261) (lf 138005084799003) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574767) (lf 6124994650483552600078) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603750411) (lf 10940039198) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772796967) (lf 6420241643651337650206) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 1130534358286712852) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664576213) (lf 7305739397988488773654) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546503) (lf 1008918477656555596) (lf 10671546503) (lf 10671546503)) (node (lf 2056363) (lf 7822320301741961707564) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1130533262130511942) (lf 14967038111) (lf 14967038111)) (node (lf 1153058410315284664) (lf 1153030368606601272) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8412526040113556504708) (lf 9150449830861283524624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 864791192469504054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 7674674271766769500168) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375377))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 12953444525) (lf 136351656640566) (lf 12953444525) (lf 12953444525)) (node (lf 62127843385361) (lf 1130534357481406472) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 7674674275065304383502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851340) (lf 14227767363) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 7010591510958326464662) (lf 783713205037154334) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 1130537656955863062) (lf 778333) (lf 778333)) (node (lf 9298262528114529304756) (lf 9076734915458884042774) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237129) (lf 131951059927056) (lf 1237129) (lf 1237129)) (node (lf 1564735) (lf 7084369475098456277038) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1130533264412213352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653533) (lf 8560226107782356140102) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11208532105) (lf 954842294296150032) (lf 11208532105) (lf 11208532105)) (node (lf 7047094345) (lf 7896125303430559924288) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 8781713103371979554824) (lf 136904835899593) (lf 136904835899593)) (lf 3490079)))) (node (node (node (node (lf 548871) (lf 3506479) (lf 548871) (lf 548871)) (node (lf 11745468587) (lf 10604232734) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 963880279876485192) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 8781388846397831544844) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13490069641) (lf 3342709) (lf 13490069641) (lf 13490069641)) (node (lf 12148170899) (lf 116561923440716) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1130534357749841932) (lf 14430134419) (lf 14430134419)) (node (lf 17248952553) (lf 7674521155976508391444) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 12013707411) (lf 12013707411)) (node (lf 1515703) (lf 9298077834343338311710) (lf 1515703) (lf 1515703)) (node (lf 9224371956932425629850) (lf 1130504672680280102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1117028513516142774) (lf 8781587017975575740452) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 12819095695) (lf 6641611572038928285712) (lf 12819095695) (lf 12819095695)) (node (lf 1441187619047702584) (lf 1116988373556199470) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 140754334679156) (lf 16443580645) (lf 16443580645)) (node (lf 141303956250849) (lf 9003074071839315427408) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 15906218155) (lf 105564793733166) (lf 15906218155) (lf 15906218155)) (node (lf 8707854109071898132620) (lf 9150593983432754987092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 1153035863212032012) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 3473791) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025301) (lf 138552827412566) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 1062934733740933134) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867093) (lf 7305649325995941199894) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954862087049461892) (lf 900825489529700416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 7379481350381815316524) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 1130517868027969592) (lf 6510338135) (lf 6510338135)) (node (lf 141303956300021) (lf 8560226090190170095654) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1400995) (lf 9150395787665754980368) (lf 1400995) (lf 1400995)) (node (lf 15369674953) (lf 9298077846437966217268) (lf 15369674953) (lf 15369674953)) (node (lf 7986798631) (lf 1153002877594271752) (lf 7986798631) (lf 7986798631)) (node (lf 3514795) (lf 1153056760375722092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3277145) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594852366) (lf 123157382692916) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436416017) (lf 1130481580922486792) (lf 5436416017) (lf 5436416017)) (node (lf 7449960495) (lf 9076473702282449567758) (lf 7449960495) (lf 7449960495))) (node (node (lf 96217938911367) (lf 11678277678) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508503) (lf 8855211861385427648542) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120885333) (lf 1130493676490096662) (lf 8120885333) (lf 8120885333)) (node (lf 139104933028053) (lf 1153022669743390742) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429642887) (lf 1117024657037197379) (lf 14429642887) (lf 14429642887)) (node (lf 4362575925) (lf 900814491930394668) (lf 4362575925) (lf 4362575925)) (node (lf 15101321425) (lf 140750777180230) (lf 15101321425) (lf 15101321425)) (node (lf 2056315) (lf 1153035866164822072) (lf 2056315) (lf 2056315))) (node (node (lf 10846928735012479320070) (lf 7896107262643771342864) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126458200129735) (lf 900819989488533558) (lf 126458200129735) (lf 126458200129735)) (node (lf 13282196226605860044900) (lf 8560181037701221892104) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3358995))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 1974447) (lf 112163071557696) (lf 1974447) (lf 1974447)) (node (lf 132505178579145) (lf 140754333794312) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662171752) (lf 7674737325460087685134) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956877) (lf 15033172035) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 9297969747952281223198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 140747555692566) (lf 778315) (lf 778315)) (node (lf 69827109511255) (lf 1153049058022850582) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1515669) (lf 6715326490739862650896) (lf 1515669) (lf 1515669)) (node (lf 8523358271) (lf 819750798149206062) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 140753058881640) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345131196) (lf 9076734941847163109446) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1908903) (lf 9298275985030361579536) (lf 1908903) (lf 1908903)) (node (lf 14027399367) (lf 918839885556187200) (lf 14027399367) (lf 14027399367)) (node (lf 16712081641) (lf 1153052355618258952) (lf 16712081641) (lf 16712081641)) (lf 3227941)))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 105564659515436) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285802504204) (lf 1135017065716875336) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 110016824881924623630630956) (lf 7674674273965792755724) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 136353133035596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433429) (lf 140754333827084) (lf 7852433429) (lf 7852433429)) (node (lf 1990771) (lf 7674674278363839266836) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 819754099167117364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515701) (lf 9298113863140357341214) (lf 1515701) (lf 1515701)) (node (lf 8389402717) (lf 1130517866820010022) (lf 8389402717) (lf 8389402717)) (node (lf 1112522164304265398) (lf 9003056033251550101540) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1302673) (lf 7527055287578597376016) (lf 1302673) (lf 1302673)) (node (lf 1581247) (lf 7527136372163099492404) (lf 1581247) (lf 1581247)) (node (lf 15906676901) (lf 7305541231908302716936) (lf 15906676901) (lf 15906676901)) (node (lf 1157563659344281792) (lf 1153055658985029712) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 15906218149) (lf 117659421818926) (lf 15906218149) (lf 15906218149)) (node (lf 7449665551) (lf 8855446079352376918102) (lf 7449665551) (lf 7449665551)) (node (lf 9298240007368016167084) (lf 9076861010750892507148) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918813498284261508) (lf 9664225296) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322458773) (lf 138553498501216) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 1130485979774369812) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 7305658333195195957270) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256632915856606773254) (lf 1080969471201927232) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564851) (lf 7379508371979579588652) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 1130534360702631992) (lf 778327) (lf 778327)) (node (lf 141303956299961) (lf 9076734924254977064998) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10773348927599370608674) (lf 7822239221555506102288) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14295867525) (lf 954862085505450036) (lf 14295867525) (lf 14295867525)) (node (lf 15638257863) (lf 1153003977105915912) (lf 15638257863) (lf 15638257863)) (lf 3211529))) (node (node (node (lf 2617434119) (lf 3539291) (lf 2617434119) (lf 2617434119)) (node (lf 16040452263) (lf 12080627764) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 1130504670667014152) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 6789149494732342476814) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206245908618) (lf 12214362166) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93696104730989123407855638) (lf 6715398556030482104350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510256201) (lf 891795194289283094) (lf 6510256201) (lf 6510256201)) (node (lf 136905641074869) (lf 8781541974282720559126) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782145171) (lf 98965710602256) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 8855392013067104190508) (lf 8389107765) (lf 8389107765)) (node (lf 17248821457) (lf 1062963871671484496) (lf 17248821457) (lf 17248821457)) (node (lf 2056435) (lf 1153049060304551992) (lf 2056435) (lf 2056435))) (node (node (lf 12282355879) (lf 7822338300747308433424) (lf 12282355879) (lf 12282355879)) (node (lf 126458200121478) (lf 9150666024534118629430) (lf 126458200121478) (lf 126458200121478)) (node (lf 13282196226605860028488) (lf 8560226073697495678984) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3293461))) (node (node (node (lf 1188959098322862084) (lf 3342697) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417361) (lf 131954281152576) (lf 1417361) (lf 1417361)) (node (lf 132505178546321) (lf 1130485979237498892) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107241) (lf 9076689875064563744782) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187983) (lf 16643981379) (lf 1187983) (lf 1187983)) (node (lf 66524279136309) (lf 7527136360068471586846) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810635) (lf 891802896575283236) (lf 1810635) (lf 1810635)) (node (lf 69826975260727) (lf 1153052356557783062) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 253979) (lf 9150296708473952649232) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 8855301942174068244526) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1099008061853302892) (lf 1990891) (lf 1990891)) (node (lf 69826975227967) (lf 9076843028238220197958) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1515685) (lf 95668115193886) (lf 1515685) (lf 1515685)) (node (lf 128106595147913) (lf 954868682575216704) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 8559928838321111941132) (lf 1925227) (lf 1925227)) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 117659287601196) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 8855401037858544992332) (lf 13758980237) (lf 13758980237)) (node (lf 139104127639757) (lf 7674737324360576057356) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 123159530176596) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832803989) (lf 747682759824424974) (lf 14832803989) (lf 14832803989)) (node (lf 16577896691) (lf 1153030366190682132) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645083369476) (lf 1008905283517022260) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711688377) (lf 963857190132301854) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 1130534359494672422) (lf 15101305045) (lf 15101305045)) (node (lf 66528440393785) (lf 7674674288259443916838) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1581201) (lf 9297942718657935556624) (lf 1581201) (lf 1581201)) (node (lf 17248559289) (lf 7896107282434980642868) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 6051171642093026263048) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 9003083092232709718120) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3539277) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 138550143057966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407022094) (lf 137997836312584) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 9298240007367613317292) (lf 1153055654421626892) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171471) (lf 864780748316999696) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 16107159664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 1130512368053829652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 112434676557187076642734132) (lf 8781397859094644441110) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10256777044239291965446) (lf 1080973872671359048) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466539) (lf 9150404810258172526636) (lf 1466539) (lf 1466539)) (node (lf 778271) (lf 140754334187576) (lf 778271) (lf 778271)) (node (lf 136905641238713) (lf 9076861025044543668262) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12148056197) (lf 819734305474789392) (lf 12148056197) (lf 12148056197)) (node (lf 125358554284164) (lf 9298276004821570879540) (lf 125358554284164) (lf 125358554284164)) (node (lf 16040911015) (lf 1153011673687425032) (lf 16040911015) (lf 16040911015)) (lf 3326217))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 116560447045686) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 1044920334828765192) (lf 53331750395921) (lf 53331750395921)) (node (lf 131957436268718) (lf 8707610878401625505806) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9346855575561) (lf 13422362691) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669463) (lf 8264925058224903012382) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549291054145634376) (lf 1130531059885998102) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9298276040563618513108) (lf 8560226081394077073430) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7896026205551422750854) (lf 112159850332176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 9150666019036560490540) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 1130538760359821392) (lf 827427) (lf 827427)) (node (lf 14020088513050675216444) (lf 1153052358839484472) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100617059360903) (lf 918813497277120528) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 7822320312737077985344) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016103) (lf 9076734907762302648328) (lf 16712016103) (lf 16712016103)) (lf 3359007))) (node (node (node (lf 1188989885118226438) (lf 3285391) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1581201) (lf 112163608428616) (lf 1581201) (lf 1581201)) (node (lf 1080987069898653840) (lf 1130504670935449612) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175194345) (lf 9002947934765865107470) (lf 16175194345) (lf 16175194345))) (node (node (lf 14026940557) (lf 1032259) (lf 14026940557) (lf 14026940557)) (node (lf 1405189058262908980) (lf 9298023791147809767454) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1827019) (lf 1130531060825522212) (lf 1827019) (lf 1827019)) (node (lf 136905775538391) (lf 7674593222366639472676) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1269907) (lf 6641602564839673528336) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 7896107279136445759534) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1108015258960576620) (lf 1876069) (lf 1876069)) (node (lf 14093884496544365527102) (lf 1153052359779008582) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637717129) (lf 109961766567966) (lf 15637717129) (lf 15637717129)) (node (lf 1044949476249747592) (lf 9150666030031676768320) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726091) (lf 5534689831825006821388) (lf 15906726091) (lf 15906726091)) (lf 3326247))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 155653) (lf 155653)) (node (lf 3154485291) (lf 131951999451166) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 9150503904843137646664) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 1153003977374351372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1122437) (lf 3195253) (lf 1122437) (lf 1122437)) (node (lf 3691421747) (lf 136352864600136) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 1130531059214909452) (lf 16309199059) (lf 16309199059)) (node (lf 16175177961) (lf 1153051256509267982) (lf 16175177961) (lf 16175177961))) (node (node (lf 1543675923) (lf 1135001675037114412) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297269) (lf 7896125284738862252062) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728667) (lf 1130538757407031332) (lf 1728667) (lf 1728667)) (node (lf 135805995245751) (lf 1153030367264423972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86441664369572064459407374) (lf 9150359758868735950864) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 9150539919346505515054) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 140754334629998) (lf 7315693605) (lf 7315693605)) (node (lf 141304224686305) (lf 8781695128555888640080) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 729663413244969092) (lf 3473729) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11068532865973856059428) (lf 11543756844) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15906611405) (lf 1117004866230616140) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091597) (lf 8781587004781436207116) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 99517816152213) (lf 123159664394326) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839052823) (lf 936833944174329870) (lf 5839052823) (lf 5839052823)) (node (lf 16309182643) (lf 1153049057888632852) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925125) (lf 900819991971561526) (lf 12147925125) (lf 12147925125)) (node (lf 516123) (lf 9298275992726942973982) (lf 516123) (lf 516123)) (node (lf 16980353229) (lf 1130512370469748792) (lf 16980353229) (lf 16980353229)) (node (lf 66528306077753) (lf 8781541983078813581350) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 319523) (lf 7527082309176361648144) (lf 319523) (lf 319523)) (node (lf 14295867593) (lf 900818889976905780) (lf 14295867593) (lf 14295867593)) (node (lf 7986864231) (lf 1152999579059339272) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 9003083094431732973676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1351813) (lf 3244369) (lf 1351813) (lf 1351813)) (node (lf 61027123585063) (lf 112162266251316) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436448785) (lf 698134917183275016) (lf 5436448785) (lf 5436448785)) (node (lf 7584210991) (lf 6789077437138304417806) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154370575) (lf 10603749406) (lf 3154370575) (lf 3154370575)) (node (lf 34638441930791) (lf 7527046288075924013086) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 1130537656821645332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576181) (lf 7674674279463350894614) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282224791) (lf 1080976068271767587) (lf 12282224791) (lf 12282224791)) (node (lf 2056347) (lf 8265042159511796252716) (lf 2056347) (lf 2056347)) (node (lf 123160269340830) (lf 1130534361642156102) (lf 123160269340830) (lf 123160269340830)) (node (lf 1121531563521933496) (lf 8560226100085774745656) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368103) (lf 864770301748576272) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 8855337975369133785142) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 9076626821371245559816) (lf 1908841) (lf 1908841)) (lf 3408145))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 16174669997) (lf 138550679928886) (lf 16174669997) (lf 16174669997)) (node (lf 62128917192721) (lf 1130537656016338952) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 9002839848374808018958) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250851336) (lf 14362632278) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651925158) (lf 7527082316872943042590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 1130538756467507222) (lf 761931) (lf 761931)) (node (lf 9298276040562678857908) (lf 1153035863883120662) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1515671) (lf 136349106503696) (lf 1515671) (lf 1515671)) (node (lf 4362592311) (lf 7379517380278345973806) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1130534363923857512) (lf 1892581) (lf 1892581)) (node (lf 141304224653501) (lf 8707800060372300988486) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15637733541) (lf 9150666003643397701648) (lf 15637733541) (lf 15637733541)) (node (lf 5436416009) (lf 8855355995265201438784) (lf 5436416009) (lf 5436416009)) (node (lf 16712016101) (lf 9003074032256896827400) (lf 16712016101) (lf 16712016101)) (lf 3522847)))) (node (node (node (node (lf 155659) (lf 3522863) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 95669054717996) (lf 11611234443) (lf 11611234443)) (node (lf 12249052440094493458444) (lf 1008916276150272072) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727060930605) (lf 9002749775282748817420) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1646729) (lf 3252619) (lf 1646729) (lf 1646729)) (node (lf 16308936883) (lf 117661435084876) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771796639890) (lf 1130537656284774412) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16175145169) (lf 1153003977911222292) (lf 16175145169) (lf 16175145169))) (node (node (lf 14161191059) (lf 1008901984982138926) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 918821193858514974) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 891803996086911014) (lf 1810525) (lf 1810525)) (node (lf 1117028513516011702) (lf 9002947946860493013028) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14966579343) (lf 6715398548333900709904) (lf 14966579343) (lf 14966579343)) (node (lf 175926223028284) (lf 7379517383576880857140) (lf 175926223028284) (lf 175926223028284)) (node (lf 1908965) (lf 140754334695542) (lf 1908965) (lf 1908965)) (node (lf 141303956250817) (lf 9076861048134287851600) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 109962840309806) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747527) (lf 9298167936022699835476) (lf 7449747527) (lf 7449747527)) (node (lf 130307497500845) (lf 9003056020057410568204) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 14362329174) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 1130538755930636302) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867061) (lf 7674584207470803320854) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 900825483422752832) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 7527055302971760164908) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 1130531062167699512) (lf 794719) (lf 794719)) (node (lf 136905775554793) (lf 8707800042780114944038) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1466531) (lf 9297969740255699828752) (lf 1466531) (lf 1466531)) (node (lf 14295834757) (lf 918833288486420532) (lf 14295834757) (lf 14295834757)) (node (lf 6912794663) (lf 6124994647185017716744) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 1153056760912593012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3342681) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 131953475846196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7584096337) (lf 1130485978969063432) (lf 7584096337) (lf 7584096337)) (node (lf 8523735087) (lf 1153003977508569102) (lf 8523735087) (lf 8523735087))) (node (node (lf 6420178585566483398790) (lf 11677491246) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633258023) (lf 9150359766565317345310) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510272585) (lf 747682760361295894) (lf 6510272585) (lf 6510272585)) (node (lf 139104933028021) (lf 7674737329858134196246) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429905047) (lf 86871082516496) (lf 14429905047) (lf 14429905047)) (node (lf 4362575917) (lf 7896125292435443646508) (lf 4362575917) (lf 4362575917)) (node (lf 17248821471) (lf 140754334302278) (lf 17248821471) (lf 17248821471)) (node (lf 1024123) (lf 8781695115361749106744) (lf 1024123) (lf 1024123))) (node (node (lf 10847144912193109418018) (lf 8855337954478412857360) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117661167575174) (lf 8855355989767643299894) (lf 117661167575174) (lf 117661167575174)) (node (lf 13282160193960349040712) (lf 8707754990291166740488) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178773))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 16174817455) (lf 116561118134336) (lf 16174817455) (lf 16174817455)) (node (lf 114912724066449) (lf 698136016963354636) (lf 114912724066449) (lf 114912724066449)) (node (lf 1657386792662171728) (lf 8560181040999756775438) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 114908697059469) (lf 16107462768) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653868811560468630) (lf 9297978755151535980574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 140754333909014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69827109511223) (lf 9003074039953478221846) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1515657) (lf 7084261372214724771856) (lf 1515657) (lf 1515657)) (node (lf 4228309039) (lf 7379562416274619760686) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 140754334580840) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345000124) (lf 1153035867104346182) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416508041) (lf 1116971880881782800) (lf 12416508041) (lf 12416508041)) (node (lf 15638012103) (lf 8855392024062220468288) (lf 15638012103) (lf 15638012103)) (node (lf 16175145161) (lf 1153055654153191432) (lf 16175145161) (lf 16175145161)) (lf 3260709)))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 1204357) (lf 1204357)) (node (lf 15771984011) (lf 109962706092076) (lf 15771984011) (lf 15771984011)) (node (lf 14027432139) (lf 8855392030659290234956) (lf 14027432139) (lf 14027432139)) (node (lf 110016382146554406048989228) (lf 8560117989505461846028) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 138552156323916) (lf 1482805) (lf 1482805)) (node (lf 16443416787) (lf 1130484879860072462) (lf 16443416787) (lf 16443416787)) (node (lf 7986913395) (lf 9076626827968315326484) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 954849990877544478) (lf 16711622837) (lf 16711622837)) (node (lf 6241820749) (lf 1130531060959739942) (lf 6241820749) (lf 6241820749)) (node (lf 2039929) (lf 1153049058962374692) (lf 2039929) (lf 2039929))) (node (node (lf 1581215) (lf 7822203192758487072784) (lf 1581215) (lf 1581215)) (node (lf 1581245) (lf 7822284277342989189172) (lf 1581245) (lf 1581245)) (node (lf 2007269) (lf 7674476113383164837896) (lf 2007269) (lf 2007269)) (node (lf 1157563659344150720) (lf 1153056758496673872) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 15906349229) (lf 123156980039726) (lf 15906349229) (lf 15906349229)) (node (lf 12322920488879407054918) (lf 1117010363788755030) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8855504637150434525356) (lf 1153051256375050252) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7527046280383705464964) (lf 734173610343907344) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936804533563976614036) (lf 15033417824) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 1130493676355878932) (lf 122609976533143) (lf 122609976533143)) (node (lf 112434676557187077582389300) (lf 7674593214670058078230) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10256777031044682629126) (lf 105564056043584) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564843) (lf 9297969755648862617644) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 1130537659237564472) (lf 8523604055) (lf 8523604055)) (node (lf 136905775456441) (lf 1153035864956862502) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10773348923200854310916) (lf 7896026197850478526480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125358554317000) (lf 9150593965840568942644) (lf 125358554317000) (lf 125358554317000)) (node (lf 15638257831) (lf 7674584199774221926408) (lf 15638257831) (lf 15638257831)) (lf 3227913))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 12819226767) (lf 105565330604086) (lf 12819226767) (lf 12819226767)) (node (lf 62127843418185) (lf 1130512367248523272) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436268774) (lf 7305658328797149446158) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 783713206245908614) (lf 12886237248) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93696104730988573316399126) (lf 7084333437505344225310) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120967253) (lf 1130512368188047382) (lf 8120967253) (lf 8120967253)) (node (lf 139104664461525) (lf 9002902903167637831702) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615985488007) (lf 100065222246416) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 9298113870836938735660) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 1130533262801600592) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2056427) (lf 9076861034940148318264) (lf 2056427) (lf 2056427))) (node (node (lf 15503581351) (lf 8855355968876922372112) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 1080963974583681078) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 8707800026287440527368) (lf 136905372803303) (lf 136905372803303)) (lf 3162391))) (node (node (node (lf 9740205138888510980100) (lf 3195245) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1974445) (lf 136352327729216) (lf 1974445) (lf 1974445)) (node (lf 132506252353681) (lf 738675560435449868) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194349) (lf 1153030365788028942) (lf 16175194349) (lf 16175194349))) (node (node (lf 14026940559) (lf 16912769148) (lf 14026940559) (lf 14026940559)) (node (lf 66524816023607) (lf 7822284265248361283614) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056413) (lf 1130512369127571492) (lf 2056413) (lf 2056413)) (node (lf 69826975162455) (lf 9076897045045469675542) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 221203) (lf 9297870661063897497616) (lf 221203) (lf 221203)) (node (lf 8523341871) (lf 9150449847353957941294) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 1130537662727225452) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902529118) (lf 1153049061244076102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351817) (lf 98966650126366) (lf 1351817) (lf 1351817)) (node (lf 15638077641) (lf 8855401031261475225664) (lf 15638077641) (lf 15638077641)) (node (lf 7449976939) (lf 8781289767206029213708) (lf 7449976939) (lf 7449976939)) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 123156845821996) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832771277) (lf 963882478899740748) (lf 14832771277) (lf 14832771277)) (node (lf 139104127639725) (lf 8560181039900245147660) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 131955623329876) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443416725) (lf 1130494775464869902) (lf 16443416725) (lf 16443416725)) (node (lf 16443662547) (lf 8560226080294565445652) (lf 16443662547) (lf 16443662547))) (node (node (lf 1243039680132456452) (lf 1080962874132160564) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 2039993) (lf 1008893186406088734) (lf 2039993) (lf 2039993)) (node (lf 15101305037) (lf 1130537658029604902) (lf 15101305037) (lf 15101305037)) (node (lf 8121147497) (lf 1153022670817132582) (lf 8121147497) (lf 8121147497))) (node (node (lf 1843345) (lf 783705508455759888) (lf 1843345) (lf 1843345)) (node (lf 2105537) (lf 8265042163909842763828) (lf 2105537) (lf 2105537)) (node (lf 7449944167) (lf 6789041405042750504968) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 1153052362060709992) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 11677974574) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 138001057775643) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 6789068429939049660430) (lf 1957999) (lf 1957999))) (node (node (lf 25840603766799) (lf 900799095143424016) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857884217955877012) (lf 138555109113976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 1130517865612050452) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028083) (lf 9002758787979561713686) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671546515) (lf 1135017068199903304) (lf 10671546515) (lf 10671546515)) (node (lf 1466523) (lf 7379562415175108132908) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 1130517868967493702) (lf 8523603999) (lf 8523603999)) (node (lf 141303956185273) (lf 7674737348549831868472) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15369412773) (lf 7379562399781945344016) (lf 15369412773) (lf 15369412773)) (node (lf 125358554316932) (lf 1135006070600597556) (lf 125358554316932) (lf 125358554316932)) (node (lf 16577781959) (lf 7305658325498614562824) (lf 16577781959) (lf 16577781959)) (lf 3195149))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 131404458745999) (lf 117659958689846) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418129) (lf 1130531058946473992) (lf 62127843418129) (lf 62127843418129)) (node (lf 131957436235950) (lf 8781397854696597929998) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 44531361898509) (lf 13691543628) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418983) (lf 8855220868584682405918) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549304248285167688) (lf 1062934734277804054) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9298276040563618513076) (lf 8707800033984021921814) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237141) (lf 116557896908816) (lf 1237141) (lf 1237141)) (node (lf 16980091061) (lf 1080958477025542188) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 140751448268880) (lf 942183) (lf 942183)) (node (lf 14020088513050138345532) (lf 9076897063737167347768) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005875364007) (lf 8855391997673941401616) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028807) (lf 9150485886046581620800) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 1153035862943596552) (lf 15638257865) (lf 15638257865)) (lf 3408159))) (node (node (node (lf 1188989885118226436) (lf 3375473) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1974465) (lf 116561655005256) (lf 1974465) (lf 1974465)) (node (lf 1080987069898621072) (lf 891797947766325260) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17248952559) (lf 9076734911060837531662) (lf 17248952559) (lf 17248952559))) (node (node (lf 14026940557) (lf 783715955963707422) (lf 14026940557) (lf 14026940557)) (node (lf 1405189058732695606) (lf 7896107270340352737310) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2056415) (lf 1062939682415673380) (lf 2056415) (lf 2056415)) (node (lf 136905775538359) (lf 7674674287159932289060) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1269899) (lf 6715389541134645952528) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 8265042160611307880494) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1130538762238869612) (lf 7315726437) (lf 7315726437)) (node (lf 115457101795695841518534718) (lf 9076897071433748742214) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1515657) (lf 112160789856286) (lf 1515657) (lf 1515657)) (node (lf 1663051) (lf 9298276011418640646208) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 7674512144379207122956) (lf 15906726059) (lf 15906726059)) (lf 3375405))))) (node (node (node (node (node (lf 155655) (lf 3408175) (lf 155655) (lf 155655)) (node (lf 7181017131) (lf 136350046027806) (lf 7181017131) (lf 7181017131)) (node (lf 128656552321162) (lf 9150548940839411433544) (lf 128656552321162) (lf 128656552321162)) (node (lf 1941613) (lf 7674584201973245181964) (lf 1941613) (lf 1941613))) (node (node (lf 13490004101) (lf 3228021) (lf 13490004101) (lf 13490004101)) (node (lf 7717969971) (lf 138551887888456) (lf 7717969971) (lf 7717969971)) (node (lf 14295916691) (lf 1062934733606715404) (lf 14295916691) (lf 14295916691)) (node (lf 17248952557) (lf 1153052356020912142) (lf 17248952557) (lf 17248952557))) (node (node (lf 82814444134824463330082835) (lf 810743601377476654) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526455) (lf 8855355976573503766558) (lf 12953526455) (lf 12953526455)) (node (lf 2056395) (lf 140748495478820) (lf 2056395) (lf 2056395)) (node (lf 135805189939383) (lf 8560226089090658467876) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10671546511) (lf 9297933711458680799248) (lf 10671546511) (lf 10671546511)) (node (lf 1441187619047702584) (lf 9150548926545760272430) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 1130538762775740532) (lf 7852564517) (lf 7852564517)) (node (lf 141304224686273) (lf 9003056057440805912656) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1089541) (lf 3506497) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856059404) (lf 98967723868206) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14832738445) (lf 1135019264740130892) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091565) (lf 9002947933666353479692) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322573477) (lf 131955757547606) (lf 134702322573477) (lf 134702322573477)) (node (lf 7986667543) (lf 1130517865209397262) (lf 7986667543) (lf 7986667543)) (node (lf 9224480056519836713138) (lf 9076861015148939018260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408773) (lf 1008906383028650038) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558540946620442) (lf 1116979577463177246) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1135030266232471756) (lf 936849882931986459) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8121131065) (lf 9076689888258703278118) (lf 8121131065) (lf 8121131065))) (node (node (lf 1351843) (lf 7822230214356251344912) (lf 1351843) (lf 1351843)) (node (lf 15369609417) (lf 7822338320538517733428) (lf 15369609417) (lf 15369609417)) (node (lf 7449927719) (lf 7674512142180183867400) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 9076870070726705397868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3178841) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 116560312827956) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 1130480481410842632) (lf 6510223433) (lf 6510223433)) (node (lf 8523735147) (lf 7305586271203111387150) (lf 8523735147) (lf 8523735147))) (node (node (lf 81604190059559036492267526) (lf 11544059948) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772698647) (lf 7822194193255813709854) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272597) (lf 1130538756333289492) (lf 6510272597) (lf 6510272597)) (node (lf 134706483601589) (lf 8560117995003019984918) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14429708439) (lf 1080976071694614604) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150015983770) (lf 8855337969871575646252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 1130537660177088582) (lf 1843297) (lf 1843297)) (node (lf 1153058410315186360) (lf 9002947957855609290808) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 30239724199943) (lf 7527172381168909221904) (lf 30239724199943) (lf 30239724199943)) (node (lf 118210990497927) (lf 9150485880549023481910) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642341) (lf 1153022668803866632) (lf 66528037642341) (lf 66528037642341)) (lf 3457297))) (node (node (node (lf 11208417415) (lf 3228003) (lf 11208417415) (lf 11208417415)) (node (lf 1581231) (lf 12214845494) (lf 1581231) (lf 1581231)) (node (lf 101553901350691461164236816) (lf 1130538755527983112) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856913489) (lf 9076626824669780443150) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250834952) (lf 14362001475) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653869361651925142) (lf 7822230222052832739358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 140747554906134) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 8707908120375079010326) (lf 2023543) (lf 2023543))) (node (node (lf 12416376969) (lf 138548129792016) (lf 12416376969) (lf 12416376969)) (node (lf 4362592303) (lf 7896026214343152943150) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1130537662458789992) (lf 1925349) (lf 1925349)) (node (lf 141304224522429) (lf 8781587036667273412678) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1515687) (lf 9298239956233342550032) (lf 1515687) (lf 1515687)) (node (lf 57729796874249) (lf 9150503900445091135552) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 9076861008551869251592) (lf 15638241481) (lf 15638241481)) (lf 3178789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 98967589650476) (lf 15772000427) (lf 15772000427)) (node (lf 12249124497688531386380) (lf 1080973870188331080) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129722466349) (lf 1153011673955860492) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1138699) (lf 3277175) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 123158993305676) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1130538755796418572) (lf 1744981) (lf 1744981)) (node (lf 17248952529) (lf 7674584206371291693076) (lf 17248952529) (lf 17248952529))) (node (node (lf 12013723795) (lf 1080959575597277230) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 8855392005370522796062) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 1130512369261789222) (lf 6510321749) (lf 6510321749)) (node (lf 9150697582724241866934) (lf 9076734923155465437220) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 122606218043535) (lf 7084333429808762830864) (lf 122606218043535) (lf 122606218043535)) (node (lf 175926223028280) (lf 9150404814656219037748) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443613413) (lf 5460866824533992112136) (lf 16443613413) (lf 16443613413)) (node (lf 141303419248833) (lf 9003083079038570184784) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1409392645) (lf 1409392645)) (node (lf 12684992677) (lf 112161863598126) (lf 12684992677) (lf 12684992677)) (node (lf 5436399631) (lf 1080980467258097748) (lf 5436399631) (lf 5436399631)) (node (lf 139104127393965) (lf 1153049057351761932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460773) (lf 131956428636256) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211661586583) (lf 140747891392526) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528305913909) (lf 9076536757075279380502) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30238650327059) (lf 954868685058244672) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548443) (lf 7822203208151649861676) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 1062950677531951160) (lf 8523620447) (lf 8523620447)) (node (lf 136905775554745) (lf 8781587019075087368230) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1351717) (lf 810727106220032016) (lf 1351717) (lf 1351717)) (node (lf 15369576581) (lf 8265096207105371308084) (lf 15369576581) (lf 15369576581)) (node (lf 16040927463) (lf 7305586267904576503816) (lf 16040927463) (lf 16040927463)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 11745452175) (lf 136351522422836) (lf 11745452175) (lf 11745452175)) (node (lf 6510223377) (lf 1130493675550572552) (lf 6510223377) (lf 6510223377)) (node (lf 110621361578709332567834670) (lf 7305649321597894688782) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 711647915559436422) (lf 12080930868) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65425170161703) (lf 9297933719155262193694) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120967255) (lf 1130494776001740822) (lf 8120967255) (lf 8120967255)) (node (lf 136905641205973) (lf 8560181045397803286550) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 100615985488019) (lf 94567664025616) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 9150503889449974857772) (lf 8389140541) (lf 8389140541)) (node (lf 15101305041) (lf 1044949473161969744) (lf 15101305041) (lf 15101305041)) (node (lf 1040507) (lf 9003056044246666379320) (lf 1040507) (lf 1040507))) (node (node (lf 10847144907794593103878) (lf 9150485859658302554128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457260597382) (lf 9150548930943806783542) (lf 126457260597382) (lf 126457260597382)) (node (lf 13282196222757368004680) (lf 9076689871766028861448) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195157))) (node (node (node (lf 40133315338247) (lf 3260777) (lf 40133315338247) (lf 40133315338247)) (node (lf 16174669969) (lf 117660629778496) (lf 16174669969) (lf 16174669969)) (node (lf 132506252353741) (lf 698139315498287116) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662138960) (lf 8707754993589701623822) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731956873) (lf 16107044931) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 819742002056183838) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1130494776941264932) (lf 1827037) (lf 1827037)) (node (lf 66528440148023) (lf 9076861016248450646038) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 101165137297544) (lf 7379409277394614468624) (lf 101165137297544) (lf 101165137297544)) (node (lf 4228309023) (lf 7822284274044454305838) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 1071986464089030764) (lf 1990887) (lf 1990887)) (node (lf 9445872513899808129212) (lf 8781695123058330501190) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15637880999) (lf 1134986279391297552) (lf 15637880999) (lf 15637880999)) (node (lf 13490512009) (lf 9150539929242110165056) (lf 13490512009) (lf 13490512009)) (node (lf 16712016073) (lf 1153056753664835592) (lf 16712016073) (lf 16712016073)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 112161729380396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323595) (lf 954875279644983372) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091627) (lf 9002839847275296391180) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 13691240524) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916693) (lf 1130485979371716622) (lf 14295916693) (lf 14295916693)) (node (lf 7852679251) (lf 1153022669609173012) (lf 7852679251) (lf 7852679251))) (node (node (lf 1243022085866012676) (lf 900818886352863267) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16711622837) (lf 8855401012569777553438) (lf 16711622837) (lf 16711622837)) (node (lf 8389369941) (lf 1062940781927301158) (lf 8389369941) (lf 8389369941)) (node (lf 66528440393833) (lf 9076861023945032040484) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1843359) (lf 8855220860888101011472) (lf 1843359) (lf 1843359)) (node (lf 1581241) (lf 9150449850652492824628) (lf 1581241) (lf 1581241)) (node (lf 16443547813) (lf 8559919828922833928200) (lf 16443547813) (lf 16443547813)) (node (lf 1157563658807279808) (lf 9003074085033454960744) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 15906218125) (lf 131953073193006) (lf 15906218125) (lf 15906218125)) (node (lf 12322848423588385046542) (lf 9298276029010826690656) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9298240007368015970476) (lf 9003083041655174840332) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828891648401546) (lf 774708755769425936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424759972) (lf 136355548954736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 1130494775867523092) (lf 135804653068439) (lf 135804653068439)) (node (lf 112434676557187077582258228) (lf 8560036930209727168534) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10256777044239291965458) (lf 918844286085726280) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564827) (lf 7822239236948668891180) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1130538758749208632) (lf 6376054815) (lf 6376054815)) (node (lf 141303956283625) (lf 8707908129171172032550) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10773348927598900822020) (lf 8855256889685120040976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 116561924391044) (lf 9298167918430513791028) (lf 116561924391044) (lf 116561924391044)) (node (lf 16577847527) (lf 8707601867903835865096) (lf 16577847527) (lf 16577847527)) (lf 3260681))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 16040583343) (lf 109963377180726) (lf 16040583343) (lf 16040583343)) (node (lf 44535388905489) (lf 936833943771676680) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080995317913796782) (lf 7674593210272011567118) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206178758790) (lf 12885450816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107859607) (lf 7822203200455068467230) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967241) (lf 936833944711200790) (lf 8120967241) (lf 8120967241)) (node (lf 139104664461493) (lf 9076689879462610255894) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782210711) (lf 105562780467216) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559221) (lf 954857687458938924) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 1071971070926241872) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 1153051259327840312) (lf 2072701) (lf 2072701))) (node (node (lf 12282290311) (lf 9150503874056812068880) (lf 12282290311) (lf 12282290311)) (node (lf 5436416071) (lf 9298276005921082507318) (lf 5436416071) (lf 5436416071)) (node (lf 16175145191) (lf 8781587002582412951560) (lf 16175145191) (lf 16175145191)) (lf 3277079))) (node (node (node (lf 9740205138888510980100) (lf 3244397) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174817453) (lf 138551351017536) (lf 16174817453) (lf 16174817453)) (node (lf 1008921229187940496) (lf 1130494775330652172) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303419363561) (lf 8560226076996030562318) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14026940559) (lf 16912449603) (lf 14026940559) (lf 14026940559)) (node (lf 66524816023605) (lf 7896071241543333707806) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810587) (lf 936838892849070116) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 1153055655092715542) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 221195) (lf 711647914417700880) (lf 221195) (lf 221195)) (node (lf 8523341855) (lf 864786794422992942) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 1108015258624950299) (lf 1990819) (lf 1990819)) (node (lf 14093884496544902529086) (lf 9076861042636729712710) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1908901) (lf 100066161770526) (lf 1908901) (lf 1908901)) (node (lf 14027399305) (lf 9298122889031309770816) (lf 14027399305) (lf 14027399305)) (node (lf 7449960491) (lf 9002650696090946486284) (lf 7449960491) (lf 7449960491)) (lf 3260711)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 131952938975276) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906513101) (lf 9150666036628746534988) (lf 15906513101) (lf 15906513101)) (node (lf 130307900154029) (lf 1153030365653811212) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 136353669906516) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 828740405016592398) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 9002947938064399990804) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925139) (lf 1116991674574110772) (lf 12147925139) (lf 12147925139)) (node (lf 516157) (lf 9150666011339979096094) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 1130538757541249062) (lf 16980386013) (lf 16980386013)) (node (lf 66528440295481) (lf 7674737338654227218470) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1843393) (lf 6715425569931664982032) (lf 1843393) (lf 1843393)) (node (lf 581699) (lf 8855337974269622157364) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 7674485120582419595272) (lf 7986815079) (lf 7986815079)) (node (lf 3195139) (lf 9076897090125446414440) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155205) (lf 3408207) (lf 1155205) (lf 1155205)) (node (lf 25841409253391) (lf 100067638165556) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448841) (lf 129752774959212) (lf 5436448841) (lf 5436448841)) (node (lf 62129856929839) (lf 7305577264003856629774) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2080514063) (lf 1008895936393117712) (lf 2080514063) (lf 2080514063)) (node (lf 9002857885867424645268) (lf 16644030584) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951382) (lf 1130531059751780372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641320661) (lf 9076545764274534137878) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 1135017065582231619) (lf 12282159251) (lf 12282159251)) (node (lf 2056371) (lf 7822284272944942678060) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 1130531063107223622) (lf 15101321431) (lf 15101321431)) (node (lf 1153058410315284712) (lf 8560181064089500958776) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 99517413499013) (lf 7527136352371890192400) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 7379562420672666271798) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 8707610875103090622472) (lf 16577781927) (lf 16577781927)) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 123157516910646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 1062934733338279944) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407344877742) (lf 9076545759876487626766) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361898505) (lf 13690830915) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322663) (lf 9150368773764572102686) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549304248956272712) (lf 1130533258909286422) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9298276040563618382004) (lf 8781587010278994346006) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10134659209) (lf 117657408552976) (lf 10134659209) (lf 10134659209)) (node (lf 16980091053) (lf 9298276000423524368428) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 140754334384208) (lf 843843) (lf 843843)) (node (lf 141304224719085) (lf 1153055657374416952) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8486322024707295297670) (lf 9150539902853831098384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528713) (lf 900825487046672448) (lf 4899528713) (lf 4899528713)) (node (lf 136905372803301) (lf 8707908112678497615880) (lf 136905372803301) (lf 136905372803301)) (lf 3440927))) (node (node (node (lf 9731907719) (lf 3408241) (lf 9731907719) (lf 9731907719)) (node (lf 1974417) (lf 117661166649416) (lf 1974417) (lf 1974417)) (node (lf 8855446076609772716176) (lf 1130512367516958732) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194321) (lf 1153035863346249742) (lf 16175194321) (lf 16175194321))) (node (node (lf 14026940553) (lf 810737553727979550) (lf 14026940553) (lf 14026940553)) (node (lf 1405189058732695604) (lf 9298059819944828796958) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1826971) (lf 1130533259848810532) (lf 1826971) (lf 1826971)) (node (lf 136905775440087) (lf 1153022670682914852) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1302559) (lf 7527046280379342618640) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 8855337970971087274030) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 140754334613612) (lf 7852597349) (lf 7852597349)) (node (lf 141304224751857) (lf 1153055658313941062) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1908921) (lf 116558836432926) (lf 1908921) (lf 1908921)) (node (lf 630859) (lf 1116998269160849472) (lf 630859) (lf 630859)) (node (lf 16040943819) (lf 8559955859918876213260) (lf 16040943819) (lf 16040943819)) (lf 3391789))))) (node (node (node (node (node (lf 286727) (lf 3457327) (lf 286727) (lf 286727)) (node (lf 7181033515) (lf 138549069316126) (lf 7181033515) (lf 7181033515)) (node (lf 1679437) (lf 9298122893429356281928) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 8560027917512914272268) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1187977) (lf 3277173) (lf 1187977) (lf 1187977)) (node (lf 12282405043) (lf 13422805064) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1130533258238197772) (lf 16309215443) (lf 16309215443)) (node (lf 16175177937) (lf 9076897040647423164430) (lf 16175177937) (lf 16175177937))) (node (node (lf 10134659219) (lf 819750800632234030) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 9150503881753393463326) (lf 136902151184567) (lf 136902151184567)) (node (lf 1663131) (lf 140754334023716) (lf 1663131) (lf 1663131)) (node (lf 1117028513516142806) (lf 8707800041680603316260) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 14966579351) (lf 774698309201002512) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047702584) (lf 9150666020136072118318) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 140753864188020) (lf 15906709733) (lf 15906709733)) (node (lf 141304224555201) (lf 1153049061915164752) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 11611234469) (lf 100067235512366) (lf 11611234469) (lf 11611234469)) (node (lf 15906480269) (lf 963886876946251860) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590605) (lf 9076734909961325903884) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121270128132100) (lf 3441023) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702322573461) (lf 136353804124246) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003799) (lf 1130531059349127182) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 1153055654958497812) (lf 2007157) (lf 2007157))) (node (node (lf 14295670933) (lf 1080963973643788342) (lf 14295670933) (lf 14295670933)) (node (lf 1564861) (lf 1134993975972691998) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 936849885817864248) (lf 1826911) (lf 1826911)) (node (lf 8121032761) (lf 1153030367398641702) (lf 8121032761) (lf 8121032761))) (node (node (lf 1368227) (lf 8855247882485865283600) (lf 1368227) (lf 1368227)) (node (lf 13758963845) (lf 8855355988668131672116) (lf 13758963845) (lf 13758963845)) (node (lf 7986798663) (lf 8707529810309797806088) (lf 7986798663) (lf 7986798663)) (node (lf 3482023) (lf 9076897092324469669996) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3211609) (lf 1006706695) (lf 1006706695)) (node (lf 11142112669538808283150) (lf 117659824472116) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7583965257) (lf 698136016694919176) (lf 7583965257) (lf 7583965257)) (node (lf 69826438324271) (lf 7674521152677973508110) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96217938911371) (lf 11543273516) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508519) (lf 7895981169550786134046) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167561) (lf 140754333892628) (lf 5839167561) (lf 5839167561)) (node (lf 139104933028069) (lf 9076626829067826954262) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 123156242088032) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 9298059827641410191404) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 1130538759688732742) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1153058410180968632) (lf 9076734934150581715000) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 56628540203047) (lf 7822320286348798918672) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044231) (lf 9298059833138968330294) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751488355205487820872) (lf 7674737322161552801800) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3490065))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (node (lf 1433745) (lf 109964048269376) (lf 1433745) (lf 1433745)) (node (lf 123709085556937) (lf 140747891343368) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 1153022669206519822) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956877) (lf 15033720928) (lf 9731956877) (lf 9731956877)) (node (lf 9076626847213796245654) (lf 9150395795362336374814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 140747891458070) (lf 761883) (lf 761883)) (node (lf 66528440377399) (lf 9076843001849941131286) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1220745) (lf 9664708624) (lf 1220745) (lf 1220745)) (node (lf 4362592287) (lf 9150404811357684154414) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1130538761970434152) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 9002947965552190685254) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368201) (lf 1080943083862753296) (lf 1368201) (lf 1368201)) (node (lf 7047028745) (lf 9298077853035035983936) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803273) (lf 1153051256106614792) (lf 136905372803273) (lf 136905372803273)) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 100067101294636) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1117002667207360584) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 1153012773467504652) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739467) (lf 3342711) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 131955086458956) (lf 16308953267) (lf 16308953267)) (node (lf 5704933397) (lf 140747891376140) (lf 5704933397) (lf 5704933397)) (node (lf 9445818464107210014928) (lf 7674593213570546450452) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161207443) (lf 95668451393582) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 9150539910550412492830) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 936839992360697894) (lf 6510321741) (lf 6510321741)) (node (lf 1117028512710705334) (lf 1153035864822644772) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8191210140077751713934) (lf 7379481334988652527632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223011896) (lf 7379562419573154644020) (lf 175926223011896) (lf 175926223011896)) (node (lf 1941733) (lf 6789032397843495747592) (lf 1941733) (lf 1941733)) (node (lf 1157563659344281824) (lf 1153052360450097232) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 2483134469) (lf 2483134469)) (node (lf 11611185293) (lf 116559910174766) (lf 11611185293) (lf 11611185293)) (node (lf 7449747471) (lf 1117009264277127252) (lf 7449747471) (lf 7449747471)) (node (lf 9298240007368016167116) (lf 9003074034455920082956) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 774698310208405636) (lf 10939924496) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702859460757) (lf 136354475212896) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164759) (lf 140754333843470) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329300533) (lf 1153011674626949142) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832447049751) (lf 1008911880586788928) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 7084360466799689891884) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 1130533261190987832) (lf 6510338079) (lf 6510338079)) (node (lf 141303956300009) (lf 9002947947960004640806) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10773132750418740527108) (lf 7379517363785671557136) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369674957) (lf 9150539922645040398388) (lf 15369674957) (lf 15369674957)) (node (lf 16577798375) (lf 8707538817509052563464) (lf 16577798375) (lf 16577798375)) (lf 3178761))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 11745419407) (lf 138550545711156) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 1130494775062216712) (lf 7583965201) (lf 7583965201)) (node (lf 132507192090799) (lf 7674584203072756809742) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783705509597364358) (lf 12215148598) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424633159703) (lf 774706005782396958) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120885321) (lf 1130504671606538262) (lf 8120885321) (lf 8120885321)) (node (lf 136905641205941) (lf 8707754997987748134934) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118208171532435) (lf 95667175669776) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 9298077842039919706156) (lf 4094074925) (lf 4094074925)) (node (lf 17248821469) (lf 1130531063778312272) (lf 17248821469) (lf 17248821469)) (node (lf 2072827) (lf 9076843020541638803512) (lf 2072827) (lf 2072827))) (node (node (lf 10847144912192639614982) (lf 900799098767605776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575462789254) (lf 963870384271835190) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13282196226605860044872) (lf 1153030365385375752) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3277077))) (node (node (node (lf 40133315338245) (lf 3309929) (lf 40133315338245) (lf 40133315338245)) (node (lf 1581229) (lf 123158187999296) (lf 1581229) (lf 1581229)) (node (lf 132506252353737) (lf 1130484879725854732) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792527921232) (lf 8781541969884674048014) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9731956873) (lf 16644333688) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558581) (lf 7379562407478526738462) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 1130504672546062372) (lf 1810643) (lf 1810643)) (node (lf 69826975260759) (lf 1153051257046138902) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1269787) (lf 7822131135164449013776) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 7896071250339426730030) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 1130534364192292972) (lf 1892515) (lf 1892515)) (node (lf 9335178535360133824700) (lf 9003056051943247773766) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15637733513) (lf 94568603549726) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035271) (lf 9298113881832055013440) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063176) (lf 6789041407241773760524) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3326245)))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 15906480331) (lf 8265105227498765598796) (lf 15906480331) (lf 15906480331)) (node (lf 132507057873101) (lf 1153022669072302092) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 117661971955796) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443482325) (lf 1130493675953225742) (lf 16443482325) (lf 16443482325)) (node (lf 7986896947) (lf 7674737328758622568468) (lf 7986896947) (lf 7986896947))) (node (node (lf 1243039680132456466) (lf 900818892459933748) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 16711688377) (lf 9298122870339612098590) (lf 16711688377) (lf 16711688377)) (node (lf 8389369933) (lf 1130533259983028262) (lf 8389369933) (lf 8389369933)) (node (lf 8121147509) (lf 7305739406784581795878) (lf 8121147509) (lf 8121147509))) (node (node (lf 15101075615) (lf 9150368766067990708240) (lf 15101075615) (lf 15101075615)) (node (lf 17248559289) (lf 9298023803242437673012) (lf 17248559289) (lf 17248559289)) (node (lf 1876133) (lf 1152998479547695112) (lf 1876133) (lf 1876133)) (node (lf 1157561459784024256) (lf 9076861061328427384936) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1122437) (lf 3490125) (lf 1122437) (lf 1122437)) (node (lf 103915460010125) (lf 136351119769646) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879407054862) (lf 1117024657439916144) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9298226494919463764140) (lf 1153052355886694412) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891648401540) (lf 810737552788455440) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857885867424759956) (lf 138554572243056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 1130504671472320532) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434528969722038816768052) (lf 8707610882799672016918) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10256777044238822162438) (lf 1008916278633300040) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 8855256905078282829868) (lf 2056383) (lf 2056383)) (node (lf 1040479) (lf 140749837656120) (lf 1040479) (lf 1040479)) (node (lf 141303956283577) (lf 1153049059096592422) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12148121765) (lf 9150404794865009737744) (lf 12148121765) (lf 12148121765)) (node (lf 125358017413252) (lf 1080962875072053300) (lf 125358017413252) (lf 125358017413252)) (node (lf 16040911047) (lf 9002749773083725561864) (lf 16040911047) (lf 16040911047)) (lf 3293449))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 16040452239) (lf 112162400469046) (lf 16040452239) (lf 16040452239)) (node (lf 62128917192781) (lf 1130517864806744072) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 8560036925811680657422) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1187857) (lf 13423108168) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 7895990176750040891422) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449786155080) (lf 1130517865746268182) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 139104664330421) (lf 1153030366324899862) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782145159) (lf 109960827043856) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980123837) (lf 963864886713696300) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 1130534362313244752) (lf 942181) (lf 942181)) (node (lf 14020088513050675347516) (lf 9003083065844430651448) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15503646887) (lf 9298077826646756917264) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874311) (lf 1116992771602710582) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 9002947931467330224136) (lf 136904835915977) (lf 136904835915977)) (lf 3326231))) (node (node (node (lf 1188989884648439812) (lf 3162479) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16174653585) (lf 12885934144) (lf 16174653585) (lf 16174653585)) (node (lf 1080978823225868432) (lf 828747552983023628) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507192074449) (lf 8781587005880947834894) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187981) (lf 1335422) (lf 1187981) (lf 1187981)) (node (lf 1405158271937331252) (lf 9150449838557864919070) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827027) (lf 1130517866685792292) (lf 1827027) (lf 1827027)) (node (lf 113038991888536552793096246) (lf 1153056754604359702) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1302683) (lf 6420241635954756255760) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 7527172397661583638574) (lf 12953575607) (lf 12953575607)) (node (lf 1089999768121016482) (lf 1108015261108060268) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 14093884496544902398014) (lf 1153051260267364422) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15637880997) (lf 105563719991326) (lf 15637880997) (lf 15637880997)) (node (lf 15638012041) (lf 963875881829974080) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 1152999579327774732) (lf 16040960235) (lf 16040960235)) (lf 3309863)))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 59927477723173) (lf 136350985551916) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432077) (lf 9298239989218691383372) (lf 14027432077) (lf 14027432077)) (node (lf 139104396091621) (lf 8560226075896518934540) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 138552693194836) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1130504671069667342) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 1153035863748902932) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 1116991671687995444) (lf 14295408787) (lf 14295408787)) (node (lf 499755) (lf 9298239963929923944478) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 140748629696550) (lf 14832804045) (lf 14832804045)) (node (lf 8121147449) (lf 8560181054193896308774) (lf 8121147449) (lf 8121147449))) (node (node (lf 123158188507280) (lf 7084360451406527102992) (lf 123158188507280) (lf 123158188507280)) (node (lf 614467) (lf 9150485879449511854132) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 8707502788712033533960) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 1153055660595642472) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 105565196386356) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223437) (lf 138004682096667) (lf 6510223437) (lf 6510223437)) (node (lf 8523751535) (lf 7674512145478718750734) (lf 8523751535) (lf 8523751535))) (node (node (lf 3154255887) (lf 89619862372368) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 16912466044) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 1062934734143586324) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641320629) (lf 1153012774138593302) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429642899) (lf 109959619084355) (lf 14429642899) (lf 14429642899)) (node (lf 1400987) (lf 7896071249239915102252) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 1062958374113345606) (lf 15101321375) (lf 15101321375)) (node (lf 9445854497302812360888) (lf 9076689898154307928120) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125906229502117) (lf 8855301925681393827856) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839069255) (lf 8855301946572114755638) (lf 5839069255) (lf 5839069255)) (node (lf 15503777959) (lf 1153012773199069192) (lf 15503777959) (lf 15503777959)) (lf 3162383))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 1433773) (lf 131953610063926) (lf 1433773) (lf 1433773)) (node (lf 53331750363153) (lf 1130533257969762312) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 7305739393590442262542) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 14228414548) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 9297942726354516951070) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549304248956256328) (lf 1130534358420930582) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 9150688575524852891828) (lf 9002947939163911618582) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12416376981) (lf 123154966773776) (lf 12416376981) (lf 12416376981)) (node (lf 1135012671898681516) (lf 1116987274044571692) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 942147) (lf 1062977065811017832) (lf 942147) (lf 942147)) (node (lf 141304224719037) (lf 1153056756886061112) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1368229) (lf 9298113855443775946768) (lf 1368229) (lf 1368229)) (node (lf 57729259986953) (lf 7822338327135587500096) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145189) (lf 1153049057083326472) (lf 16175145189) (lf 16175145189)) (lf 3473695))) (node (node (node (lf 9731907719) (lf 3457393) (lf 9731907719) (lf 9731907719)) (node (lf 1080969475363537040) (lf 123158724870216) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 5839167571) (lf 936833944040112140) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 1153049057485979662) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1712273) (lf 783720904101576748) (lf 1712273) (lf 1712273)) (node (lf 12416639157) (lf 900806795349000222) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 1130534359360454692) (lf 1728715) (lf 1728715)) (node (lf 136905775440055) (lf 7674737337554715590692) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10551960982613777399830) (lf 7822194185559232315408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 900815591442022446) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 1130537662861443182) (lf 7047258149) (lf 7047258149)) (node (lf 141304224751841) (lf 1153056757825585222) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1908873) (lf 117658348077086) (lf 1908873) (lf 1908873)) (node (lf 15772262603) (lf 7822338331533634011208) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 9076464693983683182604) (lf 16040943787) (lf 16040943787)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p31824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1140c2903d019a40d480582530022007400f906520760804132825f20c641ac1e8906902b141ae25984b7095a1424689871b1a39419606b8045030a033400f8011207a094c81d81631c7e1e6c036806b0402099412f906502960f44834c5630b760704833c28705c5419606b8045030a033400e903b02c6056425b819f07d215443a28bc4a0c715340cf5061869a0e2a792c593008608b415681c09c7f38fc2df8f24a0bf40fc4094fb78b36002400385f30cc215ec2b08fb70b9d38fe82480df00da011c022901d049e09440f481df03ca398473b8e751c9e056c8228e3ea0b70d6c1ae81c0a0b31e8442484daa0af085c13f4f25808a3c8e0a583d09e432a4404f8a1e9e3f0d2c7da4ed5813e283a685c87910291e6e15f80df00da0124025804d008e011400380011a161e6c7658e451d62093c0d381dd0ac615ac2cc85bd0b66077c0f28ed51d9a3aa4760857f0e3a1734435879f0fce06cc10b822120b63b3a3cdc2bf0092012c02380450f363acc818901c8f37035c024804b008e01148248ccb1c8233341f483cb208e0f342b185b70b763ae475e90511d6e1e6c06980cf0316004404b905e9caf12041dc479b80960124022903b1d6a01b411d871b0f35342e15f80df00da012c0268047008a395c6858e691e3a093c0d381dd0b7216cc0ef81e502b63d947b08eff1e76411474b4d0b9cae035c025804d008e4164729903d1cae41646854f17834a010c0114d0b809601340238e5304ae3c8c11d8185057e01b406b8045019a058c00e8f1702b2342c2a484b51e4a1c7c82b8f210f363c7c34583f308f5415e20e868708f1342e15f8045009601340238e53030a035c066801d02b2058c78b8011206a095c791823b1a1a342c03690611e3e1c9c83184af09023c943cd90571e41418e284854d083611e4135819ea0c30fcc2c5904720bf0ee482ec4810a11416672b82bf00da035c0268047008a001c00081a720b207742b1856b0b3216f42d9903d1ce239ac0ef81e51c9a397c2bf871d0b9a21ac3cf87e70366085c1108e6d20b710743438632a0b3395c1278047009a09447378e3d809a011c0ad81631c7a397c036804d008e07a40ef8e6b1c9a411614c80070002166c393857f2089415e2c7841d0775395e15f80df01ae012c02380451cae407482b903d1ca9415e15f901d01ae40f464d8c9920a70fa41e683cb0ac615ac25984ad208e1424209840500220eda823c54d083611d272bd0470476037c03680d70096011c0ad81631cae39547478f19030a095c8298f2ca0ab163c21183b2a0a7344468782bf008a033481a8011003a056424f84b3096e12b479885090e3e396472d8f2b0f36413e7948f2f87d640e272dc58f08460eea72cc48d092e404414e8f2e9caf058c11d806d01ae012c023904f1ca20fa403680d70096011c022903b079a395c2db85bb0e4e396c72e879b1cb2414620e868708ed413e0b1823b057e01140c28257019a40d481d900b002200740ac84b3096e12b41f483cd0ac60edc20e841b0a1234646848d131a3a345c393879aa08f037c0368047000e00040ad81632092093c71f8e6104a207a40ef8e771cea393c393859b208d404600280012021413644a87cc90ef224c43b504b895a1422824c5bf008a4102823c57f053241162e681b5208740fc435504187d20f32430c59700860eda3cdc5a30012001c2bd86610be61734434879b10c221dc2b086f10c99404608c901109b540fe44a87e6a07b0614068503b87de40e62d883cc8fdf04241a247a58f4a1fba04dc17b013540de43c8848a06b025c0665033853a2eba818ce47049e3aca813c0d7033d1a7615285950d3a1b823ecd0270fb13f463d387de8f5b1eb43ec483f9fa220fa817c5f70ca540b62df83cca057069c0ee5029832a27da41dc83b204f229442a5025823e049401150238a22151a810d0170a8d407e2df83d0a03b069c2df81dc8f7b222c3de501b914a20ea3e7c8790f9d21d64458874a02340443e650198e9e1db23d3c7a7107d1ff644d87fc8f5b1eb442a8546a02f226442b50159412404e0c98a76a0232254423500f862e40362f68744a01705dc0bd80cca0131aac1a88758a00f228c33550058b5e17ba801c5630e1140062b685710ca53ffe2b185650ca53ff62da87088ee718fc3b98ffb8cda228e45188a510f521fe3d3887e9ff33ee444b47738e9a14dc31f87729fef0bac7fac33904b93fce0d481ab06893ed63a6863f1f693fc620085089fdf1d3c1ae862d0edd3fb63d387c501c11f1e7f383868f531ea43e34feb817a14e47e14fe984120d641a24fe7913220827f2c0c312d93f8e1ac81b704713f862c983b89fbf1f9432dc8930fe1196632c856b0cb53f7605e8fbc81a3034400b80d29fb7207c1c34fd9915a209e1c387ab8f56209a405c7ab10153f5e3a685370ef13f563cd88610ac13f4e7e687789fa322044544fcf84923f3645488079102201a401c8a510053f2e240849c9f9306e41004fc78cd61d6c43e8899913622627e2c05701993ef63a68fbc9f8705c41b3838b03023f0640f8fbf914a1f627dec53902e218fc1ba877903023eee45587e190ba1f827dcc8a511453ede434889310c13ed61b485370ef23ece1c58fb19146229440f438f88960e362958546863b0e3c18e838c9f5f05c4297836702fd3eb6301833f0a11) (ReplayFast.packedGroup 6 0x430611a8427016542fe2bd85cca17b16d438885710cb942ee75a8868a17300a40ad8e8ca16f18c42b886d8a16b05f43da807700f202f485280d72082393a260c3ed1d7512fe25f84f7098140b6034902ca167120425e50b18d32164c2bb50af82ce3a32856c049026e000c03b50ab80724122854c2cf2131429e40e88710b91429601580271c09428e1ce83c102662ccc41744a98b4e12a41e050a1a116013484fc86f00ee427642987b6a13716ec174c05d079d0b9e173833105d139c60d08e70a133068c849509783460b1c0e78edb0b9d42560d181cd1dba01da849c5a100a2073a848c6990e5a1c32847c1a302060b140e78137211b1fd4599c8790fa90af603183cc85730af419482b8965f05c43a6852d06ea1ddc7dd817e8dc705142a084bc8dbb1b745cb8353165d1b761a6834906962cca31cc6e30ace1b7231ac6390aca18d244ec74b0a2e027c66a860f044a22743ffc8810ffd2fbe35586ad17dd20064148800a117167c2e650898fe2421e05f81cca10b1ca478750838b2e0702840c4950a1141fe04980aea0fb1a6483dc5930db541e61bd82e0a0eb15d40114f43a0d641d47a15073889e41ca7a1d06b1e8541de2c784270c7141d63928f84a0e702fc3218e769fa709243a68fd2a0e32074438506f8e4e1c94715506d8b3e168478e41b3834200bc11081b2a0d71c9c3908f44a0d3024c0655065812602ca387c74f0f251c2e385856d0e1d418e0d390618b7a0772828c0cf0416024c11c48a78a32146c1dd4891914e203e448880ea09f1c2438382df0975412604980b0a08f05ec058504589061a92441c8951105410604980cca06306a410580229f8f0b1c0e74fb7803615da798c027005e36da796c7210e4e3d6a046c08d019d3cae1ce805507813ca63f5888790f2221a78cc28706893b7e0d385b90aed3b7632d87ae93bf0cb428449a593be26ac35489a493bf1aac35689de8fcf1f9c44a87b09db7196c4344ed19056224c3d74c9980323262767c3e507ae314a661cd330532330a75ec74b1f8d3aee01b83b89d7315dc3a8869f0a113ade192881f114a205a75ac89310553ace0d081b28eaf1d2c3ab4e8f8ea21a6c2844e71853215fc01881b49cdf0be43f888931021397e36b876a816f05142a0818e816b02d400880b69caf11640704e5582e20dc406181809c8b0d9483046d38da61b042bb4cd586a6183c3ad4ccb869a144429488158a8e0e2c208c85b10ba2092206c40d09c610423e8c74f0a421b243b7476d8a461db23d0c74f0ed61db434c858d0aed1e7e02083b48f3700343cf879c849b019c12645f18a8e1de4129cfb910a9093625b85bb07a1062e2c583b2831315fc0d9400781be0124025804d008e09340c48ecb1c8a3ac412780071ca63b42003c24d00920624026804b1d6207a4766800703ca1c9c7604007849a01240c4804d00963ac40f48ecd0b36001a036c30d0e89001e1268049031201340258eb1008e391412781e91d9a037c765879b00da035c003800103be07947548ec10afe1734435886d0f3e1e843f3881503660bec10b8221070609fc3438ece831309343cd80df00da035c024804b008e01ac02282531c8e3acc81885bf203a07a476c81df03ca3aac76187271996034c06783d10022007404b8e470316062476e8ed90afe335c66a816d1c9a12ac32c865d0a12197c33985650be212642e88edb077621ac11084070f3e21cc30947a38f461f42665ced90b3615fc76180d7000e00042e6886b10da1e7c3d087e7102a06d40d982fb05260a6414d821704420e0c7448edf1db609fc020849b0b261a141dd86230dc61b8437d874484a70934024804b008e412472082531d72095c7294253849a412412980490096011481d8eb507d20f342dd871b1d79094e0259049049a012402280471c82333466580d704a6034c067818b0022025c1f49047079a0f2c28485631cad094e0259049049a012402280471c8240ec75a806d01ae094c72a8e5f072a0fa482883cd1d6e16ec7db8ebd0d263aec75f868d0aa239b639b87969cbf011417485bb2081395672a879b00da0fa418d8bc49cab011481d879b00da035c13483e9079a2f1423d85bb0aa21d12729c67d0cb1393617284bd050e120409442d5856204a2126c0df01ae012c0268047008a093416a8e691caa3c7216ac24d0096013402382d51ca6035c0c28f27073615440cf44978926125c2844e3d8a8a067a16ac24d009a011c02281a71d1e38f473782510b7207a40ee8e6b05aa0b7c72f8e710b3a1c74026804703d239ac3cd806d01ae001c00081df03ca393472f857f0b9a21ac436879f0f421f9c40a81b305f6085c110838304fe1a1c7364e3d849a38f4747c0d7008a39560c28e549cb312341dc4e55849e034a71fc6f70aae173264cc01d0199093671f80df00da012c023804502c6326472a8f19049a1c7c3938f311e5212dc2dd8d0f87d60f3a126c16302b63a3c06b824d030a3c64022903d07a2033412982570ac615bc2dd85b1002200747968f2902b241141718ef9050e097c0e0424d82c63c640ad8e8f01ae12b4259849f030a34446878045207a033481a824d04ae004400f85091e5a396472d8f2b0c06413c8228fb71df21a442cb857707860ee2829c5b1079d326671f80470096418c64c8c9b01ae0114829506382c638fc06b804b00d6)) (q (ReplayFast.packedGroup 6 0x4de892801b001e04dc78290af0b62034c1e98cf719ea162c1dc83b70a3e449c25584b10df214241ff8576a24f42bc78280d307a644823eac3d3079904de782858b1df636cc857912500ce3aac8918ef9058a018c727804b03463c142d880d307a617bc33c8f090b4a073c3f887f5112621e43d787d50792127c09c8137017a000c0385115809616a438c9114a24b42bc06983d320723c12891cf05215e16c406983d300d20f322f8c52d0be1438e14e871921b521ce44a8872a1b70b1c737807a8f7f224c3df40d5803a0352857ceff01a63c141ee81ff1b65421e84790ae902f229440b832483db1f5443c87b481a73c1406981ed03fa01a477c80631c9e01746d980671d56011400780171df6421c86d90e2a24316c41e4511f8bc615da871c2c5034616c40e787f10fea224c43c87af0faa42b424f83eb0791421e77c8efb1d56421c2d28f090cf243362d890e2a10f16c486680d701b238142c583eb0bde09cc05741ed81a63c14843816b03d9446e24884da83db3c140f680d2a2231a6438341eda10e058c0f68ef9210e01147558db31dfe16ac1ce84a3078220ac44987af21ed07b60f690879dfe421c02d8ef90b563bec02c8eab058a0e740229110a21b128c88650879df63bfc022911b00ca017c0a08149028e3be48448f0d210e3bec6d98e4f21123c342d7870d0d323c2c392815b1e1616ac77d8e8d057200a414e8ae701864252886c39d221944761ad82b2a2373bfc7558efb073a011425181e91df244362d5910d22330b1486a50fd8eba3c3a069c0d31b663c1487e91178b620fc41e6511580f61a4c876c6f721da1fe2889c70105cd422602a9088a223128c1e0882f10f21f5409b8103215d443e38084bea1fb3c140698db302d643f2886d0cb0781442627f84f9097143f687e8efea1ff41a472750fd83de43f40b08eaaa1fb3be42d580551df60e74162910921a91e7644987d281a73c14069879ca1cb00e409440d39e5e034a2acc5590aaa42d616281ce8c9300f487f40d39dfe19242ac855503d207f477c8efb216a034a844c5a7219601ea069c04d01ae01dc84a87b70f5e08ec42988930fee42240e78e4f058a443406950cf89221ada03dc1a300f5192687e81e91df2012c32490871e1a433c872510d830a3aaa885c5f30c25433e86787f8a2131fe440e8833220f128c1e05105820604da324c64921f943962d481a321c9440e0c280cca1c315bc0114649809a192478681e91df243ec75590b90c9201348708076a1f70e7416784a921aa432e8658830a1c33c343dc90cf903a20cc8784d0f830a4102324c1e91df207f477d86491dfe43ec6874649a19e07f477d81e91df2012c32490e090c7012c03b46498f621ee43db8895103a214c43188330fee1922880c7b100ed43fe21383b6a19f433c87ecf2f1dfd43ee2d78cf719ea0094852858b07d60f3c1db84ab0962109621284190a11343e02580770f6e214c3fb8d0f0096068c2d781cf0b4a3c2433c90e38b16438a87cc4ab0a11433e0f48ef900963c1c867804b21c23bec87bc16900ee00a474650e1809601dc85ac003216a42e475550b58b56012c16284a3026e428c3ea88792169433e3db90cf10a60afc87050f58476033a879c15f1d1943c602685a6a1cb073c16390e4a1df0b6c16e834485ef0a4c1c182f6a1db207444750eb912a218c2b050e989360aa436f50e7812603a406750e583fa3bea7e3c1a3009601ee2d48fc680f301e4000807aa1c70fac2f746578bee195a870c7f721a9434e33885ad0cad19262d581a3039a08ec1ce85af21a615c434885610c923c243388656a1bf1a643ae86d88f3b3c14797879ca1bb057c75550db8b52421c7864d0f858a343c25b8eaaa1b308441a24d0f8b62343a86bc1a30b520b3c0e7479d8f3a3c1286ac1a30b56073a866c1a3058a073c86687f0a19f16bc2d581a3073a1ec43dc87b7219e225440e88530cf2218c41987f71e12434c2f986910ac1434e1ce81a30b56073c1e082bf093e1c32867c5ab03460e743d887b90f6e225440e885310c620cc3fb83c1039a127c11d90cf0e19433644987af00f11e7677f81e91df216ac0d1804d073a01e43d887b90f6e225440e88530f3a20cc3fb83c1039e127c25182bf1d56433477f804d073a03dc0788e05214a393c047800d020206440ac50cf8ae21a4432b85610be63c22866cef9009a0e742d580790f72207441983c109463aac0d187b710a61fdc0e681cf057e127c2d38f0d047640f47278431217a3c222d3c39d0b4e12841e050c9808205b2843c72f1e1d41b602290871b66017402c805b00ae3bfc7558ef920da393c1ed90c8a113068c84450c983460e7425183c11062214c3fb886f039a17342e582450e26197c864508787ce421a853d0a70ff1421e7838045210e01a40338ef91d5616848678e8d005201dc3dc87b7103a214c43887f70b9a172c38990cca19f433c0b48efaa19f1684162872721323b6c85f5087a19e3bfc2cf839d008a01dc3dc87b7103a214c41987f70782421c2518eaaa10f0114032805f1df2393c0d19086a1a31ebc03b50cf9dfe00a474681690b3e0e740228efb0e4e422c434889310560f04251815b1d55433632f86612193432478450cb90a61fda864c1a3039e42a40e682bf1e1a08ec863c5b51ffa43162b88654a187003c00b857b1e0e) (ReplayFast.packedGroup 6 0x42ba755c06920393a362918fee9cdb107c1db4e5982aa074406841dd890212e2069c1dd02c2034a727c13b004521c63cb86c90f29073e2d081a30cae073a153c2a70689034e0ee81e701a51f4e1f683cc81a71f4c06945c78cc2171a3fcc0510346441484690928f6f16ec1e644c1893e0f2a069c1dd1d563be402887b701a6168477d84c107a6421c72c81dc89833aac3db81dd01a63bec3938e4f1df2068c2d082c521261fe440e884b10e217342bc83ed0982123426d8e59893e129484d8f0c9c9f079c0ee4e05803a02ba6d9c5b7079933de2fb862e8c93163c3244cf5830a032a447c81d0ff11ede0ee81670f6d21162008428905703bc06647f18b6a1c1a3ebcedb0b951ede3db87d382d607723e6c38305f91ede77f80d31df61c9c1ed8e8d0b3e0e740ee87b71d56128c1e0882b1126211426d848d09223c2c2c9803701160ee23dbc16103b91d9638e807b0caf3b6c2e641dd9b66034c1f38db30fae3be402581dd111e3a3486e888f1d1a36cc32b81dd0eca1f5c77c87cd01a616843e985cd0b9e42fc2be865f1e0e3c2c83b90a500ee1edc42987f721523c3439691288fa7223c74680d31b66195c3eb8ef90b4201040d1849f10d221bc44988530fa61fc43db81cd00ee01e411d8003214a035c8368132911f36cc32b81dd0eca1f5c77c87cd01a6168424f912d0f7220744258871223613742e78f0b0a8a197c78783971cd9212607880ca8f9b127c06987130e361c847868f0b1e1e12dc75587cd22751f5e0f281dc8f9b1a640698029225a44c408187b10f720afc44a881d1ffa1f344388f090b361f5c783857b0cc2172a3ebc59321be1d74246907d052604623b2c1dd0cae127c6d980d30b863bfc1fc839d0b3e01341e088311056214c449886f0f5e44bc8968f0b1d1a1d9484585790082449a3b2d12d1d1a034c389871b22523c320eec657093e36cc0698efb0e4e39643b28045009601240238ef91d56393c0d385bf096e093c78681dd057e0554447881d0f7201e406b800720d238123b2d09102b63bec72c80d30b861d9403482008ecb195c0698efb0e4e39646d98eab0fae3c3487b85bb095612c48488cf719ea212484285550b3616842e88f091df2197c12881dd0e0219542ff85fd21de142478783930eca1e42424ce5901a636cc75587d71e1a16ec3938657093e21a4436886f112621e442987d30fe221243db90b509ba01dc03c90ad1df2151400180d7057e0774099826521fb05f40cf50f781a6170c879c1a70401424677d8e591b66034c3938657093e3a3489687b90f6e2074429884b10e21fdc88d84dd1e1615140b684b700ce3c342ce807b111e42fc2e78ef9057e3c1c32f81a70b7e07741328f0f0eba1e5272ccdb301a61c9c32b849f0b863bfc1fc839d0b3e01341e088311056214c449886f0f5e173485f80770af23c1c32490a48caf396487b815f1cb236cc0f28ef9009643dc6d986571e1a3a348488eff00ce034c2ce913d1cb244b43dc881d10e2173485f85cf0af215f4783865f1e160f441e5856d0ad63c3c3ae87370c5e0e8c36c5077a1fa41da848c04d0b4e3b448964657a1ee39648798e5921ee0b6489e8db301a6195c77f85bb212207947858ef90afa168402585cd224644b232bc02901a60134850912d0afa195c78590c11df143de7558e59227e3be489e8db3009243dc06985a10f721edc40e885310e21fdc2e690a90afa3c3489c8f0aa27f079472c513d9cb236cc06987130e361c847868f0b1e1e1a648608ef903461684025913d1d560b647fe8f0902be3a3489687b90f6e207442988710fee073432185cb0af63c1c3ae831120f944f6069871b1e1a1c8478590c11df2012c3899139225a44ee8948e8ca273034c8608ef90b421ee43db881d10a620cc3fb9099057e42442dd8eff220f0e7488350c18b7a0b5c84850b99d1e1424851c10f091541de11a90769cb3034c2e18e5904011f5e25287d69cb3449472c410b82161422840c4992101421602080d30b9a42fc2bc857d1e0e3c2c34c849b21620eec30c90850db139666d98efb01a61c9c2e18eff07f201348518eab1cb23c348608ef92172195e0d180d30b3e1ee43db881d10a621c43fb90bf0b9e0734783865f0476195a72cc04d01a6167c39385a7094220c44158853112621bc3d788450b9a01dc26d8579004a3962860ceff21824182851cdb31dfe013406985c307f244342518ef9214643045bc47d78e3a0b243eb888f8b3a223a89bc06707a143fe0d181cea16b068c2d090b4a14708ec069859f073a36cc02683c11056224c3d7807900ee035c0128003214a428c836d06d02fa02ec87f513584a2418232bc6431e1216d432b50c381b201d2830c065034e0b7c83050c1849e094472784311e1141b606b80d3002e430c860906ca267163486f4e3f81e20342447c871111e38fa3ebc81d0f721f5c8565131809244b40f69104a25f15f4390908aa25b00a403b50b9a17201da895c06307a144a634c90e98b2643a2892c069203d41c63dc90710b95448e83887b8a1f33b740384f05896243e2069cf0503fa034a857c067096e0f3a847c051211d04de28f849c81a742bc78285b101a60f4c09b911580ba0f3209bd1231df23bec85780d307a63c146d9804b224a003c0338eab058a04dc78685a9094a44548478f0b1d1a162c893c49b0771))) (q (q (ReplayFast.packedGroup 6 0x4594067904106fe33d47cb8665004a166c6bd8d770b96173c2be87131f4e126c158863903820d741158344a2cb03ac7ba80ef1bca00ac78a859722da45947c5516d87d2457a8b2ccf51f2e00940778de500563c540148ea522ca3e9c2be80d71f4a166c33285cb10de427403c51658b2e126c15883bb01560702075cfa522ca10c42158e8101d63e2a8b2c03d22c945ae87d8f38a2cb3e948b284311d0145a60ef8f14a2cf126c43c8fa6a2cb024c8b28f8b083e02c28b2c42b1f49440e02f9102a2c7162c1f9915ea2c30104842515f807a39b2881c0f3220545762c5913ea2b7039c83f514f80d23cba8a6c29b22b543e62c487350bdd434607780711bc933d67d280ef1bca453c67a8e31004e07a479c85a521a2453474080d9048a43e40e65159a13a01c28abc067207145360778de522823dd48a183e31f1543467d281e91e7216940fe8f5301de379467a8e31004e453c8a68f8b228e3a0407a90d10cb6073489e9158a28716c48a151478b4a009c06c9146a29b3e940f48f3901de379467a8e31004e455c8a4842b2299456e2c281b4a2af455c7d25159847640f4776515787d610ac7ba5155824e0ada8a9c3ff0c05454614382e4a29b3dd48a68e80a0bf417c17c514f81de379402581e91e71449e893811899eb3e940f48f390b4a03bc6f2804b03ea3c540fe8f5319ea453c0e6913d047609147768e8100be439a8a7c0ef1bca00ac3fb909d00ee0f4c88cc03d223133d60778de51f160f8c7d281e91e7216940778de5009607d478a802b03fa3d4c7c591491d0203a4049914f00ee1ebc32d913d1dda017c67a5057a0ae06ba8a7c0ef1bca08ec44d514d80c640e28a5c0ef07c637928a4c5a5009603748a3c24500ea451676e81cca2870fbc15e514181de0f746f2513f87d60eda89ec051058a43fa89dc28706f60b9289cc4ed097944ce2b183cca263049c7e5512f827e0442894c2991ce2417c17e51198b1639b2886c4a307aa0f0233ac5ad0ce903be077910ca22f017488b5059a1c6128c821d059105d03be07781671d4a07fc0fd81f31f2e3d4c78a85a11ce2410c88c511b836a3c52077c3d301de3a0402781671d4a07fc7cb83db0b423dd402e81fb03e63d4c78a8e710fca196c0e682451b663e9287ac39b1f51412e33d8fa881df022c01b81f31e2a07fc7cb90f51c6200bc2bf81fb1ea6079c79c80ef1d4a42140ae8fa71dda0a6c02881b51fbe42d2077c1fb1ea607fc7cb805701de079c79c872703e63c542bf911b1af635dc14c8e710fd640fc685886b05f244642e482c507c20f6c32f8eed1f163dd423b847b0796106c209853d2095449e3e787eaa2371684886c1e71e7143d607780330126446c7c5910d03ce07ec0f98f391e2a0f842bf85a11ea6015c2e5886b10d221b481f90f51a1639c47ba8ea507da42147d38f2d02ba0a6c17c82c51dd9446e0778033083e412288cc1fb03e63d4c78a87270afe1732886c0570cca3e94883c25721cd43ee2d081cc901b1ec43d7903f0cb606d475981cd21fe0d3c14a820306d61e6440682d0a1ef012c89650f58b56015432d90f5039940ae12c85b920553ab62518eaca1e3008c0a680caa1df0df41724131820604c2871c053220d437e35d8576a1bb0a1c15950db851e3c1a86ac2110aed432e2c687468def129437b50b789360eea780c56b0c5d3aa67808ea8a143101c85050afa0021c42852c51d0ecd428624683baa13716dc1e8509780a242d284ac2cf094a1fe2090c1210221424e2be87230b9942462c583b69d5b128475646758cea17ba827c5af209d3c0625184a51e01123e24787e309d5423618682e6a10f0edc1da8593093917462e885550b9d421624d8fe0a10701741e55077980a04bc5e2489d8e3a2272836c05d20a5416e0b3849ca09f1a643958706a08b100404d4cf199e233cc2844ff786f63fda814d0cb1e1940762c385eea0131d1c34c87449fdf163c1db47f1a0021fc27d6c4f70939397e44781cc99ab16fc1e740c181821e6a452c5bd209d22762d090969137012c84a489587be42823b2c5a10ec9224e02590da911b0154886488b86a62272440c7531f5921e61ed912e90cf012c871455980a21562432c05521f512a61ce84a890bb015488c41898342062242dc74b19a9214e3a78e5e90a30674814418182e206020d8c1a1036106be0d081ae836b06840da418382e2060a0bfc17102fd07260d181c887830e741e041cd834607320e5c1a303951dd63a687748ef71d343bd47778e9a1dda427c74b20111d663a587588eb71d2c3ad47798e9a1de2414c72922651f8e41487e2906f217442d481d90ba20da3dcc81d0f7120c64298830906b220441a47c591021f123e4c89b0f911e6644d87989033229440c4105914a0412426c8791119210e44588428f7722543dd400d912600322b0c8670ac1206e432856089d721442754819909a13aa3e4c84f09d50c9640d83248f33206419241058f920412006c79900193c963ae858d216d3c3e2db83c89e1b015486a4f0b87ba43c2784c1a521053c1e3a890448367160c0d940b782ee02da3b6c74f0ed9395629c8e549dff06947924efb834a416a088c17902211a963a886a4842b06a410a41c1834a0702301c7530c051dae3a7876a8ed31d3c3b447678e9e1d9a148c1ab0521063e0bb818e8edf1d3c3b74ef98b76) (ReplayFast.packedGroup 6 0x3ea47a983ef008e035c03880a11f2e07d478a87b1207e03ac33c914d1f4e16b48bd40a19f523d4c0778de51d02011c752802907de035c03887b51a161ec481f8e711e2a010c2cb80ff1f16267c39382fd052602840e0499f87de03dc7408ea51f523d4c67a8f3901de37941f780470052035c03887af0cb643fc3d8903f1ce23c541778597008641343dd8e31011e028c850811a826303fc7c540c18f5e1e7432d87b1034644f416281030aba0724060813087df43d475280ef1bca3ea47a98cf51e7200a47408047133e15541f78f8b01ba01c43d887af207e196c0e6823b209609fc10b80a120ae3c52825d04b01d502860778de51d4a00a4740804701ba01c43d887bb042e08bc718808f01410fbe4cf85551d4a03bc6f28fa91ea633d479c80291d02011c88d83ef00ee226c3d8823b0f7640fc13f821720ae459478a50d1903e0e2a82bc299035d0fbe752911b01de37947d48f5300523a048b88f9721a21ec43d781f5207e196c78a83ef053208ec82b499f9d4a03bc6f280291d02011c88c8f97133e0f9c03b499f99ea3ce488c8f97133e3e2c752911b01de37947d48f5300523a0402387b10f5e1eec81f865b1ce243ec78a823b04fe085c8b2c22f1c62023c06c80a0a233267c7c58ea5223603bc6f28fa91ea600a474090d10f621ebc81f865b22ca08ec1f750d181de379402390d100ee03641e991191c610fbe67a8f3901de37947408047039a07242d582c51eea3bb41f79156a23719f4075499f9d4a03bc6f28cf51e7200a4740804701d60374038909d10de267c32f86791f2e16841f285ca933f03bc6f283e31f523d4c67a8f3901de379475280291d02011c06e80710f5e196c3d8903f133e3e5c8b2823b039210b47ba83eb137607d4177911aa2cb09fc0fa82171d663c524cfc0ef1bca3a940148cf51e723ea47a98e81008e0374038909d10de1ebc32d87b1207e168473883e521f643fc78a85cd047609fc17882f3036e267a7d4c0ef1bca3a940148cf51e723a0402381fd1f2e16841f390f70f621ebc84e903f0cb621bc87d823b230e172c32f8fa9072e462475281fd1f2e461c7d4839703fa3e5c07b8e3119ea3ce474080ef1bca011c1f390f70f5e196c87d8241047a00a46ba8d7922ca023c2d087b1207e0bb40d18189036a203410e82950206205c3cd881f070e23528c4c27f03e2085c0c48f14a30f15fc8b2517d8b2e45f28c2c6751f51460e3f381b4a2f745d48bcd0f91f5145d61f5842d1ee945ce68582f8a2d700f41da514789660f42861c0ef00f23792838c59700860eea80fc57f20e13e9678a8d0f805601da67ac0eb209603ac12885cf8cb203aa260d09d10de03bc6f283df0e4e422a075ccf51f2e3e948b984c11e2a15fc2cd80eb0b9e3ce48b585cc81d745cc0758e3101de3794437909d000e03bc6f280eb1c6245cc8bc45cf81de37947d2804b22e603ac71891471d0233d47cb84c11e2a15fc8bb8f8b01ea009c2cd85cb0b9a197c7d485cf0f621ebc81f865b031206d410b8d0e8b8b009c02390c28983407c84e886f22e63e9467a8f970b3617142608eed01de37947d281df1e72012c8b980eb1c62451c740901f0f5e196c67a8f9721f608ec3328f8b01ea40f280fd17301d638c40778de50b9e001e00380788b9f45cc0778de501d645ec71844c1a2e603bc6f280eb1c62009c024807722e63e9467a8f970b36427443784c11f1619942e7901f22ea45960f88f148983427443787af1d6a196c8ba8f1501de379402491731f4a33d47cb859b21c63dd48b284c10b8b17142e744c187d233d47cb8fa5213a21bc3da903722e6166c2cb8043077213042e685c58e4e07c47a944c1891a45cc67a8f970b8a130426d517d80860ee28bac0ef1bca01248b980eb1c623e9467a8f970b3615fc8bb8f8b22ea3dd48be91818f5e45fe75a90e2a2fb45cc0778de501d638c4024917b804e01da8bcc027213d45de013859b01be1994838d07100e945d667a8f970afe03bc6f2804922e603ac71880271f4a166c03b87b1213a40fc43781b50b961734149865f0e261c847d383e901de37948b980eb1c62009c03b87af0cb645943da903707960f348ba849f0ada158c2a286df091a13628bad17301d638c47d280ef1bca0f3423d85bf01ea3ce48a38e80a2e733d47cb917181de0f9c6f2516599ea3e5c7d2806900c63ce48b78e8081d733d47cb80ef1bca0f9c0755127a24e06d2075c0ef1bca03ac0238e8100963ce4022824f21cd03ae67a8f9701d63c542bf91651f4a166c0778de500ee1ec43d7909d207e196c4378189036a172c2e682170cbe19947c58fa901f6343c79c916b83ca407e3938f529a1f3e9467a8f970b3643ec87f823b05e209fc1cb8f528203039c68740eba2ca03bc6f280eb1d02011c03b80eb22e23a02075c03b034a45940758f7519ea3e5c0778de50126018c011810101ce41040be901f00ee1ebc32d879d22d6127c0a781331dd9407e0778de50092012c7768f39029e407a8b5c063019e0f4411d85bf22d545c60778de5008e33d47cb8fa50f5e196c0ef8f3922df091487d5165a2ca03ac7ba80ef1bca00ac78a859722da3e2c0008cf51f2e3e942178e810126018c067823b22de21a432d90fb049e3ce28b7c0ef1bca00a4752802b1e2a03ac7ba859722da3e2c7d2842f1d02024c0318f170212)) (q (ReplayFast.packedGroup 6 0x1e0c7184ed18c7e1de2758c6e90eed3a960db82b49d0321fc3364e59890212ea72bc6411bc938c631290189bcb401c3bc4dbb9fa210da41ec5b5215d1f261ba87771f760602253c5bb0791060e06185390e9a192c21b883d10821e9c3e487e31152060c253877a907f20fc2194dad8c961de26d5c899109d35ee3bc883f086d35e628a86a90eb135d67fc8758933f1bd43bb488f86de217637587769017202c420481d8b76445233bc6e50eed126640e889e87e31014284425b80823fba12cc58d0db615c4317424182561b9417242198c1e38ca0fbc0670795078e04f80bb0302395c3e287de826304c40f1805500a636aa0f1c1311b7601446d641318092012c0268eb08213012c1ee85ab00ee3b441e040eb87e241b2050d14d0536417a046c0eb0142096424c8f75011a07a40fe81091e723d4c3d7865b10b904260fb8131048103be04680ef03fa3d4a077c1f703c604c40758259021202342d680ef1bca01dc3d8903f229a3e9c825917883ef03ac0508259093245047ba41e381d6028412c84991eea03bc6f283dd011a3c540fb8f5301de379407580a104b212647ba81e31e7216ac09881090cee226c3d7823b0cb63ad410c425987a604240778de504b201dc098c08d01de3794015813084b302341f58f750f5e196c12d8109014203ac11d82591e72173e2d581cc84b702342f585ce8433217478683c104323bb2120c1090ced08ae11d8219857e127c67a410981d602342d680a101de37940228049009601347768f391eea09647918eaa811b03bc6f282191e2a02340258d78811b086478a822b1eea3e5c07585b70142018c3ea80ef1bca023475280290cee1ebc32d825703e2077c7a98f39216a3bb4078903c81570424148408d84563dd407580a100c616dc10c8f15007e3e5c3ea80ef1bca35ec6bb80ab1c62009c00387b5206e09048388407011a16846bc424181d6028403185b707a2127c3ea848d0936136c3908fa6811b03bc6f28d771af603ac05082191e2a00fc03180ab1c62009c7cb85b70faa001c84e886f0f621eec24c83e91f16037c2cb81691ea6424c7d382b10382085c12b80f1011a0292115c2191e2a3e5c0778de5077a267c0128029004e3a9471885970456459c1dc9071083e0fe2115cf970b3e03bc6f283df133e009c718822b04760284049886f213a01e406b80cf00be0904776422b814203bc6f2899f004e38c404980291d4a00947cb83df0b3e086478a81a501d608ac1e0882f10662ccc44787b921f63ce40308d7500460afc08390ad1dd908ae0778de5133e009c71880291d4a009410c8f15014203ac6bd8d770156017c2518eec8157024c2cb81a50046042408e811f038241c411b822b01560d1412d80ce9af3077c79c499f81de37947cb83df0cee1ebc75a859f21c6267a6bac0612055267e7cb859f01de37941ef86770f5e3ad41e0849f0cb60284776899f1e723c3487d82bf047633d60c280d580be03540ac499f843245a233bc0ef00ee379210ccf97014202e4075863b01de37946ba8d79005619dc7ba804d07be08640308f3900ee13062bf802b0f621ebc81f865b031206d487d834f04060daa10cc0ef1bca3e5c33b8f7507be00ac67a8e3109823ce44cf8218898303bc6f283df005607947a980070afe130267ac0a1220e03aa33bc0a101d6018c33b91071c6119de07585b70142018c3ea80ef1bca00ac33b899f8fda4274003467781d602842db80630faa03bc6f2802b04323ce433b87b5000f001c03b4677814203ac031902b057e095c2db83d1093e03bc6f285cf04fa39640688b331dda05f4024813884333e5c0778de50056062410c821d042e15fc0da80eb0142095c0d680b90c7635d46bc81c300961684100836b0fee196c84e886900ea172c06b865f072a09fa1b5c5a1009643ec87f828306d619da402c36b040619de3cc8805049112660318db287df06140ac42419062438a11ec23b1ca503062bf802b0b42011c3d887af207e196c0c481b521f643fc141834f047a0904051c8170ff60892050c0a31c623a040778de501423e5c8b18f8b01ba452c06040a18142028c71880ef1bca3a0402383e70182035c06e8f8b083e02d41178fa48183430c050ccf51e7203bc6f28e81008e1ebc32d80a11f2e168406090ff230e0fbc7a940a18f6a40dc0518e310142010474080eb0b5a162c8b18f8b229610b47ba83eb077212341e4849f09b61c4c8c240c1a13a21bc3d7865b014233d479c80ef1bca3a0402380eb0b420f9c87d90ff0b9a172c11d83ef0e261c8432f8f531f4e126487440a38142010467a8f391d0203bc6f280a31f2e168406090851f4e15f41f387210b8a448c2e640c199ea3ce40778de501463e5c2d08e8107a617143d7865b008e43fc1f780c11ea512662b690c487df33d479c80a1058a056c77640c182d20282051ce8101460fcc8ba8f8a814702840778de501823dd41ee858b1d020364047802700820edc20385c50f621eec05140c18b16028407585ad00820fac1dc8495018213e481c83c900ce12f2060c0a10b1601041f583b9093244fc07585ad013a35ec6bb8429210219dc1e4853d0cb2099c23d40a199ea3ce40778de51d02011c75280291f523d4c1f780d700e2030477680a10b5616847ba8f9700ce3cba098c1f51e2902861f781311d4a03bc6f280291d02) (ReplayFast.packedGroup 6 0xac0138cfb190a165c736405b818201fc02280ff01fa02346a880d700de20ac62e8c85005a431a022c0fd018202346a8804501ae20ac64280d918ba01740ff8d3f07b6357a022c0c1010202346a884c110563214047805b1a2a03040228c5d025a1ebc062823b048a394c6b6412d8182011403840ff8182017402d8d3f0256345427e83350676140c0b584bb1a5a0b8425182c51365016e07e80c100d2016c69f8c5d07be426207ec08d1aa203fc060867900d234fc1ce806519b6018465480fd18ba01140468d5102ee20ac642802701b21714047896d11761ec40ea879b025a26ba33cc0fd18ba03040468d511a2a19e465480f300c6017c4158d3f19b646cc64246799a2a03f462e8177018201140468d511066336c0338d3f0b5613044158679190920ce68a808d1aa203fc07e8c5d018201140468d5102ee20ac642802701b2171404787af1fca031207ec177018201140468d5109fa140c02b805b00ba016407e8ca91a2a34fc66d84bb0b56128c8718afb139220cc05d8e5ea18f059c65f509983d2357a060c0c11abe05e40bd90990046431c8708db31a7e0f6c46b50e19952069c68a833f066a35b412e82451191431e260900aa133426464284c10182357c01b8c5d201632a41f380d912ad42660468d5101f202344158d509fbf3f7c759482b807a107c82340c1811a35448b1808d1aa207fc62e903b1a7e01340bb8c8503d234542d584c1201632a4060867981b23f948dc44c1811a03fc6a840f781fe11da060c3dd03fe3172046c4c1195202342168d3e811b0234642803d01820fb402e90e1079903060468c85007a130465480f719f630f40b78c5d005603740239099203e34548638d2d105601d48a487b10f5e03046b6903f0cb6357c33c914d00f643346b8872b1aed431e62e83e3011a321401e9099203e345462e84c11952011c06e80f719f600ac61e816f00ea03040fe8d5ea13334fc260842d1951407e0bc817b034e01a4011484987d619d2260c4c1011a321407481771092328e12b80d0909334fc2158d6c8983023464280e9038e05ec0bb806304be032a0e3c17b007a02ba07bc08d190a00ec0bd822f01ee02ba046c4c1011a07d46af408d838e13040468ca90876141c27a809d085205e40bd85c31e2e21842aec06307f113060e38c5d004e037c0468c3d02de33ec2ae8d5f07ca15fc4248d15009645dc260807490930234654817b02ee018412788488abb15740f48d148abb15740e3882b87c631722aec1c718ba012c01380df011a32a403a87af0cb63ad42ae80f112ad15760bb83eb1a7e16ac786910d0782073415f8cdb093e08ec06a41c7811a32a40bd817700ae20aa046c43b0a0e13d404e8429011a31742168d3f00ba00dc8d683ed0ad20eda046c1c71a5a0234013817907c6077c0f485c519f6357c3d8857f207e06d48a68e71052635c465f8041093604a20e3c1e5011b0f8c2e28edd011e036c0238d15085e35b480f8cdb0346009c2e287b10f5e4274062886f085a34fc04690ff213215746af879b020632fc21d850709ea0274214858b008244fa046c23b004e0afc16281c7059e34b404681fd1abe07c467d8ca30afe197c2e68713218d407e68a804707c617143d7842d1a7e46f432d90ff057e407a8dec5a10b52357c6bb91bb87d63be280fc04702f205dc2168d3f00ce056425b80ef00f6407a8dcd1450b89407e0b18d2c8f7f0f4c03940c583461efc32d81cd039203142ae812d0019328e1f285a1203d31fe29d8180988f15ec2e547ff8ffe208a621cc471886036406d8c549887310c06e8c7e988f311c63580df194546de0bb819e9fb73efc7ed51b5817e2b5a8d9c0272363128c084519f8b1e00dc1fa919ea35f0c340a5870105c9434e2fb90d2a35b05e40bd8037004546ae35d86a4a353052c0b6518b807e462a31bc5710c6d001e0138006a34f01341e051a58b1e467a8d1c2d70e1146862ce871b0b9941d60bc817b20e9467e20e83b6a33b013403b50e182f205ec870519b8ad618da2b0c7a50ac146662508108a32f037c0395195809201c28acd1590fd944160249104a3270d9c1c448538a420d6c42950438942410c2d35191824e0c440b6462189a2134c4e646178c2e18842bb4f758a223dd28c7c5410e02055425e518d8ea617f4284518b856245ea8c4c61f0c2a15da36ac6c30daa15da7e9c203017e0dcc3258fd290bb0dbc42e518789fe13e425e51858bf210128bdc595038145e60e882e6a2eb45d45cf82f3171545d617a82ef178945c622090a0a2d3192c12451679f621dda7e7c64b1f9e1dea8b2c511109d222e101888a82231224088514b86ae40628a0c4ef0979446e1ba853b0ef1379622b8de4901709244058436a2331a7c24550f584921f8440450e98c821dd2862c80304912176296885c90b7145c42d50c387fa103a85ac77f215f1b2c3b550a186d218fc842c5371bc941b60ec9078a0bf0da4758c5331d61415e1b48776a097192c7424ed18a6e3b4281ec3510d621d62718c35d1c6140ae29c83751da1401e0db82b29f5319043bc4fa7850e0ada791c6c91e453e9627c84289f2f163c1dc4f8b8f8e1d627bac3871ea73f9c3ad4f398c7e3792797c4ff08513c8e1ae877f0a3a1daa448c8910eed203e093849c8fbb203c3ee4e318a3a38c278ac593076d3bb624281109c63)))) (q (q (q (ReplayFast.packedGroup 6 0xda46d6877d0716207c7df8fb921d20a1c33b91ca9fc711f43e0c7c115652b661a58a1a8f83477c519447d84be046c23e8c85062a1b2c8618e8d15660da40db8ea505724714198828714ba2ab4546845b0f82181485047c1955a3a34546845b14660d6c06b876f1fc613b404e9049200e1f0407091b315b1401e7df8fb922ee267c50080b715453216312877d15f511f6188825f036e2acc139811b06b61e5c4d99007042e0a4c23e82871d4a4824302861b11ce28cc5568a8d0daa116c0eb8c85187a14ec50052098f2e035c80c84ed033e050c61e837d031e0754828447da3a2035c5568efd02ce056c6e28ec9009200ac0d787ed213a01dc1e9846108fa3d22903c81f1f7243a65578a5d0dd614dc3bb500782360d6c8748287200d43a612f8ab304e629748e88369063a207c7dc8a33155e2ab437590e8a40b385c3468e10a4071b44900c127057147fe2da8710a07b0d6481e82b2a3fb03646e251fb8bce0fe260bc45b182d47e687d80bd1fd947de27f84baa3eb14d47e151f383720ae208dc11b156147c609182b2a3c3345450d4dad8c461db254cc5371b59046e188811a84830d9c87d411b84820d3408bd1e51565000e08d8003022d09068f0834d15660da454c828704820e2a8f7cd5123d73eec0bf424186f6207c7df8fb923d6280429d8d51048205fa8f5c81f1f7219da54ccab306d20d341c5881f10423ee444c8a990a6e47aa8f6c37f016d47ae1b4834d0716207c7dc8a5d0eee223c3728aaf0bd21d0a09dc127051204ea67dc36919f547a6143819f0cef0dec0a182e50a6e19da8f3c4ed1f49478655991e1069a47967da8aac95331a9c54c8759155e13844478a5ca3c71d4c1068344837f0d640df86cf056947868f08a32a2ef14ec8bb51e184e62acc8efcf2d14351ea63d480e299f7225c450882799f6209a8eec34d21a1393e2f387428283050472751db8c16080c1114fed9fda1f7a09dc13b1dd947667e0817ea3af0dc40c051d582f20a247f440c78192031a861c1bd02460ae224cc85b0932430a8e9c0bb06e243828e8caaf05e629728e7c6850471473636c82b6a39743ec50050d19f7e43428e4c28703a230f28e3cfc10301430e28b860f2185435619c832b067e43528e2c33906560ad2063c0c70045470e2f68746a3830a2c35251bf8bda1d0a54cc6a70da21d6428a8a98a37b1d6c8dcd0c711413a067408822a367056c0c750f59caa0dc487a51a5801e00dc1e883f88f531ea4412421587fe100410a519d841e09720e3c4f50a0e071c21450d59fe643541a2519585160d128bbc0bb030145be81e82baa28f21d43f44ad9817e02f456c513f8416033a2aed0510aba015c8285127807a0eea886c69f0aed43ee05e85390301430e04f8443218540863079020a1ef08348a950ef86c61f1a870c5350301431e3d5838aa16f0df41a250ab825e426629a817ea0870a1c0a182e4a07b0ce411c46ff8df61bfc2bb5021813e0892401c2491006207a328c28721dd193e32786510aed078e1b881e29caf0dcc72b4fe587ca45da7e9c043015d17c63a685f093bf148c4ef41198062046207cc68501f1311e2d08c469eeb0d347ba4fa987ba467279cc3731f51171e2cd85c68f3715f43cd46798b0a19e2424c58b10913cb629b8fd29e1300a48ca47c98a761f22752c3591d4939b61f390f682e7012c8b7410582e604126a8c53b1aa1267e1b7899e95f70d6c57d40c181f603022e7c0550b9d397e28a903c895316dc8a3405380a612a26bcc71b1e5920ce2c9883299ab01a466a4d7780863c224efc74f083a104c4ef90189ae340ac129838e9adb143c22b85469abf14b42258f389aa30dd43bb4d3f83a241e24cfc533133d34b628d846d0aa534561a5838499f714ec7df8fb902fe0b243bb4cdb8b7612ac1e74cbf8da21272654c2530eed32161b48e5689d70ff428984ea98bb13b427b880f8da2203a61ec14306fa0b8257dc6cb0ed127261a68d78936718b43b6470f8e1e3572192c36304060e1419282c1048d108e20b84230a11039e07390aa92db00ac2bf88948233124414f81189177012c87d4833808242da2e3c57b0b8d20ae2fb87d78b6e194a3cdc59d0e2a173233cc29f036919c600783cc8caf1f5c0e645c58cae0732260c2c5039d1086364876a85ab017c0ac42a982c212f211ac0e7208105be33885ad205d04b61f491a481fb0fa407e40ffa0421d6a07ec41d10c103e63ae80c5872e1e42060c235084202d2046c65304b901fe0bc817b0ae6008a032c4d31409016e38f9042808b02346a88045190a03e44154045811a354402283f518ba016c67d817b02f23c5c01383e91a7e01341f98d5f0b3e0f4c0bb80770f5e196c75a90e319b6017c0328ca91a2a03640e680c30982252a037c49b05a9016e0468d51008a0fd462e802700b632fc020808d1aa201141fa8c5d004e0fcc6af857f07d234fc0378d710e422252037c05b197e02346a8804507ea31741f98d5f0afe0fa469f8179093604a41548d2d0e4e225202dc08d1aa201141fa8c5d07e6357c2bf83e91a7e01342cf83d3187a05bc89688950f5e1c84393871b1d6a35c46968d77234e438c24f880d21823452022c0c101fa0114654806300ae016a02cc585053e449a022c0fd0182011466d805900ce016e62e83dd1a7d0116060800f011a3544022805b18ba) (ReplayFast.packedGroup 6 0x2d845ba91b316dd475e05d91d6a58f005c00780aea58b16fc2bb52c3807a0eda893c427224d4b061098602a57f14b440a52bd89fe13c424e52bb86b61dba943d287115532a66548546a57314b482b52b786620c9c15a52b58a5a0da440a522986d217c2824d22920914ace2888964a56314445424a7988b2117c53c4121890a0482957c50f12b142de0bb90b6a55b00f41dc4bdf8a1e14345ef52ab869a4852897d22920c907b6244912e826707b409952a99456135451b4c03829647925ffc45f08b22ffc2698c02a54321841d9879f0b260ae24e6d2a1139922462c583b885a7224416952a79f824882952c34b143d4a8e1b492829867143c2868a8894b71bac52d4c27986613342698c26986730cc2628c2ea38b0d6c36a876e85130a248e246378ace18da8e2c33d05164712879c1a521e54a8622889d4a53f0edc00a8576a0ef132c266907682430a24090512f851244ba8cdc56323354a762668a72a53714442878a928197004400780caa53314442868a9ea52f163c1d951278b1e449a94ac34b069a2882949c09f13f54a4616280a0a38f0d9c8e3528f830a05b2946c5930db13f960248fe4a517051425d406180be01848f252898a22143c584490386960d344814be78a22143c5f35287906e151a310c62113ba13544e352858ada158c36c51e1834a06ac8f05283869a46e423e51e18aea15a48f0528193920d343e3527f8a5e0d9c93ec5470fb206025eccbd917da13445ed527b8b4a423a93cc3651c8a4884566527788be11645bb4bd989aa134c5ec52759602134c5835273856e1a648e6d21d239926161a5834d13093dd63078f74a4e3006400781289fb30da47ec8eb0a41314849044edd89120db25dac34d1f852eb645d8edd1cd916562ca86da96372eb458d8bb4975b1aac5d6526f9cfe1c9c73342d5a36215da00ec01d05a949b671980d91d0547468e88e66a1cb0044872526b8022003c066401d803a0064065510da21a1422350c5930dc10db6350829085a30db4168525d8a6e02fc92e52598da245528bbc37322ed3f467e89258a4d315048594bad8d522eb2933c357084149961a4838aa4c70d343ad4eb98b763ae292ec64b24b1485e1858d3ea3d70dec0e883750a7634fc8f582e289cf139c3ad42478fb61f7c3cc88070502485c12349b386ba26ca92ac35d068946c600f801b019530ae83e849c96371ab461546a38d4612241484a01805246c209ac31b0e89045e09a825f022d04e61a49254826b49745598a33163628048bb87e111562a62002c139000a04d2930c6c91d194976559925d022e09cc08d8a49155a497e1a48fb4a4bb064c537525b8e021d12210c521084149661fe8443086d495e2d090fea4ab0da4929c2f5071149363118766822f045c50d524b9f7e3ee463f911b01724932920c08b02d91f067df9240822f492c08b87c0a47b0bbc91e411794de046c524834f04d2045a928c3dd0b56226a923c523248d493e3648740a49b18ec12e524b84ca1f02924c6990e11491e31386c70ecd437e291876d0ed6186431390dea48b16c42bb52438d921d1a904c6c90ecd439600780ce9c0b0df49044039807238148725241903e345291fcfb5156548f61b18d14806b00d40b6523b8a82051424086e5097942ae1b690aaa473158c36d521986de3b423eec5af0e210b46097853505a21f740bf4e618b121b6a708c01f002a02c235cd219103d1ad635c85570d6937067088dc101b2398291bc3691da1088e1a58222a46b0d8c375853722ce0c728e4c311239100fe15b803f056947c60dc91f0a46714ec1ba817ea00f0d6c36b85210edd31fe1ba8c7e8237401c08d519d8b6a4674011500784ca401a918c3c307f148be1b18384911f0da429b83891f62223a916c34d1f69436605e87c8a083015c82045918b2218c2842c75321b1054e31f844f210905360a9814d004548ae1b690faa32b1d448ca5229807200ec15c505d8a3e4172913c69920061b62912c4890a11488e7d8922186960e2a90fc1a503560ad290ec2b30b2a0ada0c3c187217142de14390b6a1eb080c87a4fcf8a6e3f3a10ac2150689038e03580e2a437148c311876ea4333ee46a85007a00e046a90bc1c305c5482e905875aa3e7048c8f95007956628cc1b990071436080c0c98a0122ee1f7c4039168a42b0da41c552138a82063a908c5e70e8d483e2f48746a41b17a4347516986e602fc8b4520b89c21de2904c54102aa063a903c5bb0e1143d632190f496370dc41b98b1a9b37037c6cd40e1888602fc07052058cb217026bdc5371af547f60a3906ca3df16e432a51eb8dca04ac8f74e518dd21f22720ce51059239028e0c4870df21afc8e051e986ea14ec8f5911aa3cb0a1c170424b86e6092a8f0c6d90569477e6568c6701b2323a8e8d1fd1c2d472e2d78708a38b122c28451b38a6a0dd44cf812f23d53f361b88fe88ef70a8c1a2424b8c9614dc1258fcd0ef543a62f68200a00f09bc08dca6f0706046a7f4c64122ee3eec88d4fe383ae0b8a794c37f1fd1092e32580bf049519de79486b688fb0d343ac411b88fa2acc08d82ed06020c541b4920723c1046e559847d02362b648f2411b81ae11f45598fe315b20da41c5881f1f7247a4559811b08fa3f8c33b8a8d1436027c06b80b5200e4744365877d15f61a0c3a350078886481233bcad906b6)) (q (ReplayFast.packedGroup 6 0x29c09685e30b5e1c4c6dc81a522fa218424680cb053a36a4048c3c90df212c4048857681970b1417c88110196196c2ac40d59f220f8c88b8dea811f04b4397800b07a63be405382c50bc61c4c14d8585011e0ee424682f90197204c40888830cb64c0a053cee307c6445c6d840a586760cd4170409187fe4202047c0250141007600583d3025a178c399872b0b5e1cbc19787510ea636246ae857707c60f540d281a7243e31a46a58d071a4203ac77c829b0e0233ac1628910801717a41e985e30b5e1cbc8b1800b2286023c00e8337065e1d441a08753195e194c2bb929f1b0606940d3841d0472341c690825d1afa088412288fe803b023c00583d31df204b4395872f0e2600746c38ce7229e347c04881ff18cd02461628027014207d4682401d87a6002c00e800b07a616bc338408f8016458c397808f229e383a047d1630e5e04b41e9800b1df2380c647872b1c72324438982c5003a009402180a11c19007600685e30e5616bc1dc83b70836104c8409106801b12c4253400b83fe1cbc395812d22c634dc00580a7004e00340c687f2801b002c3979163014e1c4c39585e3025a17a40f480a50096007400682bf1e1a43fc0e485a5047619647bc401d804e02940258d3707a60ee48be8041105e035414d8585229a1fac3f68887213a01c406b80d9003a08ec0e6855b219d00761ee87bb1ce60614065400d80161cbc8b180a70e261cac2f1812d0bd207a4052808f083634dc246801d0226009c02581a303ea20bc14d8585229a02843f287eb05820b0c1628d0b110e0bf435a86b70e960d342af86950716207c082800d02ea024440b401d891a009c397872b1a6e04b43898fcb01aa0a7400e85550ab61adc44487a502310076013804b227a073411d83dd1dae12d403880d9003a39ca25ac0270f62063681f8119a29a07d441740d587ba3a62053c3dd1c39023e69b83d3076e2184012882f229a1fb484e808e814b0f74793408f804a012c03880d708ed002e397872b1a6e1c4c2f1812d0bd207a48b183d31b2e36fc6e781f5105e0a6c2c2802f1b8a06d415f82c50fca1fa43f58db10cb61ef43e78d0b110e173c17e80f7005e101c20e8de70442002c04780a6801710746f382210826101c11d8c6718d210ec6d1800b1b5201041dc9081096a063406a400b805e124408c86b5001639143d480a481e74a3c06a401d81e6061400e4dc59cde3c3269bcdeb07ba3df267accf507ba0f8c7b54cf59bb60f546e7482f9b720f74781480585320a6c75347bb9efa3c9c9488ed689b70ffc214412d89b60f4c399872b0e5e3d742f1812d0082010c01e80371d2a3bf46e2867907ba1fb47a0909d1df234dc7848ec8825b07fc6e283e307ba3d247a0916d025a450c70b8d371eaa399c013804700e21ec481f81b32375136e399872f09b63714982872f0e66136c6e291171e82178c3958f5d07ee33d438981ef1e3616ac82c44db8e5e1ccc4028ec90f763d04251872b1eba178c38981e91e363cac417903709b617b467a47bb8e5e1ccc2d783eb0f7634dc8b18f4901ba0af47334d3780d6385c8e880df22863d223ddc72f0e6601ac4028ec92192457420380490bc634dc7a4916d025a450c70b8f551cce009c04780730f621eec0528221237707d477e4d378e5e16bc39587330bc620141f5806b2192457421d91bb077234dc69c930908324c2c84053098bc60fac397872b0e6601ac40290c9077216bc8ae91bb092a147c69b8d392612108c985c4b107914c262f185af0852129c81c83ff0df23eda8ddc06b21920ee428f91079f960f2267ac48d09220ee40208e94900b1ccc397880523763d02402c72f0e6607a478d87330e5e20143d887af207e196c75a8cf51c2e458c7a4842d0856399c7ac90d380be441a67ac72f0e663cac24f8f0d0b9e0afc11d8cf51cce10c47ac90d303ea3d540d98efca32f009c8cb5307805601d2402c04d225a056c74a4297869e0a5c21588049e5716ac795530582c23b22981c6b70ab644f27a2c0d31e8a3a4614f8e90a2cf0da4299916725554a1e296928720ad4c06297854704a6354297fc53d1cb14bf627b8552a5f74bec4e5845113a54bee22f845918014be61b78ca98a5a32a24e2c45d08c6271297bc7870ed54bd628c8fcaa2df0d640db916ea5e70c643c59210a5e314b41a683690a8e215442b885f1f7222643d590570eb20e2437286a705da1d0a8aac287060245527a9c34d0c163d4c910487f8d964aea335c44b0c7e0e3c335887f10b14bbe31192e4a5d33ee476852e7899a2572959c3570f0a36b2957c50d12b64acc95792e912c24b9c4b186c91d1a2534933895506963ed44b352678f02499a976c4d512ad4bae2a28796a5d314344ad92b3255e188c972896325cf14344ad92af09aa4b82972c77d24114b8e22292e18746255a96fc34905ea3f6296ec61922a54b6e1ba8eb0a4a70d2492952d99f7240ac4b352d78f560c7296ac31b238503e639b80f89f5300ac7d451f3862247ca54cc373153119e601886788953019c254480d8056034a404c03110190c96404832483070dd40c150f180be43c207fc51101fd2da61b4836506c62da2969c2b525a3458415952cf86a61d62966c14b221d33ee67d885aa4070c5490152cb80ca27f20f6c11d03d94ab62c592aca59314b4297852916312dbe2c983ba96c3) (ReplayFast.packedGroup 6 0x13ec27981a51d72040411880f51aee1a14149855f1a42224c6c541019a2e1eec07740fd80a601ec00280fd0aaa16dc27d8597034a13cc3a9850506863ae4033857b0b3204c438e80b30b9221bc1f3909d000e01e463a916d1a2203740808c9a826315ec2aa85991a3a360402583e70ab642fc124886f048a4274655800700f204c464640fd8af6014c03d85550b3234340598d470b6a350c07e886910de196c84e817319420f9c003807918fa04c606b822f01263f4a07ec3e7188d02ce38e90a71f8d01ee2aa865f01ea01ec6868d41009615ec3308d430b6a02cc6a3407b8aaa165c3a98505068613ec27981a51d7216dc03d8d810cc203ba03dc5550b6e01ec6b78d190af6012c059c3e70ec901ee2cb86610cca03f46a98fc722da1fdc643909d004e0f9c4314053800a07cc6288d090aaa01ec69185b10b6e34ac69880530aaa16dc69885b11a56019c02181a5026221a4437865b213a05cc64f83e71cda32dc0838023012602ca098c5550b6234ac1f3823c80f701ec0fa8d2a80f715542cc81f318a23424025800507be01ec0988d29047a21a4437865b213a0734216823b193e017c873919718f108f66238d2f01ea1a1469c413187be1d4c3a78131188e34bc11886870b2104c61ef804b10d221bc32d909d039a08ec7298d310862327c02f90e70167001c63c407b8b32197c07a8d2f0cc2199c6988d290b6a34d438d90bf10d2196c11e81cc80e32dfc31f8b7c80a7197c33080f51a5d00160028d09199e014c69a81f318a207d469580710b421d4c282834309f613cc0d285971d72348c12184fb034a13cc3a985050686165c75c8d2303e631440fa8d2b00e216843a8874f10f234cc03d81b7046216546978713217d01ee27d81a509e61d4c28283430b2e3ae4691918b140232da038c3df0262348a029c1f3000a3144684804b199e07d469590a90fee196c84e886900a60f9c3cd8d33231644b465b405383ea001469581f318a209cc1188d2f07ce15ec6848ccf2152196c43486e50b4216942e586b50cc234c2002c1f50166155c0298cd903ea344c7e387f7213a1fd459982c70dca15540028d7705261c7c449400583ea344c0258273045e097c1388c83004e001c03883d301b2329c90280d100c605f41e5849f0009014e059855700a601ec07a86951a2e15ec33083e70f391a5603d871d0b3a155c7e387f70cb6427443487a511260a4c07a8d77045e321c1f3800680f71c742ce85570cbe09cc03d85d10b920f941ef857b01fa1ea46bb40fd9a22343407e8d1680f71c74434886d0cb6342c7e38ccd05921a52029c0b30aae01ec0298d190cf63482029c0530f77012c1f3889c8f530a4c449407b80a603d43d4857b00f6345a3d4c71d0b3a1724434865b0f3a3f1c3dd8d188f3b167438e85c90f3a012c3b2479d90de4274434879d199a0b2425290ac80a71c742ce865f01ea01ec68b8ccd1a3215ec3dd85cd10d23ad402987a88f770f7c3d4c6b51a1903d63a9874f01e901ee025807b0cb621a43fb909d0e3a1674449829307ce1d9403b8007217e15e401281c1046208bc64346b58ea61f5a2abc1f503e6316c6278c4b0aaa155c32b8c610b6e314c1ed88648aaf42a432d88690fea2134163871d0b4217242ab86f68caf1d4c3a7865f0cc2317c07ac2310b2102ce0fa81f3016603d40988c6481eb03d468e81318b76155207ac04b0aaa16642dd8d6719c6425c3fb865b213a21a41f380f4816715540f9813103ea16640598d13189e333468683df23020f7c003807718ea00a41178cb52316346c8498243a2fe21a2059c59903e604c40fa80b30b6a359c6328ce31a8e0f7c84b87f70cb6427443480f5800e01dc8498c8d00523614117918b198902ce2cc81f3026207d419e833705c2170412182c5189633646698cdf07be10c464a86b50e16195c437909d0856335c07a8043000e31c4049822f083e02ca35ac4fb0a0212ea121c4fb0a0212ec2cc90ff0cb621a43fa8d0b03ea1c2c38986b50486097c34a47a58af619842e446b58b3207cc69e86b52126352c3948d448d6b0f9c62942438e16166487f865b10d21fdc84e87f51a162ccc0fa81f30486195a34ac2f9052635da32bcc4b19b20f7c8498ceb0e523382121c24307a62232121c70b0e261d3c32b824318c2358c1ef90ad05f62f1c8b38bc88487091411f82431f9e128c5e7465789462d92309c2c7059e333a2d2cd09199e348c4328d348abf34e438e8d8a8ab71c6c3938d348ab3348c02a8d088aab1d4c3a881a50b2e15da25ad17d08ce41c2258c35725ed106e00b840485fb164c97a42a388ae182407f40ab854602aa161c5a10b990b0633185f30442184a124c5a10cad07e61b2838b063e09220e4c6410be1063623180bb020905d61b3852f1029046606190f482270d4c30580fe820b14bc288927c81ab02f4226927e814f0d6c28e90b481230bcc917408f820600c408a87cb0f46196c3f685590369007614d80ca80171cbc005801d011e0f540488cf503de3c9a048d11707c6453c6df408f9e6607bc8a78cf4803b002c397801d03fe33d200ec00b0e561cbc06a808f003a356c68283e303f2319a00ec72f0e56002c00e80d5011e0f4c77c80a7025a178c2d78713020a0f8c06981a522fa218424680cb053a024474f4105803a445c397872b0016035404783d31df2))) (q (q (ReplayFast.packedGroup 6 0x1fdc16f81e91ad50b7e1de87f7000a341c65d8c690ea213ec19b833d0a020b7c172896d0e26229216fc0051a0e32ec63487f705be157c4b647f7857e00146838cbb18d20cdc19e8d2105c60b8477c8d4b1e1a1fdc84e8fa899af1d448e54cd38b6a1d447fe8711093e0f041ed800b1ad532ee69c80051a0e32ec66b81e71a4207fc6b585a101021c9c1ed8d4b1b66467c6c18d7d19a61e9266bcd0519ae07fc6b54cd799ae34e269bc5630e0d32ee69c8cbb03fe35ac66b8d0583ce348266bc0051a0e15fc2d087270b9a334e4358869207e196c7389097198e05746754cc18b5e03d265dcd5d03fe0f846b5438d889a0e32655ce451f8245da64cc4631029324619c832b0565323654c8fbb1ca9322e180913a99130da49104c878dd2415a63ec77d1b5931e63808bc698eb0a0c1694c718a5a3ce2637c46303930dcc0e44c038a5a21ca5edc78115f52f563c585e70e892f4e1b9864b017e35ea5e8cff910b51c8e1b392208e332f443918fa10e323d42391c7150e463d7a5e8cf5d1f561c747cf4bcf86b642ba5e3c30b22f1271697d845713892ede41a885896cb0d941c54a0186ba406247fc43f0a8d22767df90aa913736ac42b488d86fa410a444c78510a5221e7f3919285e31aa444142d185060bc437682d091070d347c547c786a21f1c72f487388b2151a433c0c31d09060e1fe84430305219629e84b8905f1b843a348138a7a12ea408c51d0fd314f42a946b3805645342c2829b0fd6221c35947e58602300a0c6c37103191f5e05e8c7e8f9f150494547cd8ac615ac3194075808e03741f280748f97012468747bd8afe172a3ddc6d722a91ed61a9860b0a221d6a3d4cf1509391e7639180a08963147425847658b7642c235ac6fd09711a562518cea8caf34e43938d6a820f1c8c08343ed87da420a308c4bb0e151706331910a87331a341cc45a58e4234ca2cac2570cb116461cd879080b71284808805a8aaf19f41f745558ea216f48d1446b8de243aa1ccc74f073215443ca43ef8ea609448f743df87361e521a1c6430c96303217bc2f718a60f8c69d42f787ba0f5462b42439d9e315c1ef8d3a845f0f841ea8d3c84571d4c2db867d0ca504263a987512589041e3938d3281f71444978400583be0012079c75100f316f416f8710800b07c4002405f8ea2481a029c3e118ad001e03180ce800b0014029807901f607d468980070e26017c6b380430212041c0798cbc8213359c7e387f7213a14142798273046209bc1178c83004e04248be886108521d0c3a2855110e104261e98862820f462c3a140f390ce224c6b2829322f5017e2aa85b51ac613ec2cb81a509e61d4c28283431d7234f437e86ff03e603cc2188ca700be041c1f740f38862329c65e802924a208ec0794007800e155207ac7510e0e1c2424f82bf01f9001e07d807903ea344c02580050b3203d42dd85b51a7a358c084870b057e43fc3fb909d0456320c1ee80068457358c69e822b0862329a115c03b034a017c04980e90046053464c4109893e04242188025004e329c641822f22b503d603c81f51a2603ec0298337067a0b8c6b382c71f8e1fd468580f504d235ac33d8d630e3e2f5c3258b6681eb1d443a780f51ac208ac38c8d6b1aca1e4417b859484571d3c5e88bd50c162ce46b5826f0f2105ce8ba8bbd171e0bc45ed41319f8e1fdc080d09d10c503f68148f2a81f701e40f981f518b501ee3a98751248901e6029872700a601ec07e817301f60f7c0988079004e08ac2bd857d1ae60404431422b804e22520b9c0fb093608aa03cc0790aaa1d3c2bd857d191635cc1178427233501e602985c300f603f407d813107be01341de85550b3200143a78765039e0b0c15f886b10d221b443788730cb63ad481b909d039a0f0403c823b017e127c06b846b0b6a1c2c3a38173042e09cc0db823104de08bc3ca8c8b190e32242a286610be6192c26f86110d622eda0b9c2c310da342c6bb8243052605ca235c5c1191a434c65542439aee0ef42e181f30d1a0fe411ec12722f904c61ef85550262009c63a822f1aee462c68d887910d221bc75a909d1e1601e468e80d70b6a3464218842b1936344420f912e826304c444a82310afa462c68d40fb87be013407d8cb50e4e00a489681310203427407a886f0cbe174207dc72707be01342aa859901f6040444a8077113615ec84e823b10de174432f86430cb208f2080c3df005232ec8448cc50b6a10ac66040fb87be15542cc8043048600a408080fb045e107c8449065198a324c2da84311981090e1ef804d112a01dc44d857b213a21bc2e886430476197c729823d81ea35ba115c3df009a0ef42aa85990b2e010c2e181f30ea21d3c1dd917d0db21b841fc84690e260a4c0db82b1083e10742358101026201dc44d87b50476342c0b9c7cd04fd04c668b857b11290406013802918dd03f603d81f300a60014627805503e615542cc83db0e4e422463285b518c2195c21885d1189221a432d8eb51e1a073411583c080df010c037407b8aaa16642cb81f300a61d4c282834309f60cdc279833d034a01ec6278c531d7216dc1718c6518c21c74163865718d203f407a8bd318be1e94434865b0c96072a07ec5550b3207cc13986851aee317c14987a522e621b203dc0fd00f6350407a86851a9501ee07e805300f6165c3a985050686) (ReplayFast.packedGroup 6 0xbc06280090b421d3c03a886b0147172c05182c280eb072c07480f100aa07940fe80fd00a600bc06280090b42068c81f807521d5072e02a81e503fa03f402980f1005e031400482cd0b420bb43a7893f127a1bac1cb85cd125621a41a683870cb6207c45d81c59f722a62074c05503ca07f407e805301e200bc062800905960b342d082ed0e921d3c34986e70de217346078c1110d21cdc18b865b188235fc5ee88bb047e0d3475b838680eb01540f281fd01fa014c078802f018a002416582cd05da1d243a7807518220e5c5ee834d070e207c410889901d22d2412f827316fe3034103863d187e205a074c2050c0e139c40b40758b4200143a486eb0b9a21a4437865b213a22ec32382071aae33fc61f802b036a062403a834f06d5002615f800519da344468c81a10afe19940e2859b0f7a0024026886b1a1a0b7c68e80e921d617cc68b86850c8a3032074c6930dce1bc468d8737181d031601780f100a601540fe81e501fa00143a780c519fe34641cb857f0b42012c0e790ff0e26196c3c888690cbe1ef2062c02f01e2014c02a80050e9e166c0e5804b01d243fc062865b01a6340c43483970cca1cc462387910d0a33f20e5c0f1005e014c0f28d11038a01240b18ccc838b0014676802b0b36199484f87bc81d3166c002804b21fe196c434879b018a034c680866501f2311c67e40c58b3643fc32d88690e9e15fc3de81cf0147197c38980c4805f05ac078805300aa07f40f280fd05da00143a48c57189e31846268c39072e068c2d086650afe1ef4215886b10d2314c81f865b10ee090c6248063005e027404980e9049200240008051036a0624625834f1df2319405181cb047e071411d906902aa0f3c2b7803d21e107163a48bc9177a1dc4323838721d6207c34b881681470d3c00481a3038a0b3414180a308d61932051c5f50be6028a124c005189a16843de886b207e00bc074806310d2196c2bf824921fe08ec15f82df20d23194854818518950b7e398805e805f001462687530e9e311401781b30312317c10b86850b1e18c2121c245009e0922078c1fd048601541cb874f01e20b6618d879081e307f46a7805503ca03f46b1800519f2344c029802b2292329c078850509e61a146b0827305b2320c21480df081208844be42d9807a41fa029c1fd00a503f63a783970cf61e4438987370e6205ac2ca80fc85af00142bf857d1a0103f616c82f70cb208ec07e82d718a6315c2168c4885b300143a985b70caa08ec02980fd05ae31946268c49189e16742bf804f0b890b5e16b857f00560b7c43482d90cb622ec68842df858617342ce8d1c85b321a4437865b213a22ec03a8c9a85af00146768d011a0622ec76d879a81fb001467c8d4f1a26359c65385a9009e316c06e80fc80a7014c6a783e3048705ac62d405382d60f9c02941eb9ac610ac69e41cd8486353c62d83d91a7905966538ca507ae32820afc4f30a02421a080c3e11a2103f68a2930680e30d0c03840f58b5e1c1a02ac0551ad607f416f405580aa04046a58d8b09420f6c28084fb097229f202ac1011a960f6c16f815f0aaa348407a856300aa1c2c15f82d90d2a03f202ac1011a9601546c183db000a341c2cf82df09f6140424f84bb1e5605940e6802b18d1057e1ed859f000a341c2bf87130e5a17346c4886b10d240fc75a867921c6331c0af8cea80ab04046a583db0b3e0b7c3a884fb0a02015469085b905d6229416b81eb0e5a1c446348d89093e469c85d887885d71d443a981011a9601546908edf07b6170c27d85011b1612e4250871b180a164c39e405587b60014683857f00aa0bac6c591a12176169a175c055000a341c1ed859f0afe16d407a87130586073c43482bf1d6a334a0e6c0051a0e1d4c3a7882d106240fc43781890f7a085c32f86610c6235f2080c55f039a16fc2d88d6b05d604041f3816118d104062af81cd0b7e16c41758d210202195c63442eb9b1635ac38d8d2109f60cdc19e850119d612f417584a5059e2f343fc87f70e7907362af8d8b000a341c27d85010b6635ac2bf81cd234221a432d879d19d612f48548cd51a411e762af85b3039a0b7c32b8c69020207946904101800a341c6c58d6b0afe4684015810110dd195e0b282de839b157c6c585b31ad61c6c2ce82df07ce0f846348d5d00ba36cc8cf82bd1b0635f465787a503d621a4690865b048a013c0e645b38ea61d442c58fb70799157e16f82ed0abe35ac096830919ad157e2dd855f222a31a22afcef919d60b7c0028d07005601241f380770f5e196c2af87130aaa017c69082bf24ad157e77c8ceb000a341c01583e7009201dc84e886f0afe0b0c8168d2085bf0014683855f1ad60b7c32b8cbb18d216cc816896d1a9516ce2af8005197608022afc2df0cae34e40028d07197631a4197833d0f3a362c2d98d89056a1d0414d8b9f123a224c1ee855f1a4116ce3ce8d8b197631a40028d0700561d4c3a885891a0a15dc03d85b31a9646646904d058f3a362c65d8c691a720b7c32b80051a0e069c690889305321fde8b08cc68f3b0b7c69c80051a0e1d4c3a8832f067a16bc66b85e30e56002c2bb8d89056a0a6c48b46579a721c4c32b8cd70e3e362a16fccbb18d234146b587f7034e0b7c6a58109000a341c69c802b057e1e742c98d889a0b1fdc0d382df0abf352c2c5810885bf)) (q (ReplayFast.packedGroup 6 0x164c2bb85990b9a21b481b88691d6a21ac81f874f000a0cf4197916105661b84246850109f616f425c86a700ea023c2d384a10002302460384d70312074c28892cf16f2071444b408f9a460a6465c4075811e34d202ac02f0afe002401981070202069c0e185c3000a1d4c3a8832f09f60cf428082b500aa163c2bb85990b7a173425c874310d230146078b9f1d6a14cc0eb807521c62f14250836f18e90156002833d065e002415a802f0afe00cc08381010b8601546978d411ae6167c845829b10d621a45cf903f1d6a1d0c0da90e3000233741e0849f01e50156004802f0afe00cc083810100aa01d4078859f211621a44378eb5213a438c098815b199d04c614d8fa919c205746314055800a0cf41978009056a00bc2bf8033020e04042e18b9f0e861b9402a81b1166240fc139886b07de422c2e38d4280ab04045d1874f174201543058b9d0f121e2c5cd8b8f0a5a0da49119056820f1d4427d85010e2622942ad4101805e00cc1f383db205a079c6294033805e170c004800500660802074c52d112e227c7dc88370ef219942a3405f9ff23542029c1070b49013e35392a280670154029827304fa013c0b3803309e6141434686850852020c0af4033806641fa027c055001200bc029805f0cf61a34342865f000a013c6848ced1a2e346439385c710d640fc73880e8809f00140278cff19fa325c2bd8242809f16843de886b10d240fc32d804f193e39c484b8c9302ba3252027c5a10f7a21a432d857f009e090c87f8d311aae0b1c162842d1b02337c77c8d4280bf1a3401b827d04e61a1428284f300be059c0af907f0851017e19b84fb0d1a058413e827b04d2063c02f8789033d017e08085c309f60cdc19e850105c2016c2ad84bd00be420c3098165136e02fc5b340fd8f560bbc917405f87c2356202dc4fb0a02017c3084053805e002402a805302c2016a062c7510e9e41ea051c72920f9016e02d80a31a12333439380c501d3059c65a40c58e9e39c414c91290fd60e0c685879105f21ca407440a3867a016c0028751065e1d3c0518ccf02ce0acc65b85930db61ca484a8d348147028c062816719610316393874f1ce20a6489487eb0706342c3c882f90e520b1c67140a38e4e15fc27d874f0a020b14028909709821fcc3fa83db207e342c73882fb07061e4439484bd22c2420c65c405b800a0cbc19e92d1000a33b4677805b02c2332202dc5a1000a1d443a791610b2632cc36d908f0e521294681405382c20024017805500a6170c02e874f07361e443db874280a7002419b833d05c200bc2e180550ea213ec279874f0a0212ec1cd87910e861c442b18052805f016c0ff802e80eb351414d8d2280a700dc82d83b8805f016c02a8009005e00143a8832f0e9e0cf40f4805318c64b4407c4053989e00146268c510ea61d441978337067a1a9c392829b056a014c632872f0b5e24742c5857680a71b9416382e31222028c5c6402f80b6015400481e9005e014c0028ced19de0d0419b833d07c60f740698cf3228608ac2c5807500f6325c12e8cff05c6340c12282c7120d014e0028ced19de141427d84f30a02162c0298cf1211206846814053800a33b46778337067a01d403d82e31a060b1c491402f80b6015400481e9005600bc07e805300ea04c40628d3503963472062c02b00a601d409885b1000a0cf419782b5018a1c7c0d1829b112504c66998d1b0262361203ac337067a3be417080748347346c14d89170b1601ea062c02b0d1234cc684804b220216143a987510e9e40fc75982170b1603142bb8d2f1272182c49d405380561d2402981a3187634cc6948d231a1215642c285ab00ee1ec43d7903f0cb606d475985cf21fe10b414b41a38056068c6a28d0d039745343f38862834700ac0268fa90f621ebc81f8eb5229a169c68d8d8503431cbc66040fd80b60154344874f0e6a1642017c0550e9e00bc02d80550d121d3c2c886890b6243e43a9875109f613cc280872f0bc601ec7db801520a612f41dc815b093900be01782f681f31cd473040f1800a03c46778d01053a32ca078ccc305360a7c65b40c58b0e0312074c2c91a39031633f86308147176488f408f800a340c14c8cc480eb1cbc66b405b800a002402a80750402001467c8c5b005634ac3a987510e9e069c02d8cd9011e1f2c3d8903f005e45346a78d650b26042476f81ea811f316c02983e31a9d016e0d3800519f2316c0158d2b03420cbc19e805b1df204246b385790e3e023c1f18d4f0b26163c2ab82b51aca1d0c6b08d6305364534349891f0b4617cc2b0408f9ace34ac38f800519f20cbc19e8593056a35943a1829b173d016e0028cf918b600ac6958d3d009a023c03b87b1207e45346b281a7000a33e469587530ea20cbc3a7833d22c2164c1598cbd0aee1b6c37082990b7a1c4c246805b1acd023e3a7802f039901d60028cf9001234ac02a832f067a014c6a7816702c20acc65e8cd90532023c8168074811f336427d8501045e34f425d84a3173101d60478d1280a71d3c017c68d0aa20f7a004c0550732015400280f1001215fc2bd82d701f233f2004c02f00aa07940fe80fd00a603c4062800900960afc0028075014621a44378eb5213a03a46878d0281d3012c002873105be1c2c24f8f2b1a1e33ca051c5a10e9e028a03ac0f100aa07940fe80fd00a6) (ReplayFast.packedGroup 6 0xbbc3e3402191e6237c00182c9119e0d8c01082ed062a1f1c466402191be000c1c18021011a0244473402191e6237c28a80030592233c1b181ab034a0ad41ac88c50396239c3c480208397000c46f83830a8a02463ca8e4f09a2235a010cf5311d5000e16488cf11de008400186eb11ed0086164856f0aea1c22001c02101220b2446788ef05e623cc1b181a503960a4c15d848d024e0ae474986a70006413442382d10a22220a168c48d093e15bc00d88e709b21f5404742bb91de23cc2b4857511be1b64279402181220b2446788ef05e615bc00d80210aea238c38686ed0576056424788c085770b2446788ef05e602442b785750e1a238c3768f5f070605f41e78792839715a42ba86db119a0fbc7ad409191e623bc16488cf069a072c048882111320c4446683ef09ce0b420e5c16311e60b2417888e70a22135c28888ef119e06ac0d2836b0d4e1aa446f812705760d644628481119e0d8c09b81cb11b50dae1a6846b09cd0bc6479856f003614f417885150a2e237c46d836b1cb10bc616488cf11de0bcc479836309ae0bc4353888285e3081c17888de89af0b2446788ef11e60d34466884f08d722843d58090859323cc2b485750a2623bc16488e3029614c4460836708d61b6c46682f507de155447384d71106145446f816925e9135e479851311de14c446082c911c6052c23588cd0aaa239c0d381ab20f223dc4648cab09ad11ae0d381ab034a0c048f2832708d51556288834d05ea221c427453191e6144c0d381ab187a0654176830111ce23dc466851106d20fbc44142c98a2623bc16488c1032a133447342c9861214d424f88f30a260d3429882c88a2723cc0d3830d059a238c0d58c3d118214d41a685130a6304ac1b390d102fd144e0d382e70dca459c47b44fb919e0d8c47188f311be1454481853109f646e4289453186361324477451391e6231493192cf07be1a9c47585e90f121d1a27dc8cf11c6237c479856f0ad215d447786d90e1a0bcc37684f38d523d6a278c5850d26124414f86770cf1139e288847c89af066c45744c18a224a0a168c8cf119a239c47182d1079d123e0978ec681ff0d4c305845d01fd11ae159812723c1102e3bc86630a8d0fbe47986ab11dd0de61bc83571fe50f7e479860b11890efe28c84811f961cb425e408d833622bc0ce808d11a60efc1e743d785de0c721dfc367077e49921e7c19511810efe40f83999f7e43ea046c19b011a22dc490819d032a244c47e8397817a14e45da436b87460f321a1c30b237d0c5e28c855285f738c417582f9918a027c46d42f788ce154a046c1951182066c04688ae819b005400f80af13663842046c8cd0efe065404682f70336005400d801f019a0be471880af05d6236c14288c5013e37ba17cc77f032a0234171836705f226cc46287c121f50be60cd801b003e1dfc0ca80cd119a023417b82e3002a008417c812911b60d9c0b888df0a260a1429c90fb07fa32742478e3a85f315cc2b4842124120d7431942f7833622bc18682e306ce0d244678fdb24550bae28e8d2d08da188c7d242e3833a234a16fcead1d51023604688c08307022c874408d833a060c0cd88cd011a38c4469836704be0b7a16bcc6d053231ca046c19d05a6067417681a703560b840b0801b003e03342b9856f034e06a40d282010bd2023413f4183919a0b5c0ce819b11a61dfc1938421119a0bbc1718dad119e0dec47b88df115e232446d88e30a26060a171c36105a60dec16fc8eb11ee22bc7f488c885af0bb40d3819d059a0b4e46982ef119d0b360a5911285971b247e542c98ade069c2ba870705cd0b0e47e80bb12090a5e3cb9018850b02f44604283a38e0c72124c4f10c05091636b91308487111422589ca847f07448334237813e288a058c017001e02c2117c861240508ae143906c840f049c97a4205850e0c0415b41eb86ce43448eb41cf8a6211241df8438839b084496e41cb8c1e057a0d8c3fd088620d420541a39f8239520d0c7d703131f641c6418382e2060a0a7c489029e12f20b2c52f23ad057e1a691bc82bb0e8c5e141319f7e3952083c02b00963f7c87f4101822e22f2079ce8f092e1b82078c33d0e9e0cbc00282b30dc1023e29e81dc807700ec11b82ad22f501d601e9127077601762c9876e80ab0f342b58404806701743e9402f806e0ed2004c26504d21e52000c033205a040401981a7005e170c00480050ea614143a884fb09e61404083800119e2167c02a8075011e16f42bb90b10af203c484588691d6a438c8d38cc902ba3132047c5010a0a001427d84f319e201540d387530ea212e46028c090e86164c76f857719fe074c3258b7880eb00cc00085010a0a001427d84f319e20154004802f020e04042e1832f067a01d437284b9180a2e64968874280eb00cc00085010a0a001427d84f319e20154017859f073a00240838101034e070c3a98751065e1d3c19e8d030b7a22942bb90b10af2163c15a908b19fa24545d08ba3173221a429b84bb0e0204ac8308b8b04be0dbc59882d30c0e0a147ea4055800a127c25084a31a0603cc6644001801200bc01981070202069c00287530ea20cbc27d833d0a0215fc02a859322c215dc15985990b7a173425c886b207e00045d18b99036a075c0188b8b0dea3312000c02f0afe0024019810702021d443a981a700aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3428883890e3e1c946ba92b88c230dcc226864b0be1181e1b288148beb143c60145f386964ad22e7c4a509423b022e6ce8d0f29171e1988ff48817209441b881f1f720da4296851108160b222e2c87b10fa3ee444c920a802b182400a45b99da2113c7fd45b39d82128476345ab853e06d22d3c6930e2e1bda0dac677036916962d7872f0bdd157e2c685f905c5000e001855e8a27000c28945a380061d9203dc00300f5166600191c48b2b000c886459180063ae20a6c00302990506001814087df000c1f740c78006031a2c4c0030f4115f6001864e8aef000c37f4575800646b22b9c003204915be00191888ad3000c30b439b80061b521c9c00321610e4600186d285c7000c2bb40238006008a028c05121ad0b56291924c80b312440188058850b143c13cc3492569006e29e83d08007000c13c801a8353068c72241138c16044a00dc01b11a5069e225864301860b4493f41978c86219a00dc003032209c413382851192006c1c5881f1f7e395446041138896144475e401b86ca0d9c47d40158a2e057a001c0150006006a066c53d070d006e00d80cd04d6234a066c57d019a006c0d381a90226065c47582d5117222fc459839104c2492c45a88970f690b56066811305aa23aa0cbc193032d0b5600d825f04ca2404499852d003d040605e85390505033606681008037005400188d304de006a066c01500060b8a00dc8af003615d42b485730ade0b540cb839b07220e4c0668cad195e3fca0cbc0150006234a00dc1130036234c0cb88e68037006c2bec01511e5006e089857d003623dc462852d003e09ec475401b8b12044c00d458982260e6c469457d832622e22b0c22101a5044e00a8002819f14441c6401f88c6044a00dc9330ae615bc00d801f1212197406780bf2095005600a88ae8abf1e041ab90de8ab7148c3b745598efe4292088c28d0221155e2c2802b1f520a6c8c1455590ea221202cc10300b10b9637d828f05c914c62a981691f59144e29086c90efa4b9430f86150ed61cf419485d31e0e15da27dc74100161d1a279c5890b0e1d9a204c049213e4682160c4090b0606cc8a382c089b3281c72f89fc81e31d4407842eb8f060baa26bc52d190d123e0bb8f2888d714643f442cb8a420b2a0a7c541029d11561ad87ba85df0ccc1774109834e042221bc61d21ed0c96412832487df16f48ce433b893e41da144c33b05110f7e1799234879f0d4c810437986a6476a1b5c3731f9d0d1e18a925885f70c3492d42f9862247c2177c34121a90b5e14786a485a70bd414142d186ca138427184371016210418f90c6859b04c442a42c38e9e495215dc51724c50a161a588c4834b14ac40a40cd817e02f447d4015850a035c3a7801506ba03347f9826f236d03361c88361002a0d740d481a5059a0dfc1be82d105ae0aec06682390c0a23ac47b88c903c714b472b40cd859a0dfc1b0837d05ae0b4415d801506ba0a1406b809d05de033470885230c5a3a340f1887f0fa21cdc879806b011603943e2882305860c7416988cc819b035c06642ef850a035c3cb80cc85af09cc00a42d1850a24944a3811b123224bc1a482ef070a207c7dc82d0835702ec93f40af8692326200ac0d7002a007c05781aa85a32a6448541e38eda1dbc39a879683570a14473844d118a0be416880d7050a078c8db81ab0e9e0d2c16b837f1fe60d6c29588f706d23ed495a838b11d6143440f88df1f724bbc82b923b06d50be60f188d285af23dc4628f2d11910b460f182cc858724b4268892883c70994168839107361d3c1ab8ff303560e542b4801503c6059c0ff808b05f60b0c16b926707710b5e06b91b109fa140c4ef88ef24de036c6ad42c381ae46c40d28c7718d60b5c16141e381ae0b448d891de8357035c3a785730ad206ac0f1839b06ae0b441c88ff309ea452c319868704d646c462141e383c60b36142902683c7078c3a7817705f209a41bf82cd1fe60d1c46d850f11a64ad447b42f991b6231417c834b11a50be622c88d30a1e0f7c95f88f683c70a1447341ab82ce05ac035828505f60be40d580e503c6250422f808b1269078e22c8455011624da0d5c8db119a1f144118285118a06ac0f188e68357035c0d381ab033e234c61e923d119d078e16882651182232429781e285f706ac0d2911c850b0a141bc80d7019a09a40ca91b105f60f3c46480bb1bed0f7e1b48365121d0de63c18285832a0a121b5c8d311de233447192df11ed0a1646088eb11ee0a147de42d182ee1d3c1bc42cd88b2118c4a242c98a22057a11fc30d059902468a08552811b1a1c11c402185fe08fa001c02100060b2446788f3011a22bc048800b0bda235a048c091010e43ca048c2d111be0c5404888cc811b0dac4738003011a0c5447982c9119e008416888df0a2a0d8c1a681ab034a4a0c0af838b0d4e208415a889906b223141ef84fb10b623ac29e88db070f1e24696436b91e60b24467800300420b4446f851506c60d341c582f1904a20dc1c642d18dca0d8c1a681a52406023446688e705de0e1c40f8fb9257223da15dc46311d5008600182c9119e23cc1c181a50042480c04682bb0d4e0c6c3a087430d121e5215dc08d11ce144446681cb85de013e1a690ef0eb1008647b802111e6237c28a804e804323cc46f80030592233c0108091119a0c543a0409186c6) (ReplayFast.packedGroup 6 0x20fc3e848a180aa14220b9d1d102e6117c43bcddb1cfa03647144869a31a10da433c3af0741218e8189044908f473c3ca483f8c52186c1d0483b80e248a2352c4870d4920e660a84d3184520d60a58c8a84c3052413046df8c521b7a418c28d0585203e1de84be900310142b8856b0e111fe61a692b48f832bcc2698af68f0b14342878b008de3120428f880e84eb1ac43548ae684c304fc01141ab80c6008a01dc03b04ea00e201dc03904c213a42a2840d12ba21d44d9803b08f206aa274c1930071103643a803912ba1e145528aab03263f744ff41ab92ba218c0688e7c807720fc3fc8c30807306ac43a84e90de2103401c8e310f0636b41ad895d14da20c450c88770f8220d201cc7831b5a0d6c28e86230ece11b4718924725de1aec175803b007200f41dc85e70d1e15f418d808b0402219c0b646f1881a257443a81ab09d238c4423883b1062200441c88690de22c0a434ce31108e20644ff483b97c22bd440c8bf690732d2c40c8ac69003306c58c8b57013e110c8fc44e9954a29b44ae840d106220ec31f8aaa881f02f429c87d70c7e3f42206c195035706ac55141cd976e10320d5c869081e06ac536895d155620e443a81cd154e134c54b84d5074629f20e6c6230a461df492392090ece1aec2be81cd05c6174c347843b100213a2434c40f12ba098c55588398d6e28c20d5ca6d12ba2aac0d5889b15161164274c5f3143106ae5368aab081e21d44ae844d04c6226c0d58839256a321427448398a5a151c95a885510be13a47dc87ab25720c74372886905da22320d5c44d0355103e5518aa510ea2574536840f14320d2c7da8aaa881f118c1ae840f0a4626cc31687970fa221fc55584e9256a20062868a9689d30d24523440f91361f5455541ab913628c40d589fe86430d2c7f542258696118c287809f0c1a0c846b684e9081e20e43d5880104490c861a5885710be1ff43d58225844a0c849104225813e1834112469f8d3e428a44dc50f1515221e314861b05c522161a487e89107217c07ec34901f921f62de871090eb21d4554487382ca3efc42a852f0a1e21ca43ac875033a21d44ae819514da0d347f589fe90eb21d45518a6d12ba0d342888aab089a4ad243bca4705ea2a9a030c061227d21d6551895d089a25740c992c913fe1fcc555487191360e3242dc5110a8e405c42d4869954e296c5554867a0c21d120c4c18902c9218e05e91b4845b089c1168344908f2a2c04f8a188f5b14bc3d68164907f118c60b4819888602f440c473f8bd21cfa41dc8351f763f5c5554835a1f627fa418c36906ce2c62010c8750041206e54c8aaa8fd71fac1dc40218042206a416c20b02990f3e10183ce90333fb463f42d18c860b42401c3650406200c68a480b8a1e17ca089c35302251fe6231845918311fde1a882a28d6f11343314555a216155435b47f38a22151c42a8fbf0fad091e1ba81710e9a45dc05d82030f921b9412343fd8a5a10fc1fe8e550186192c6dd47eb8026122a3f4c3691f663ce23f3c9b310e23a323e9c411027119a61b4834b1f662a622e2c5110fa5102e2058e4481d3171407486688fb310fc32592288fab112c273c63f245104161b8844b018604121c4c81f112e0e2439284e68fa7216c80b88fe8f970d9c9538e548f7b0a1c17f91ea8f77102c95547a5817202da3d0c59307651e6e14791aa8ecb470457d86cb062a15bc37e87408a6f144c30f861507431bf437c82e2873f17e480c439d8c521dba0ecc7170eb1008601081d911d10c8e0408022841b083410583f083b30764287850d0a22237447088f506464bbc93388ed0a6e2352191c8f103b2143447084d511b2143c1d188dc83b3076422688b10f4a09f447641d983b2239447c852b0a8e215480d879b01723ee41d0839f0e9a2a6440c88cb02e247b446141d98a56151c42a901b0f4218ec3cd80b91f720e7424f8765064605c446188f91532267c3bb88cb11a21b9425281431fee076c0ec83d119a11d9642a876511f11e963d2863f11f11e9622587a48f63143c455883711fd1e961c7883b0f430e741cf852b08651e763a7848108461f423cdc39d073e1e1e29584348a6f14dc47c4771861a393a29bc44b0a6d1d961d0839f0e9a14cc40c440987ce10223a4c2cf0ff10e561ca82008e6f1e0c4294731a58e0f2a396c53d21651c361d880228e0f12946a846e78002142229bc537073a0e7c37346ff87920f2c2b1800f076d1bde3d581388ddb16ec15e46d9876a0ecc00791328043065401088c28d2f0bcc940402191f21bb436c86970f061dfc3c38375073e02f436d89311292323487d87c9121a3efc37286eb103e249c09c837b0042246a36dc63f089e35ea34bc6db11ba1b6437689b306ea43ec7df881f0d2e488446346f1a54e43ea36dc6db0ddb066c45846e7a46e18fc41f46db817a14ec63f87df0f4e0e741cf844308691b6647a8697069a066c29c88b1017a3f0a36ac4a522cd0bde28d82f68da702240b64697833a235234ac5411cb119e61aa8f188cef02fc05e8ada806716ec0194107859e041a168c0bf06ca113429582d1102a0e3418f90c510a9063e063818e8cdb10fc4eb44d989b227ca331c61109c62f4a32bc5171805195630c82e28c9f19b4451911a8c9b14743b74645a56e479231ecb1b176630a43588c348c2f107494b461386d2)) (q (ReplayFast.packedGroup 6 0x38c61983fb871a217c3d5839f0d6e0fea350c38d10b21f1422680070d42038e1bf81ed062a051405b80c70172048c071816c8d431a8436dca350faa28ea350c6110cc70b4455c4625957a0bcc5324599946e0bcc5134589956e391451a443591c61d0a1fdc39f255628e21cfca3b1c8a2afa0e5c5230b310326354928280172aec26a8a84800f001c4aa8545033e032400581cb000e0fec4b1839f10be1eac09c8966873f14ac95783a3073d0fee064852b0016072c2408007255e463c4a983d7104a0e8c41b839f91fe25620e5c00703960e764b184d312b5072e2a2819f0016032400392af12ce1f544b085e70396098c038894f0fb225620e5d2af12b6259435881cb12a61c0418686a081932544003c00b000e0e7406489f70b12143c1d18a68819314ac226854102ee002c1ce8481073e001c21a8a7311de1d3c290850907f629dc1d18a690a1e23fc42a8fb9203621740648a52886b14ac226879d14ea0d441d18a69054629c453b866308690e76003839d14d627dc2868589834229da1cec39d000e10e653584d314e50e76003839f0a5611340058a6b0a1a0e3442a88571f72406c44c8e5f14ea0e745298a772432198c538843584c628a21cfc007147d03267028155017223ec34a4007889a15140cf854102ee10e400585450db6032424084350e9e0d742908509028a1f3c37185bb073e1e5c3128263000e1dba1cfc39f0b1110d6240852b0f9e1b8c1de86e50f4a381405c883f09c6144421a8abb157e1bdc420483f871a215442b8fb911324ae455f884f15791e9637283a325360e3442a885f1f721eac95c83d714c91b7e2878a5681931b6c21c86df0f4a14341c6885f0f560324331813904c628da064c0c906391e96550866304c628ba36fc4390db61e942a287970dbe26cc61986e3071a1b9442a8fb925722af42698aa08f4b4a641c6885710be22643d588fd1cbe2aec09c8abe8db715040bb8439149a20fc527874f1172291424085210a120fec52883690cc628941bf826314a2292c3d286da91f70ef43c348b98a1a22e241fc0cf10be1eac3098a50887311342a28439033d1e761ae8145107d10e62a0817711f60d2400584390a1e1434481835d120a198c7da890711ee1e745474907945e098c54d49058a8205dc550879d1529240e94c83a3253510e600588fb0a560e3442a885f1f72406c3d583d712060e7453283690cc63b44513826314bd0e76380837d1c0a05548c7910f0172461c45a8487077a0f0c8d7839d0872221c17183390c76180a481c90304f22afa481c38d10be1eac1eb8857113221547dc8e5f120a12048c78a6506d23b4407d85e714bd23ee2a2819f0a8205dc45c85110a1e14345278a43148a0d743ce48b9871a21547dc8a5106d2198c7688a2504c6292a005c00b12aa002c45c88f9888a255a45cc54521fa002c45c92ed12c522e600592af12a2252c295854710be1eac1eb89530e02381445c890291df28fc53a8a7322ca23a680b80ce91cf144453a483b8a1a29aa005c5450016067a376c86724d1032655e82f514a101c63be89b2801709cc2a2847b089a002c0a280c924d21a54240881d0b76094c47380b70f2e159c1bf8ddb0bde01c41f38f868193002c5ec8545001603243cb89b311f11b7e1ae84ef090e1dac36f901884a705142a086e30dda12ea064c44d253223a494c88fa801711342a2847b0192120447781450dc61a5437e800b057a47b403840c98192094a148cc33052213445f58aa103922db2148ca870cc62daa129ca6709a229aa064c0c9089a20ec4d9829104a520ee064844d0a8a11ec0a2829104a63a3431685230b9a461c21480ad1fc10a460a2854102ee08241bf80b705860a4448192cd1dba12ea148d02d047e0af42b686fd029e0a42129cc33120e20ec54340c9a532151423d85410f2a0514484837f016e0324485890309761b94244818f121a2a1c296838d04a6415a486c03719e9242e1e690390ada158c37e86e10e7924262a28795089a4a64038890789a22914482c2791541240e0c284be9203270426a89ba91fb2a7c4278a9c91f330cc5ff88f911f72a1c13c8a409167269445948f988be23a247bc62525c923d622c87ac91e70d3455f46a18dc61d0c24386a091e300dc7f7400b80163e1c1f380331bb523be0a2879506ba20fa459c8b313b923b64f089db0392264a475c98f139e07244e548e997b213542688baf04f230ba473ce050e1123960bc92248b9b1ca42e6439d86ba1b1c1ce48e386ba175c39a88e1910e1dba431c8630152008a46fc44b087e274a46ec3490c0d236e1b3925291b325c49408972809f0bcc02748d78ac60eea46ac4571379234e297927c91a3389c6ec80d91cf5233e7558200919b37446ea86611ba509d613a8b0e919741c4100415782ae054401148c9817a2b7a463c8c7172a2fec3588bec918f2fbc5cb86a917252316231845917c5230e3ea87d9132923063ea89d2917f275426989d0917b4b3445cd02d047d209e1b48855104e217a45bc9eb09a6278245ac4ef227122ce4f486b1135122c630182e2915f25bc2698970914b18ac30e82e290c7218c01148a38d963a322aec3bb20e2162c2c7855c80e319640388f8e8ef700143bd418f86fe063a360c4870979001e3a78541090249a434a86c10a1216ec38483911c0a100c003483fa4d2) (ReplayFast.packedGroup 6 0xd9c585491d8c7e47a248dc781179d24661b1881482ab055463c485b88b2216a48bcac90c1e2c7a0e8c1d1040124561bd8f1892273b544a94911869a281a089c6430225243e22b8459132924362258b049217192c22285f09213027c4f746018c021012483c6090c1a2b32315c62b0971241681589f0920739545044237846e259a300c601068923fe51a864b157123f629588fa917318fc5704847889a22e230ec61d108d1f6628787d891f7143c47f43bf8a7a0efa121c44d0485237e22688de8ef70aac3bd47658efa1d92477c789242119e61bb8678835f0d9c0d7403b800e00ea3cdc6fb0f3503ce2c980f2864b0d2c19240b38b4202ca476c36506d20d9c57048eb869a2a4a099c44d0265238e2258a7091ab143c51648c386ca230a462c6090591095e1b882569187183c16448c186ca488245fca35246e28ea070c09f01c114de29b92e48ff314443fc48b9887e26f245bc4032581018694a80610db921a621f895890bb098403184ba90b307840b6484f991a253a423c99b018625d2420c5b1097120fe0618996905f00dc1dd445d8a1e078a137c45d0391001e13780068fdf35c44cd41078b52041a3f6c9e708ae27623eac643186d1f3e5c3864b186d1b8e37184be8f4b02fc05e8adc8bbf177c17147a385363a423cecfbd15791d8628781a087e31d8430d83f08edf1ab4588473d878616bc25f470f890e108a37ec56720051bde38282e68dc7121c38446a38d6e2942005c51100151a8638182e285af121c16b462ba0c212ea0a8d02d103a0b9a088c15102210b5e38182d68147028c24e46219fba28ea30ec0bd017e2b821b6c61d0e8d0b361a282cd06da12f230ec3f9006e2dba308d15709711736296852f141116662b18f008b1305e43f744ed9d56418c25f448fa01220ba1e3c3a10e890b3628086a3068901ce2318459170101861a88a74800f15140cf800707f6018421c8073000e15140cf82a186fe07b418a8331016e048c01b928e80e709cc03942578186234a039c545000e01cc32c8437033e173412b407380c230cc039898d137e270c4de81e388ae0722039c0072382078c15086cb179e01cc27784ed0dfa1ad439e83c3078e40e20f1c1e304c60b32198c541028a063a166c5450f2e001c3ca86cb0e9e078c71e854106fe475418a81452186063a0f1c27303c50a860308a772532184451441b1871a06c442c4291859a0e3a122c521048908e605e80bf15a5078e2a2879700c2078c4df898d255e001c2a289c30f2a072445188d483c715143cb80070a8a07b40cf81450a8246dc8e081e3062a1e5445186cb04721c3c37e8887066202dc82486a08473018400385450f2a228c462819f03c60a42056c36306ca262a039c88715f501862a2819f0b120dfc003820906b205140f68541031e06f403980ad236e465411c88a50c561874316859900c20a841d0839c854308240038359028a07b42a0818f037a003c2a286e3097e211c28083c32072123c310873d05421d122c4c27300c2151400380730b32162432c8437073a173618a85cd07421b3c2f187468b1315140038599033e051400385450dc612fc24382570cb210dc31083c3074a0b8a12bc6e3090e051425f831511461e543a087450d9e16c41718659086d01ce03985450b1101ce1398072826710fc4ec41038b7616bc1fc407384ae151403084790dee237c2a2819f000e05140f68541031e048c012817d00c2127c9758e9f1dc6188408183d3010a376c024813300e51bde12b8061255e22fc46188b68d4343941ac92bb09de12ec1e2905120621dec8b743318e520c5483892b684af09cc2a28007062a067c0a281ed0a82018424f833106fe063c05b847911be048c86186cb0f2a095c1278f491dc63a7c7c7927b1e650cc62a2847900c24abc46f86590d421bdc1988f8f1186279c2aec64313350cc62a28007062a067c1ac87950d96430c198855d016d1c3e45a84348def23b426888ea8d4323044ec43318a8a1e54365831506623a92312c4810972019c85945998a3e12040cf81770a8221a42408127028a1b8c09b85a30d2916262c4819e87f712041fd40618a8a067c03085898902001c1fdc1450dc61a541cfc0332321078e2408127062a05143718695006605b20d7c36906c62bb208ac5b1097d038e23181e280c315140cf8115000e038c131839f035e1d3c1fd850d071a215442f8fb90f5601821fdcaa10d6e28ba0d7d299071a215c42f88990f5606ba1cfc26311464a641fd40e3822a1514071879713664a641c6885710be22643d5839f0b122afc3ea8ab68b13184c4e48aa0873f2ad43ea8abc81c7001c1cf8115089a228c94c838d10b21f14071439f873e16242698a9b05a228ba2c4cab505a228da1cfc115000e228c94c838d10be1eac2c487d5073d04562a2819f0d4230cc1c6811504c630cc1c686a110be1eac42b889910aa3ee400381af0e9e018618e835905da018431286b7257228dc3758a26835f06bc55d84d3153d06be722847d146e1aa451741158a82217c3d5844d000e0a4c10b854508f21c3c2cc837f23aa1e5c0a2818f1dc600940de812301a63a7c08181150f461fb40d745998a8a113423c870f000e0d6418e82ed0b32018685b837d00c238122ccc6f705a2166237bcab505e6297a350c545033e001c619838d10b21f1422686a1190a))) (q (q (ReplayFast.packedGroup 6 0xd9c1a68f5305462ca459683a3165525260058983147225244c28b85098a2e0c22a8b8923662d9a4c2c4cd1461260e56e8adf099a134c56b824515a925fe2868a2e92fb002c71e441188221c8a4bcc30102961c1417385bf097d24167dc8905147525be6b88b7492930914487c779146d22362258a3481c71c8c505400b81c6002c0c98a288fbb148c48d477989a628ba32bc56d2471038e071800b032628fa089c965129a044c4b040e38322038a328c44514cd15563288bf2839f31c44cf8bbe81c7002c0c980e2837f13142668a9c81c7038c0df800714e6133453641bf94ee1b744aa40e392aa29dc0df81cf01c629c20e7c6cb06b60c543be87650aaa2bec5e7921120a906fe53b895514ea1b7400381bf14da294c4cf88ab106e073c32b8a68839f06fc529899f11521e9c32580bf098a073c53583a314cd1b767968a108d471ba45304185830a0482282c37318e23ac455a42158a0a0852005c19100150f3e29686410c1a37920a6c35b0299069621f81a483c719a4510403f81360502005c00b007e28920a6c6d710a6486c3cb403f807e002c4a7403f801600fc0a681e30076133451b42d1898a28ba0f1ca37141628ec22683df0be6289c2868455145d0536005803f146e28e40a68a3a8017002c4a8800b0d45053628881d88017078c005803f029a0b441c184cd09a600e4122897f0cd22782168c9830cd227aa0a6c0070706053401c41e383c600ec01f84cd0d6e2af20f1c00b007e0b441e7836507064a94226858103c62054122896e8b03143c54842d1801600fc16883cf879e134c35b8aa0879f0e0c12284cd00710b461c181e3048a0e8c01c829789962a0a0f1d2a503c60bc45b241e38a1a2a72005c03f00162594957838306ca258c06484cd00720fec4ad414d899a258a005c365001600ec4be829680170d9401f92950716209441b838d25364a641d1800a819f0d2c2868814815b033c55f403f807e0f3c01d82d103c6262464288a3029a4abc4c880ad1316266c48786dc83c70b441e7803f12a2321445192af12c225640f1896685a30f3c01d803f05a2289464288a3029a01cc46a8b69144e1b7451d42d185a21a8c1b2803b190a228c0a68ab9151e113452f850f0db90f3e1e78581129e2534460881f1f7231c44b34581879e0b445058f1f14750f3e01f83830b020f3c4ca89890efa1d944298039098a264a1e7c581007e25441c18961129a0c0c3be87650696214c01c8365079d1b7637a8ca88b0300fc2c08a25062a1b2c51a8a0b128e1df49088a3b11aa49dc2f94581807e1a8c1c186dd00721de42858bcf0efa16023bcc779143a248455c47798a521b2c18a83650606251c3be921114f2151c40a885506963ee43b8ca23133e283a36ec7650b031adc55c403f807e160436e803b12a2289423183651996293a36ec03f0b021b744bc89ab13121ed47f388c08dbb00fc2c082d11449160636e81bf0ee216044a7834d007614a4288844b0c0d16061a68511007614a42318c990c0e16023b8c96505a228e236ec6dd14721eec51d46dda52a0d941c5881f1f7231c455f85111ea6288a01fc03f0db906fe1ac831502ee0df4143888d037e478c2bb46dd8592253a2c0c363144d0b2651c8a3b038b11343fc403f838a00ec01f82c91356269c4d6803b06ca144494191670d4e132c37286f513421dc44ce42c98e26085c1b289490a22332c22f8459098a0b245d88bab07462e8a01fc581007e25822aac3150da20d1c8aa87470e820a2c3ee403f8b0207144b28967255e0d9418a803b2506459c26586a70dca1bd401f8e4f135d0b261a6852907164a0c1648555103d16060e28581007515567dc85548b0314a410b83650e260a5c2888e4519964a0c164881f08b213147dc898f0aab16048b387790dde155214bc6b7157d071614b81c4879f0e2c40f84c51f7227844cf89b0838b0d944c2838b12ce071440f4297852e292c1c186dd16ca207c7dc8365149e294428892830ff24ae4353845f0dca290418d8e4e852f1adc14b83ce8ffb11642628c14879f4a545b288210ffa2afc51183cf15290a5e35b8365052e21d44c7cabf12fb11346654297a52a2d9441288370de24a641c640e38cbe151463780e30a16181414b497586961fa24b7c5290071252635b8bba928f1df44a2c523179d2506009800f02b124fe6e883db1b8d24f602083b6927746945b7493982d230aa499c70b249216ec34a487f84e209f443f428d851a047c776487f833229bc4998aac852f0d6c43f8296926f10a449ac3b10802008a499cad9247d1ffe953817e8397189c0e54223840623043ff822292630eac01143038efa0c0a492c30d25ca2494927411d823a048c011492f86364032496c1bd004524ae5e88eb09063146424e473f8ade40621bdc34b19f50c9672a80c30fc20c92104c20906f620c22d5c5850b5519462258e5686071b2c57d83030c3e18542bb873e807f0d640bb837d06060a1c7d3803f056a478c0df877b0aee194248ac2ff23c90b0e295841111f5095e21f82568417083c48a414d850e0df40bb82c304160d648f1814c905b1df44294651905a1942494c7cd205d053618186cb037e00fc2bb814d22a1249e9728513124b187c30a8576924717a43a246138c962b720ecc34d06d2184c1c488211f7222640ec92b8924311342f9491f86d2) (ReplayFast.packedGroup 6 0x39f42188f8e838b083c82241898ace158c3884119961a1ed456240e386ca230436a91d8819f062406781c5001601f407189ff154a046450c40e3819e038c13b800b00fa06941e744c18bd60fe21e7c199000e0f3c4448765259509de03e80e30a1e095c06780e300fa002c0cc800704ed0f3e4a589ef1116281a13bc9ef1412280c1b983ce848b25645478c6f1529038e071818984f6033a071c0cf0332038a089cc8d1571038e071807d0226062494d8245186506260c4829113a5044e005807d01c6151413b81130de20e8c3c780d1048611ec0618e7c8227001c0894277819e038c03e80070fba091413b84c109a60a4430344c18522278c61b8f2d16b10e262698962864b259427d8ab682274a640c4811281c7033c03e800b01c509be8a982e281c7066407141c9963e2c9c1378afc81c7038c4a541318c96190c59040e38d6e2822067c0cf00fa002c07181a513fd038e06780e31515033e07180cf00fa002c098838903920534192827d000d0c963b28324871307240d289f6839327ec0d1cc8d152904c60d1807d0262069628782568263068c0d2807d01c6033c0e4827302610b26755862a826323ac03e83710262207c4608b4f07122d320e4c245191a20e20d2c0e3087209145f381a314d2095c03e41a3801601f407182c90392068c94484c1069a0d940d244c181c6002c4fd41c9940e068e1229275029b1f6450440e3819e038c13e803881c7068c0a680cf128e038c03e81c9064b09f4297929503d606a464689ec834701f43ef80e2829b068c07180cf00fa002c2a2814d03920c940a583010982049c0b68087033d0c9619284e50902147c09383a3093a1a9c0618e5524fe1f6c7df84451132207c23e88c1168d139672a929506e23efc40f88c109ca0e2450f44e596a6134c5ae432582e213942888a63064a28820a6c545029a0724260cc8d1caa3efc40f88c116be134c5aa42778a1a323455041a381c601f426081a304ed13062a2814d04ef09dc26983fd991a2ff213bcc8d17e1068e47383a306e2030c32888d281c7033c03e800b01c6068c57a8947162e391440f8fb915322c620d1c0cf001601f4071800b00fa27dc4a381a3098209dc1fe44c1903e3ee454c881f1f7e240a1fec8c113dd068e0039279103e3ee454c8a0881c727fc965848113ee038c09383a3026e1a9c0d181c984ee00ea0d1c10506ca4a5429584c1102a111457e41058a22281a071c0e30c46401c0828a0904ee068c3348ac48347134c3348aca820b282435b88ae81c7188c80387c0819f033c55280cf00fa038c44d8a8b08ae072455540e3819e041403e800b0346069c071852f06b61b2c2ad8bf70c0a15520d1c1a3162e144457a8e45104a20dc1c741a395ea228c56392c912ea2c62067c07d0016033c0d18a03151e0ff455c41a3801601f408280cf14e2280c3bc81a31c8a2ada3bcd1c106b61b2c2ad86270c320b8c1d083150de21d0c30385d709a232346064607991a30b2067c10500fa002c3bc80cf034e181a36dc17503920d2c51146078c0e0d9436d46078f7609143c286068f77115c486460783922822067c1a70de2181c1b2835b0d96228c2ad852b0c0a1eec5898acf0896033a3ddc3651abd1de603e800b13ee1de43dd8be705211eee1228bdf05211de6005807d020a27dc3bc87ba8fbf323453b47bb8de24a6414844fb88c61eb2082c105154a01f427d8105034e29b2082c07d09f61eec08281a706e22adc55a834d02620e220fcc7df1f7e201c40f81f8820b29c403e810514e91eee27d87bb118a2ad42698245153523b62868a9a918b069c03e47bb94e213ec03e8779848a20ec14844fb801627fc005807d09f627dc5018607940e14ac2258511069a181a36dc9fb118a281a27dc00b048a4b2a164c00b13ed038e0828bf480fb2894027c04f0016038c03e42a3850e0d1a0e2c1990075038e07189f1033214444a781a11475038e0718a390d961d9406a92f31462131c51540e393e228ec51a80d50a1a35c206aca3924ce28ba03ec04f00fa035451480e3054609f403e81c514510a8e15183590eaa13ec1648287068e28ba164c2c9131513ee01d91b30592266a151c12104fa07161518a3a8243131401d40d580fa14440278315001615140718a2906ce0354368812104fa38f2090c7550f2a470c27d8b291ea62df206ac12104fa01f40718a2901aa07144a740d58a2203544cd46d3824605b2151c7bb1469038e00589f080fb013c005807d1472228c46a89f101c6228c46a8c850db5038e642896f16e101f64be800b054628e404391910256091422a807d01c62d8203ecad300fa2b02151c00b009e27c451c81210eca0c0c51881bd947646cc5134121945225fc36d40e39f5e3efc40f80e280fb2b844768ad715a2488c4cf404f946e013c0cc807d099a00ea03ec00b1292282c3bc89f10a5e253c42d8a2d07464aa2027ca370016252403e89f10a2228a41b381d9069a0e242698fbf1f5e04ac26684d5145e25f40908273009d048609383010da62dfa027c51109a60d9c517804f144e282c1798f7480fb28dc51a800b129238f44f8852f0a22133426a84d313060d645148367069a47740bf8181054604ac05c890f024e0484027830121ba1b4c0b681bd16ee01f4431404f945a28c42408127074604dc5b186a7009d260e29785111452)) (q (ReplayFast.packedGroup 6 0x2afc0f18a74837f061c0bf829302760c5400480cf009e0d540df828706ee0d1c2628199153e2a844ad8353048d06fe13d82930012033c2628355030e05fc09d804f0396480c1a381ad05020664101837102e20c943a583530f32205c3ed87fb2156474c1bc89b4830f06fc0bf82930012013c09d80cf0a52127c0058545030e132c26282a1062a15143ca81cf252a090c36891c3168e2d142058b48848709dc3f48b50839f090c59d86d125a9061e1438293027600240678355068e061a0dfc2930012002c2a281cf037e0a8613e819e837f073c0bf829302760c5400480cf009e15143ca82a1037e1b44265833b0e824b5409586e5165e2d220e7c27b05260024067804f033206fe0df91b312f63f3459b41bf930e13ec5ad417f82760a4c00480cf0a52013c0c281bf039e142c2868bcf0efa0adc0bf845510762a844ba88ec856f285c51184552366283a0e7c13b0526002406781cf105a0c0c26281ca839f0adc0c282930012033c294804f098a073c22a8aa1153625d453541cf852600240678185056e13140df817f852600240278371019e14a40e5833b025605fc7df87e1103e22ac46081cf14ed0c3e6098f3918290ade09d86cb05260c5400480cf0996131415b882d0efa48445a042b78526002406784c5099606140278a17143a284450986db08ae0e8c50a42a1893e0a8413b41bf852600244be8185852604ec18a8009019e127c48d84f50fba1e045ed86cb0e9e1d043a385e30bd21f3431985710bf619e4388413b82760a4c00480cf001610520a0c009001627ba09dc2930012033c266813b030a013c0a081bf035229ca0dfc4cd0f962fea09dc199030a0a4c00480cf009e133409d8371018e258a0c2c2930012013c0df80cf08aa0adc2668141253a23040c2881e82830a4c0048141019d0ade149830f037e222422a8009009e0dc409380cf0a52133415b817f0fc222ac2828abc837f0a4c00481bf019d08562838214882b133450243fb940e280c00f894a8677021c8c8400984ce002219cc4cb07464ac215bc12b24820cea156caeb164e267c58b42a7850e34fa150c4c523662cd213bcb55098a2d5a121cb3d098a2cfa107ca17143a14346b88a2284172c342628b1483b72a6c78f8aa083b335c453b400980121514132819e83a7068451141c59536007c54f41b9835e0e2a02bc0570469061e2628a16830b22745304141899a287a099c5111441048e48492931585031e22680bd11a5021614391fd023a00fe0bd820a801306448e48008806b0abc1534009862200240b381c5032600fc01a929b0012058404580830246021436786d1105d021601c854508ea1e4c38586510266211c53c866d03b22732004c311006a002404280c725aa08bc95040c7807e06e2042c19323e6048c01c8311006a00fc2a2879303a500261888035007e064c2a2818505421b3c35f86d10072149400480c7028217b482785d905c6061c2f4847502b602120c3c3110a8a4a3c0b680f1030e09a48ab88df08f217f413b40c78622031a0c2c311006a061401f81930a8a1e4c01c81d384d2074a0c2c1450da6048a042c8df0ca100d60428315007e061401a8167038b07cc15c4035806a0c542a281b925aa1d1c3a085e9025a129c121847b1f22376c7b5855703ea034a0dcc545001106260c48742830b021418a803f0326151435f86d1054200e426584c514f6022c2f68141018f06e406341418402002427240c786fe05dc00282ad0d3a0ac43514085862200fc0c985450f2602148f9812300721c2c2958415074648040fa87190276031c13482430a8d048e0f68330810b00fc0c98085007214ac09184cd0276031c13485470746090a09dc5111575031e42a8fb9018d048e01f808503261052042c31106fe15040a280b703da0fec1989227250a048c04282bd0986121c94640c7957a267c5304085810a05b201fc74f06b600fc1438143060247f485b9079041e076c08e82b6807f061436591f306b6050405a803f0282061406386cb23e6064c01a8039062a04ec26584c5138d04ee2f6874303120eea063c141030a1b2c06388df14f21df496a40c7828202d40c286cb23e6064c01a803906b613140e2803f827631740938347018e063c95e8339007d07162948c330a8e21547dc8a59133e2a820a0c1850d9647cc0c9803500720d6c2ad81410bca11340c286cb23e60d6c2ad81410c0a486c315414182763174063818f084e07140a0462b832600d401c84c50c562a6c8508aa08c5720ec5f8866b17d510c62188bea8bcb13144ad4035862a15040a281ed031e048c01a82b8830b09a40c24415837e00e2152c68d0d0e1da20c2c1930a8a1e5c3158039062206140e9c70b0a8a237c23c8f930bca44942508f6a830b0d6c291876b0d8606143b6861905c6074c18888530e9e0dfc0bb8545082a1794121808b07363f2410082b1054a1a8e1a2820f028205b22f2c70b1f263ccc7a482c70bc9105636181850c320b8c0e9852306221d3c23d841501160e6c0c38201056205b2328cee3094a3e4a315c541028a07b40c781230622181e041816c8bcb1a8c53241cb954246cc52c41858ac615940e540c7830a031a2edcee309463daa2aac4ef1e5d139643e8744886318fc5f8439b8bb61794171418782ee061a15bc37f02ee42141cd82b6879f1b8c25d42779ed6) (ReplayFast.packedGroup 6 0x2822094ca4b1da22942085c12902f2042a0a2ca7714e240ac4fb41419bf60a7c71241379e42258a07ec51f126a142205cc193017205540c880390a82051485980fd026e05040b9844d25361b9429680090a8e4a1c0c788570e0222645398a1103924594105418fa50e32a41b78a5282e703f40c8886901fa02e40aa8191007205042a0814521661b9409b929b250e25520a0c0b902aa064401c80fd0012063c29b82cb024a047c198827e81fb064c05c819102aa072c28f81770012151401c8541028a120425d90b302821e4c07e81e32426381449c833720ba0e8c40e8425082605ca07ec0b90322055401c8223001615040a290b30dca072c09b852d255e078c9098e05050a0d843bb83a3115a240407e822483c712040f14285828a484c1b08ca8844712041bf81e3016d05062408541028a12ec85985bb02ee1d3c82e83ff07220e8c129842324260c9c2ad41378326064409b8155007202e4142800902820c0c0c7c541028a42cc24084bb02ee1d3c2908f05031e3814146825300c6025c498418f8a820514859848109761484499849d024a047c6bb8033031e457416481690401050609b8285060606440aa8039028a02e42a085370596049408f818f028104de0c980b90322055401c8481026e38140f1c3a304a504de05c8155032200e42a081452166120425d81cb0a3e0a140bb85451266016c1d181371e0a094c226881d024a047c21284132426063c43b832704fe486c3c941cb89d2147c0bb8541028a120425d90b30dda1d4c1ff8f04839311340e48b9109322e5a0e4c5f30ff2143c5d44155839211340c8815510d207260e48155142a288c28781930012283413c8a108393064c0e481550012078c140929d25be16042f941c9832605541118529017200240f181cb03924a6c105885b152a17cc534420b94ea17cc55f41c9869e14a4289877d0dca249410581c914d2294c28792f88393072436f85f284172a5453b8a650a1e24620e5c1910396259a0f1ca43147e202c528415583c60bc41118a23089a002450680b902aa4b7c50f92ef0ff228820f1c19305e2113410580b90446002419281e3253a02e496f83a3052d082e05c81910446078c19c85110be609a4105433981724bbc26583a31509078e53b828125de2afc665826903c50c965288a3f06d24884665881f149e3ee497784d714990bc60c8894d05e2064497180b885e30a140c981cb8012064429492af0a8e217c3d588551f72255415b81cb250e230418681430dca45e44a742858322259a112c445135d088e111819111be151423c80b502fa064c192822505e20a14547880b14390a160048f1f141a0a1450a4225a02a288c55c822515290c960c9819104ed0c0e5118a9509322afa178ca69142229c4306809f0c7e38844948e22856f259c4a8895525be258a150ca231572007c55f4281899a2af20a0c2770016082c1a481e30716207c7dc81410cc628ea111c0b903260a0411184cb07462a02111c0b900120e8c1118f1f24be2832140c3a309962a1a13bc96712c2253478f8954848f16ec89542439dc2128c7b4420b84162552111c4cb14cd073e325863f132905fe225899482ab064c508414f861205b205cc14f0322285c550895b02aa064c53583692442207c4128fb9203620dc95c86e502fe05144ad837f016e02e4226838d09c6203c3c34155829e05540c98a6a82ab053c54b8aa10322256c50b8009148a0da40e4922114b2207c7dc92b902aa05fe7968a2e82ab050c37281ce829f05540a7819102fe064c105ca770dba28a20bfc19312a905560a781e300160d2428681910a5605fc0aa41e386ca0da451d417f889a20520aac967129a19a44a7414f8322064c2628039028a053c0aa81cf0e0210e20aac19103260024286817f02aa2534511844d04f1073e184917882ab00240c8850d0326131401c817f029e14ac0e7850d124205140aa881f1f72415c26986e5178e258a0aac13902aa258a0e7c967071a217c3d5831d05ea055455e414f801214340c9817f02fa053c529901512aa0dbc22685f10c7e09a4538414f8a1a00240a7894d141e0bc41eb414f8a5614340e7881f104a3ee441b854703c6415c372814f0662151c1c688fb11f20e9c4ac41e3889a259a0bfc17f147d072e3b881e30396082a0bfc17f1419082e53b899f14a5078e528899f1479073e0bf81cb87ae3224532417f94a205fc2f941c9933e3ec41eb41bf8a5628c454587b11035061e5368a31155619a450c418592ca3cb451c417f889a25420a0ca99117d04ee3e6901c82330bbc30140e9807a479a071c44b0c7e193a004c0e90a16038c09d82930012033c294800b009e041448d8bcf0efa27bc4fb8a0912ea280a074c18504fa0a4c00480cf009e002c07181410232061c265813b062a15143ca80e90da21d0496a86e515de05fc0e441878526002406784c502320504071813b0016013c4fe9203200e06b4302822313ed061614980090016046471e417fa2ce2bfa08cc19902fd03a624f84c504162c4c58881190c1619041b9835301d105fe14980090282038c06785290016061413d83fa8283038c149814081c705fc1498009019e038c94c83392535038e0c3817f0526002402780cf0a5206fc26584c50396073c07188c315422a1c1d18a94839f0a4c00487df009d072e1498009009e)))) (q (q (q (ReplayFast.packedGroup 6 0x7364f589e308ba27520e5c9ed13ca11744eb41c9837a4b9a0e2c9c3137e26f422e898c807f0d64180803f010a0a1c86e91fd125906fe4b980bf15bd030e05e80c2830b08e40c241bd800e007a0daca8f12c228d44398a02836300ec00f41a9817e23220d3d22b04822f020d2d0e520fe136a0d1c30d0aee1d12061c0c31331068673d84a11cd106462139044830b2634061896a828305040694173834e28a2098c131037e2b6a0aac273003d0536138801e81fb03f43864085860202120a2c51f126d04ce28c853081ff001411640cf86ce0512064c1790411000e10b8002818f0a4c067404f8526013a05cc74f07e102b6126839e8113145406440738b0a06d2032c63f0b71017e01885aa803f017c0448003003e05cc511807300ca3234135897680cb0dd403280c680e7288c1ba8065018e02b2032c50f1429017e05c800313dd007e001801f026605cc4a680030172074c4f7401f800602240b9894d2566287405c89ef1fba288a001c05f02e6007c001852f00e6216c0328a9480e714bc2e28958803f01cc00f808902e6017c07f814d04ca1d840d1414d952a143c04f81b081ff259c135884e80e705cc00f808925662afc959826b0309007e02f8173000601cc00f89610ec22a3a00fc00302e6017c00f80738a5e259c55c81551529007e7ee92af1ae1000e00183a3003d019628881a0803f01940b9805f0a5e01cc00f80730eaa05cc02f852f01fe258422f814d054101ce044817300be01cc5408957150e3f341328a2a80e705cc02f807309aa2ad455e8fdd12c501ce044800300be05cc297926712ca0a8493389651fba2ada00fca81003e255a02fc0650172280c05c800302e6252c02f8a090a5a05541d189fa80bf05cc05c8073011202e400189f924ce1354502400380be000c50b405f8006017c0b9850d03a6253206ac0890332000c02f80d5144614340d040d58a1a02b64c38d711301017e0e5800380be000c04480b9001227f4056819101aa4a6454e8a4510e22a7a06ad2b318662a2447a826b145d017e0018173011202e406a895b13fa069494c8a9f15420d4c3c58319029a117c53d805f2421069629781c480bf2f5435386e500bd0356001808901721d540568191256609ac4fe8c33151223d406a4191800602b405c89fd15423f7454d40ad800605cc4ad4003800602b40c881cd11d2397a0c8c009035102b60d28003832206f404492f300061e2c00483190bce123c2c685650ac61a9c5ea86e50a1a05cc05c81cd06a61d6444b889f1f7220dc0e480b503b2078c6a880ac83c74a4c10c89fa83b314341a992f30d4e1d6444b8fb906322f54372894b1aa2259a0e6c0030a1a05cc05c8965140e068455f41c98bce1e2c234868f04d619720dfc131117106f600181bd037e14bc28681a1054106fe0b981bd12ce14346b88960837b05cc00180b900e717341fd40038006019613d80888007134c039850d00ca000c0d08abc80cb02e400180648353134c526407382e60e24001c1910a1a05cc0448319035206fc0e481bd039a11640ec8003048a01ca0ecc4c5154907363d68a3483930224231850d09f61e0480782650dca4c0451d40038f020d5c00192470eda18642eb83c6837f05cc0c881a90172280c044850d017209944f88c6f141106a64b08089001202e44a584c512ba14bc3c0850d0352151c21d81bd0116403c2f683f90e0235dc7558394837b099404441a9a5b221520d2c1730739064605c817309a214344ab89f903422a1a0c3c91314ad05ce0cc808880bf017c3ac4155813e183422b81cd1ad9053629787f2828b0dd41b88b74820b04f4146408981721514044819e81f73f7453b4089817202240a289f70fbe28a2071c373121502260a280b902aa038c0b98545020a0224238814d0bce061c0c881a32536095c21f8a3b01f628e20c8c0b903b1053605c814d0a5e00240c881a3034a143c12b88fd0fa628da0c3c5210a261df4972853723f6040c210861f0c2a150c1e8832d083616420a6c9fb029a27c2082c14502aa02e4004810500c24a6c29581c90346061c2288174820b051405c815501c605cc08280090a5606a40c88c8d2551068e0d18a2c834b323403e41058efa14dc49281bf020a06f40d281a283b314ac0e4c9ef13f6171450341a993e627ec5048a05058604e2082c0b90a56002408289f2830f28ac0d48a8482ab05540a280e3030e05ca0d3c1d900f9061e1d18187255200242978c8d032328ec5288abd01860b4a0c3d2ef0322061c50986691455061e0c8800900c2132c0c388bd191a14bc5138a39104e1114811419194762a1c55f8511039105560a280b913de27c43348a08828b09b4071410593f2132c26a844513fe281429b88bd020a27d4441854681c706440aa8173017229c453b814501c629a20a2c50f1ae1038e53b8a710a5e238c0a28d710c7e22a427187a708660e8c53383db01c506460c8815582aa099c0d38a350f9628720d3c267034e055207ec17b01f9069e0f181a71415078e391881f069614bc05c8fbf120a1fa448141db86d228220ecca3125be28da0e5c0b913dd07261b880c3088a234a0b9c27d02e5064605c89f6831f3efc7dc8707246505ce0b980b9107627dc0ec8a7082e709f40b9820f03b605cc208852f0a1a151c133888d071e044a0b9c27d02ab02e44f78a031e3e) (ReplayFast.packedGroup 6 0x27e40ce8a670336255c0d28a851c62072e1908208833305540ce8a67148206544fc819b0332236a0d2c1a514ce06740aa41c3a2fa4b4a0d2ca87034a070c4fc41a5834a066495541c3832a05520d2c19b02a9066640f8fbf0482255a0c9c3b705fa0ed20c7cfe10b260e4c24b83ff076d013e027819903a505ce02781d281c306dc14540b78f06204203bc0632135000e0018a9d0d622aea001c077033a000a03bc003016e065403b40b79772231c1a6800303363fac4d4403b82961c0c14790b3031d008610c8339039600ec01092b303b2035c18d85e90efa09a4959807118fa0c9c4a280e10106439405b80391aee08040e1817303d6092c0e640e18efa0c6c2f4826901ae03840c9924708d20ee20c9c77d18fa0c9c92380710c46148c9068745217a02dc0d283a080430ce406b81cb0432008401dc339039600ec06b827b033d05961678e4280770ce401d81ca81c30c6c2f492428077064c10181e3007605941eb881f1046406c3e282450412038413481cc848b098c0e6925d03d5076601d820301ae09140b281d90692223c0f5433982ba074a04cc09906890cc655d86ad153d0c962b38d36829b195c888403b8076053218cc2731aed0c3e16983b68607294c3758a7685ff027c53442f1a5022592169c04125e90b466f386611bd101761d9929700b90b2e22d809f1bf50b262ea85de813f027c10442c38c4e1952159c03721910a9e3cf860707690a8e29e818685432bdc1fe8b7285170d6414586bf05690a5e14b83e307c20f546e44297927e0f9c1ee8f608527173c79f42918942128c773428d8c7e2e22142c3012351083619f820c81ff0e0407f42819f2e0ed47f0855a84f31dfc2104275895e2004284420984ea27bc0ca820884eb288c13a894d04f23f7450e4279991a09a4505427583360822138c2ff054d082e393820a822f045c03b426d846e2a52135c9071586182c5844267922e2c12132c17909fa140c0bd885d0045095e19e800505650916101822d029a0bd40ec422d8076074a112c3150296216411f422387ee3aea001c0030c7908660018ab0842f000c26e420f80061192105c00309bd08260018a1a8407000c53741eb80062aca0f1c003151907660018aae83a7000c4af41cd800628ca0e5c003155907260018c0a838b000c5bd41bd80062d0a0dac1270dae12720d8c7430f21063e31c86a4831b12ec3db84bc830f14743bf855282ff1d443a982e282eb035c0c340c78aee031a0b9c00302ca1bd45594165800629720aec00310fd05560018a7e829b000c52441218006066c43f411b86d2005208bc11715ca1aa457441178d561dba071c38b01ab207c7df8240819303246bc8f4d0e3e3e72064c6a70e2e35e43928f4e815f3b4445687ab1a2901f620f916a80ef09d4591404f8006045a01fc31b241d00ee001811a803f0f4c03b400b8a6a07aa004c20306d5001e3a780c9007d000e00f825f0006007c0a6803a8007000c0c980e3001204840a6849f01aa01f402780070006002c51c844d0a2209e2027c007009e05ca03ec007129d0026001814d01c6002409080070016007c03e80d5015e001c0bf8995255e139a004c00711aa237c004898d09ce2652090c00705a1038e0038a3a815f28e451a8511015d03560038a288013001c46a8008815f14b41b480ae801314b40038003001628a41b480af1469001e09080090d6e001a004c009000e007c0a6803b01aa13144ad92af01c64b8206ac14d0fb22562063c143211901f62a287e6801305344aa40078006064c0a6801f007614a4001800b000e144453b815d089a2372003c07d0006002c00f814d018e001c55f803b24c20a02003c365007614a4003800912ce02bc06a8c2700e22afa03ec0030016053403e801f007614a40638365099a05540ae88dd015e11646128c2311ee30820aec14d12cd0556294807d029a259c3fe88dc8243064c00140c7a026000a03ec50f1529000e0a68002809f23dc00f4021a566067a004c50d1541000e0aa80030012282435b89f08013252c001c52f000600241ac804f018e0dc4010807d02ca21cc3f088ab098a132c55c91b31d6204840ba8ab5068e0a1c0ae4175898a2a6a090c00906b22f2c18782a3183901f64b080218006013c06380211f9a13ec0c6850d00fa05d2010c0c700120d640108967236613344a982a312c500862f280c68007000c51a81211fba0082090ca3b0007008435b800315710356616812101a9000e010800309f6063428681b100fb1334550801f157e498455e40218042265495787ee804332344f392af0521000e03e8003147600847ee8b80804306f451885f5031e2152001c1bd02ca21cc05d87db0fc2226445581b50eaa14440c688750f5a30845d389430f92446c1a880030dde1bcc32387590eb61abc01085c0836b05943f088ab017621cc29781751f9a1f2460f8c190dca1bd437484c50996007c5e58c1d061e30041ae830d08421b2429090db086905d64398a9480fb14bc0ba81b500fa26543fb8990836b25640ba852f038a11740da41c593b226b43fb89e682eb253c0e481bd12ba072c0e68175038a499c4b381b508ba13144e841758a5e05d44ec89a3110a274a0bac01f06ba06f44ae852f0a1e074c22e91b3134e0d24262817513b627143e886c90c3626d431485770685074e4d687ed11b9)) (q (ReplayFast.packedGroup 6 0x3448388597078a19ec0ab40998e061c1421c870106020a1c0a580992482049c0ef928d056902660f6828705f20754011817b05ba14f41808001054e026424081c288731e0c21c443d86ce1ffa1bdced7094a3dfa1b1c3630d2d0a2e1a5828b06f625947188009026d06a60d487a48873147439f44358012258a219c19d07a50c6618c8200884314cc1b48fb320ad106e2c586748433026410c44158826010484088908823146c422440b860e110c547402b805645648a641a9835208e494080bd13f90d062d4834087fb3c1425343fb82aa25821fbc0470f7d0fc649e908107cf158c1f2c3d5002e0f321f1c34b1f690f6e1b383da87c30ce485043dd8efe48221c0c3810b110f6e1a583d886630cc452743d9a3b206e204cc0990a110f5e7c082a51ec50a8e7a38dc305463cfa1eac565075e10121a5c34b0411094e1298e04854f052c1e9851b0602146415343d382ba05ca1e0c0bf0aa20df61be82c71b9e0a447b9439f88de11c40b9439d892e4a32121c243094a1284765439585323a721c9ce690946391a1c7c28d1b290e366c982911c3d0e2670c82a51c3d0dfe1bf8e75052e39aa1bfc28d054a39a21becddf054a373a1bcc3790e3e1c5c73143799d0e1c94732437789221c9481940978a32120472c80970a110dce29e905c86e300dc1db856322290dbe048881286d7448c19f434180a20b3c87642f5801e0ee2057c2f5015d0a4e2d984a3052509161a0824486cb11bc05b435b81b6037c6cc435992e2110c583435785ae0b0a1aac5b507250d4e01b819286a313bc45a881d10250d3e74484a31d2d0d1e70c84a31c010d1628c87a8837f14f40df8e588683128c2508ef2867f0f4c2e5421787a6085a107c3d3041d0cf61e983c086770f4c2e841558892055219cc44702a90c2e21e8154860f11840aa42fd87c60552172c4cf02a90b562638154858f0f740aa42a587b60552151c3d902a90a5e1ea815485230f9c0aa428f87ca0552146c3e102a9069e3eb81a6845b0a4411641fb86963f620d2c1fb03490a2e179888e841b0d0410640af86d202ba105c3e7041506d629081b483070c6c0c141cd895e1a7a0d5c1ab039909ee39b81cc84af0cbc12b42238b16088a053c0a7039902e631680b884df05fc2ca426b8b1624f20dfc53d0e5a4bd42dd83cd001e063a061c0c3037d099e85984810c21059613381651c920b147324165858e0592133ce411cb9098e256816c8497103401c914b10e903f62408625216604fc07e42498df21b02122cf7b1da612fc2528039096221d2116cecd094a3dc20e7c1cf12c1086630085088427093405f419184d6099a0abc8a707a2055c17183ff11ca008c1098191116d055e16b87031d1e461c20081568407461428441eb8aaa479c21484bd07fe1a82034c4ad0966108a00dc5bf00d2006a0decdc1037a366c6f741e38902442428441cf839e15720ecc7a5107e25c2089ca350226280a0ebc28d0c821f520e9c45302a907360ae822c83930014430917d082641720e2c70f0ad106f606e80db1b1d06ae1ad87831b5902fe1fc80be812f025c0d541a38a7a12044ef846a833314f43c18d2c8287050c7cf871b1f55050e39087171f4103a61d983b901d234b2048c4ef25f901c629e809080130c6c004406d92a2027c52140098bd20022010c51d0ab2406435d832b116100263aa865f00da0084004877d24861d1c363807108da0eca091c123129501c63be87470d8e490c0048071076500263aa865f00da00843be800908de179c038868f0c2a0c6c92187470e8a168c1b640c7813e2a22038c0090efa188c038868e80db01b430a861f0efa068c063851d00da1df434085d30ade4bf43cd40c7818e0c1c036861f0c2a15dc3be86830e89031e0ae819f00da0c3430a861f06fa050c06382e503ae15ba036c19900121df40ae84730ab21a3c39c806c83331df40cc8009037a491c6d68329064e0cac8a981c905c506f63be81bd038a1b1c2f481a2839315dc1868fe2838b00243be85e90d1e1564186921108e906f6004877d0bd21a3c0de82a50ece0cac12441bd837a14743be920904f607120dec77d2412452c0de81c596de067c1868143056506f6004877d0aca17a4347920908de0eca0d2c3270652079c0b082e083331aec3cd84ef0ecd01c62e985dd00121df416a8dad0d760cac13740098bd20022036c72b124500260cc815d03a61df433e806d0eaa197c010892704d209cc18587470e8a1b9438084a700120a5c0418fe080db19f4036808b07f101b63aa865f033200840ae867d0efa16dc03680710c46491c16a85230d760b8c2fe830b08521d149638701213501b62db87550cbe066401089270cfa1df40d2806d0e0224ea0d2c77d0eaa197c0cc802106161d1a0ccc6730bd219f43be851d0aa60a8c2ac90190d760ca419381990636022c8fd8745224a12a417091fe83331df428e9019064e0ca42ac86bb0bd219f41518f0f06361d148ff819902c202fa0ccc2e103ce02fe14b8154801307140de81c9017e00220aaca8702aa067453381cd1502069454281991506029c92f8a4083332a1c0aa819b12ae067453381cd150206640ca89f91f9a28ac0ec88ad0f560c7417987bd14a907660e68a8102aa06544fc819b12ae3f34515853b033a299c0cc92db20ae29f437286eb106a29520e6c155032a) (ReplayFast.packedGroup 6 0x6a420588c7022e0a0c0af833085071384141440b9bea39e406f8da08803010472d43f78632125a1e9c3d3051a0a947b243d39eda0a5c7c140ad815a0f4a04cc09907a5014e02983d282a305441e9428b85160f4a1eec41107a50f561ee83d286a70d4c1e9436586ca0f4a122c24507a50f1e40983d2868b0d141e9437386e60f4a00dc01b07a506fe0df83d2819b03341e9419983320f4a1e0c83107a50bde17b83d2812302441e940e981d20f4a169c2d307a5064e0c983d2816f02dc1e9430f861e0f4a038c07107a5008601083d2862f0c5c1e9427984f20f4a1dfcf2307a5061e0c383d2870f23bc1e943778c9a0f4a1b7c72d07a504ce09983d286bf0e1c1e9435788d60f4a1a8c3bf07a5081e10383d2811f023c1e942eb85d60f4a1a1d2f507a50cfe25a83d2867734b41e943379c620f4a199c8a707a50ca642883d2863314f41e943058a320f4a17dc53f07a50be63c683d2832b06541e942e188da0f4a16ec46707a50b6e3bf83d285af154c1e942c98aa20f4a160c54f07a50ad62a683d2855f152c1e942a78a920f4a11ec51d07a5086628d83d2842b1ba4210420587a614f4235872f04cd07b643283d283cf158c1dc41a38816068c4ac41d787820f4a04bc3d30a7a025a0eacec909463d020e9c58b0bdd06ce86583c6833b3b0c1468ec48337414c0b9c00f2121018e0319034815b14743c185528133122440940538f060674001c2690262055c3c98087073e052c2f5808b24620acc00181d50631000e0a580870262055c3c985eb01160acc2a7839f017e49040ef901f02e6000c83e82af0131000e0a580870262055c3c9839f248217ac045854f056602fc0ef901f02e60b6c16e86e50d0a19ec139819b0a7a065424f80ad065e042404c8579074a0ea405a81b30006014c0e940ad8bd60e7c04580bf095609cc78280ad06be085410c40ad8bd60e7c04580bf0dca09cc15983c52482197c24f80ad023a100404a83bb0af206cc0e981d70b360cfc43690370e42085a0ebc0d10e4204dc0ec8df283a7075c09b81d30e4a3d2a0ebc0d11c2637c483781d883a709b409b81230f9210bc7a141b3873e074c0d98f991f0a3c441608e2a83670e7c32f81b3067e0cec2cd87271ead06ce4369037036638543938216836721bc84e886b207e09b409b81231e6206cc3e4906b1b6e03741fb41d39f123e8c7758f951bc63f9471741738a7a461c39684bd0a02121c244810b073a4adc72641578f120f4a098c087029604c41e981950a7a05cc0ce8791259a1c041e183c50cb20d0c25e92410a02140c0cd82b31066164c068815682e70c14186879082630484043814b02e6074c1b783eb0261074e04383f302630bec32c8173032a0c2409881d71f3504c606881cf03a604c20ebc0d11eb23a1439381d883a7196408981970c41068e0e9840b12c1053e0bd8179004502967928356810f0f4c0528551010d03e60eb87ce814b053c1e9808701f222f40a5872d25fe0b4c382902d03460f34052801702a2104c000837282a34bd4169853d0002079a0a7c0f9117a052c1e9853d029e05ac102816702a212fc1a98d2d034a05740f68721054a3d0411e8e9883db3d441bb8ea282bb3df41528f9e829f052c0a7830902ba0f040cfc2b31121057681686f70799053e04380f90296003c0a7816924e222441e084b5205a19120a7c14b029d021e0a5808707a614f4235807106de154c382851b054e0f3400792710325013e97f8695009d021e45e814b033e12fc043815d017d070e3c183d2810f052c0cf84bf01f20b5c45e816b010e020c04083d325fe204c10281670912008c0e181a503da094e19c83fa83db3d0c11581ed1e763a5c11ec491206507b61528ed91d3645f402c80d283871e0c0f681c31e86000c115cf67054a3e120e1c28d052e070c7b78725000507b620d867f116e0b220e1c2231e79067e0a5819f02d605420cfc14b205a07b4816870509560f340cf81c283cf1e7c1db83d52101070e45e8253009e153c0ce819b0e0a03e416b814b038609cc184820102da08f46bb41c38f22070c1ae88e0838709fc1848201045635da0cfc8bd02bb1a240d2404f809e05740cf41a58b16401207cc14b03ce00041e9853d0aa2069439681c31cb21c0c382881d079a003c0c790f90f0603e20c7c18f04fb09f46a6829118a909f617e828d18b106960a581a5097e40b40f6c30905cd06960f381a50ebe1c140f683cd001e0a020f6c1e707a606943c1870521f21d7c2a88285017d06960f383d3117a18e413e8167034a07b213ec8bd0c720c0413e4285806e0a020f3c1e707a5068e240853d029642cc28c8301127205a40d1834483cf0c240f3827d829645840b641e784fa052c0b58151097e1c143818351050a0b0c80c8329064e079c170428584fa052c0b58151097e1c14381819b0a7a0d442a98477034a10e213ec14b02d6054425f870325fe059c45e8639050e06948e6422592b208243078964840b0c040b3820505720c9c0f087e483db0c0414381c312f214f40a58285040a437490e8551044a07848f282e720f20ccc381927310520b8c05b865902a247dc30141c38a7a0c040a581271cb2054414240998e0a0c04143814b05f2026448a8335066e07540e18127037d07560a58915066e0cd429e819506020e7c92085eb011609f40938201017e))) (q (q (ReplayFast.packedGroup 6 0x42cc2dd8125023e059c0b4806d06ae0c140ca812100260f142b9817b22ba20cc1d4817f012e3c143c88403012a1d541bb82e30ca63bec1ae8691014a06f405c8a8f013e41bc61b8819163902e60d488cd1e86034c09b86b31c4902964b0895908823d0c4b1407180da0d0c03883ab014a4574047804f0b5e052c92440a5890201c41d583430b260c6407d83c3078a05fc05285a300fe125c201802302224922052c3430902164c03880fb078605fc1d5831906de09840bd849708060e443c8835680e312041a1806d0632000406a8353068a03ec13e8011001e015424b406d89020c6403683a30686000406a83b101fa03ec2dd9115031d01b61d1815b009e0c6485985bb024a059c0b483570902004c043800101aa063c13e902d057a0dcc1d783ff05c640043c88377064e0cac77d825d119d004e18c8071015e057c0e2801309020e8c1a1800101aa108c0b3827c8027057c038843302420874316801304ed01a61a59214802701b4034815f043a1864316831904320b5c05c80af00e2065421980bd00261cf41cd80a5090e069c25e8fbf0dca207c3e48a77069606e2009c0b90a7202f4036806902be087431681c5015e01c40098195086604840958149029608a40a9837907b62fe47ee8bfc82a70584036815f043a189c257824d02a508a630c874f04320c6481a926b04ca1424243839a80db01a40af821d0c5a071405c80af00e2004c0ca84330242021c08a81a5025601b411480bd06f249ac7cb422992c2082429c891d087a270a036c53907b629ca034c31902be086416b821d0ec601b4142806d043a1d3c0af8013017e09f47cb8069056501b610e874f02be022c91880bf00da0b0c1e283a720ea01a210ec15f08660c6410c82d7015e01c43c8407592c625544b2807512b5080e10c817b1fe1071618c815f04320b5c057807108661d743c8415f82be10cc53481210866057c4aa815f00e210cc53880b90866057c2078a76835306a44ac844f151d06a6221844112c1057e05c80710c0a057c0d480e304821f6c44c82bb156e103c55f40e386ce23ac07141a982be02e403881a9151e3f7454a41a982be02e4057807103522af42078ab483530c6411e82d70eba057c05c80710026065430281a9038a044c19081e584be08220e2c45b20d619ba0d4c15f01720d9c1cc887a82bf01c4090895912c218148b88966817302e40ca8a0882a7086418c84b90206105c21383a702fe14241328c4282830c6440e82a881f70f1c0b080be81ab0c640e981a51081031e1b1896881730ca40ca8121129601c40ca8a0306d218140a940af80e2065421986050632061c05780b9018e2be458f8b2706d2054a063c0b90632061c55f8375017202bc18c818700e218140a98ab6817302bc0388433018e03ec05c80d5255503ee06380af08660e5c53b40c7832a28241948195002618141a6921506d2207c410815f1f72226427085170a2a1d5c82b89fd13f61a9c37283a3040a1d0a05ccfdd14e102be18c818700e210cc090808992c225944aa922d12cd01d61b3808880e301c40b080370066022c7cb4033809e00cc1b7407180260c640388683017e09f405783050902000421180751fdd02be94b8f970566000403440718bd61a1403840758632004415984ad040501c605f801306320d5c16b833b080241c40b6814b00bb08041348eaa8027004c02e85eb02d6058c02e823300260c6405f858f078a05fc03883a70ad241d40e2407182d6017418d81630466004c1848273016e18dc384868500e10176009816302d205ac18c808700ba01d41af8351252d01d613e80bf016e0c6403a830506de12041a1835700b6028c2dd86c50abe125a03ac319252e1a1419d405d8d06004e219812100ba004c4b0860512aa0f844b340138632004c10c82d702c605ac21981fd00da0b6202ec1fd02d20c64009821905ae01743ae83430ec618b43a7816302d6065409080bf082e109c1888d7700da0a0413e8f0524d601d4468838d002a03646d280d31bae1c5c2784075860e0fea036c0bf0e9e0c6411983a7078a0b0c83a870e80bb10cc18d8319002608643c882d6802b39d41488d9c8027058c0b482ed032a10cc09083190026061c1a8830d062a005402e8a4b14e206bc54d87c7156d017602e80fb0651017618e88211132136418e881f1f7e069a00ac95912c2259c4aa8369002a2592009c16302d205ac0ca81210632004c11e82d70eba1d8c1a1805d00ea163c1dd8011046601b44438229090e12ec0f2882b24d602e419a8c4304ba25644b081cf08823552036c121086606540b5816902c6004c18c823d05ae1d8c3ae834300ba08cc2c783bb004a41c403a81fd0c660c2418885710bee1c2493580af028206a4104806d018e08747158e250cca38d210ec26d043a3ed417f40c781a60d6c705406d80da09640698e090cca381a036c0c7026e1ab403642598b0a09646fc8d8d1bfe10246fe425989220a7c5d241a988b6027c16580d303523892057c9610412258c4b38955015e2542119c73d246105065478a4b013e110c0a041a980b2380202ec23d00b904560e981a50229004e188863504be06540b581210b1e05a412c8343077649ac00991270c5e17ec67b859902fe18d40b182ed086618140988233035225644b088b3129e11043218f8c83530c6462182cd06c2) (ReplayFast.packedGroup 6 0x282038c0cd10660e1a001c061073e01040ad80bf078a48c40098319000608641d2817f0406008c08e8179084a07ac038400380c20e7c2198017008248c483883bb0aca028c00181d10cb9000e1cf8433016e004c001868e814701841cf8433002e0286838805d017d00ee46b83d0806305d41ef82fe805b10cc0b5803b024a00b409080cd00720d7c17d800902ae17a4134874501a21b941bf80c30c3a459c0c2402d8242094c0b08061024200e401d802d02ce05ac10c81950ad6158c09080311f8a035406888450bb6097c16d8630806302040ca8243006e158c1dc856b0062109c051848501420f02051c02310c64114318832b04f100c61c98081069e090c2de85b50b5e048403583d702a2258404c85c704be07cc776820901a6480c1f782210436087c525836101ca0a6414a87c31a4a349c3cc402d824200e4121816702d600b4051815f0061028e01b917d04463f841dc82b902a900c6090803904861c440b3816b069e048401c82bf048607fc0f980d30062028639485da806300c438980a0805b00ec0908039048600dc7cb84270b1e057c161871105c600b408285fb208a0c8a016c2bf069e00ec2138347005a00dc7cb8219032a048438980d1242e07fc14381f301a6028c24980a184560164050819c8147090c05185da82bf120c34c83c08077048401b802f11e2424443083b7086608bc1ea85630d9a00ec174803902ce05840b5874702ae068c0aac0d30106292c7ff815187ae0f4c3308f6109463b62028c59d0b923b6c028408381063d12077c63f0c8628ea022c045058e03ba022c04500f603bc17e8f6281df011403d8dcb052e374a03dc04500f60b241638f7680f70b246f3405f882a09aa022c15100be01ec0aa8199205a3cd410c804502420bf47c0841302be03bc0d381f70496129477241a78b52011424f83190a1212b477282cf00a21fd4599884d220a169c75091611f2906660a8805f00f601142d891212072455c007889106e6104c0c98357219a0be400b4193863209241ff85e305c5054602f807b008a1bfc18c81510326004400783cd00aa158c1d98497061d01ee6b0858b00f50086279802082ab017c6ee858b0b62055433883b682ab08642d8858b18be01148909039057a0c640078d9f07720dcc2098dd305ae0814424842f1bc1017e022829118be04841468dd300be378c8b08da7031e0864209815f205a03bc6de8155093e0c6428484ad0e9236ba0c7c5930f420edc008800f0dfe01541fb405f851a374c62f804500be03bc006c00d02be05ce2dd84a702a20f34007819282bf086420983fc80bf0a346e9812118be0114349805f0432104c8168dbd02aa127c18c8509095a054c6d74155849607dc2528dae80bf1c8462f804510c236d436c848d00be369c37f831902a1054e38a80f882a30fc43cf414187960f242b182f4827f055c08f413b96ce2ce43348bd6823f047c17e82c71ed5047e6e782971bb50466182821922d503e6349834080e70b24009813f023e19fc164814100e6106c09081a301f23d941638dd481f304fc08f80730cfe04ec12f8121081a0b9407c4073827e0b240a08fef004a4a5c246825b10c2047c2c381190cfe1c4c39d87350242068c069816d032a250415f80731ece0b1c6eb40738f46028403986930545050609f811f0b0e046433f82c90242068c2068161048504fe1648095024b0184841411f91e2075a08cc67f0b49025604a81732071025608b86ff0002120418c830504fa14241f383b7127a003c04a411783160ecc01783b50ac619c405f411182aa0c2c4ac40d5832a015a05cc4330071027654c8a34813319dc4b0408985c615f408c40838f460e52030c08b0102020c0b08061103a0f341b781e680c30204041808b011202e408883190aea07248cf82c9043205840b58167032a10cc090804f04463f843b3806110c6097c06840618e8e0ae4030815d022e231c7f588b28113020406a81110116021c041816102d6059c0ca8433024201ac18c8013023e013c25f83c70132088c1dc917d1fc2155401182b9013a02a437e8fff030e0f4c0308089037229c42188955060e0f5c115866109223a6a044c4330242022441187c502aa039208fc08b000202042ba808302c2059c1e681bf03cd0356088808b010e02040418161063206641af82e100760ee42b180d48223022c0418167032502e60b080b881fb0a7406540d5879a0f3a05cc48902820262052c28b12a901b670b87271c5900ee18c830509020d5c21981670552005c65f80a2806700cc7e483ba806706ec2c58200802f005c036868906ad005e00b848101f601b405b80a50076058401940a58632058c85985bb24920c0483e403b802e164c24d848101f601b4182831902da052409f814b096e00ec0028f17008603f40bd83450a120f0c20182e30d8a01c204bd18d116d0256182834504fa0044450403b8902005c24d816d029601b402e80fa802f120407d806d0686081c169816902ce005c1d183af010e01c200bc34302ce120407d80170ae60f1413e8150802f0d0c0ad848101f60c6485985bb02ce05a4169820700da02dc182801702f60f341d4817f1e0a100c171803b00e3017413981c080db1204182831900da01c40b3815b024a42cc02785bb012a000406a827d031e3c141f2830e812b01c40ad804f0632)) (q (ReplayFast.packedGroup 6 0xb8c45284da812305fc1d28000811b12940a940898242000c0d4408180ce06540ac401999b6006488c407594d227ec54a88eb0d72247c1c540718b62074a036c63502460644710405d81de23fa02dc2dd07ea20cc0b6403f800611da01bc00301ed004e04a80be801714e4593400981ae030c06b806d0c39000e00980090bce055c001808b006e00fc18d82730e8a0934892816d2316060a004c05d0016065421989f7086629dc02d80090dd2436202ec00b086629ca005c013073e002c05683370386022c2f58037003601741008d770356214c019405d8016017402d8009066e0d2c0ca80d705da0c240d78269070a076440f8fbf21c22b2c5928add0c26200a02ec00b00b6002419b81950696082410a83211411002e02d800900ba002c03886e91ca2459c05d8269147101c6038834d157501c602e805b001202f48fa400b91e6017402d8009001609a451d405d80b606544888a09042a281202dc003086600be0908038801304844b38009002617ac219802f02ae0c6c3a286e522ce2552017c05b005e258a02dc013074606544ac894b00120dd44b1892b04e60822004c00912c901562198954806f004c1cf808b098100262198009006e09ec15b4037886a00be264895a802700bc3458012805f000c00982e10dfe048400180b903ae00bc001801305c200dc43083b70b260c9409082c902c2059c0b5814305be091415c829305362932017c00302ae00bc18d8745094e075a017c16b02ae004c1708747006e3c52009c013005a004c0ab8003005e448408f402f8026055c00180bf094e04d2009c003002600bc0b5816300b6448402a83cb07923c3c37f800f0d1e0bac7cb805d026501560018013086600bc176819502d605a402d912100aa070c0b186850aaa05041e483c100bb464432b4055824200e40398861008a01741398055041201c42b0838c80e30824090807100ea0d2c8fa835903f62c2a03acbe515e239445f4405d80e601140e1812104e6089202dc02f02d6047c017816b0d1202fa017c433005e000c66a83cb0792448484181f7001e158c139820102da0ee40938d76805f000c0908039005e016c05f8161045a0a34121405b805e02fc01b8003064a0ee401780bf03e6016c01780bf0102004c001870b020a051420b803700460654090805d024e324404d826901a1017602d802f017e020400980030e1604140a282eb029a1a1404881670781016e02d8003024200e413982e5026d00be00181210072004c2c586890d0609a40748195060a38fc16b91e704d60444018802e80b7004c02981ff07120a5c1468e1a80a7014c70c82c71b25014e17e82971b2100be02d81a0802f019c8294013805e004c00b805d0232192409081952082014a036d1670471014e0908003049606541bf812104d2014a02ec1ff005d016e090805385ca0762018c15f01e900be00980bf0d12004c08f4017802600b409f4013800609cc0908730800709cc001802f05c2014c18c833b05f2005c8be80610432004c0438031108a155402d800f00da058c03a903900b901d6001802f05c2004c029831900c20cec17c80170062155434480fa80db0c640c6405b810e0c641dc82610dfa12f2018c121007a4b1c44883b92266075a017c003006200ba02ac443013e0e32018c0550006021c090807500b610cc044800100da00c4136408980ea10cc001800100b604841048959032a021c4a5806d046e02944a9406d8006048403a805b016a120402a8053010e0c6404480a12166099c0b1806c80ab000c02a80750592045a03ac2f900a61a3400b405580a6048403a805b026e015202dc30506ae1204001886100a6021c0908319041a028c1e0830f02b6158c25d90b300b60f340b980b1065a0232051c31909020c14106835710c245842c9834522be0044046832d065e063c0f18275037d015603a8121016a0224051800322c21204029808706320154050805b02c6095a02ac481000645841a2800f00220c6485981dd02c6015412b8c8f092d028e001848100a6021c18c80c501420774647818e814345841a28011249215ac2dd85af080a125c63d82a5190102260308481000621840438319078209ac0ad816900ba12ea03ac003005f0ecc2b183b5001e0f34001818b005e075a038c0db01ba0e3a029c1570006014c03085e902c61d1412681d680a7018418d816d02ae000c8b0803e8007000c18d800302c60e7c219816900ea014c1b280a100e20222050c433032a01c44fb408994d629d405e8a7314ee1f243eb83030fb60c0444c8e5f147d01c61cf80b7032a000c219816302d201d4029807105da0402038c2ed13fa281c504836925022812029c433073e000c0b1816900ea0bb40ca8121016e01c4186896712aa0da402988d913f9014e1ba805280eb0d4400b407180060c6c1cf8121016e10cc0ca895b00ea01c2001c5eb000501c64b9896b018e25c2029c96305e2256a001c061073e02fc001816d0296014c044807100860172044c39f017e165c02e407186320e7c219833307760b5c0ab801680a70e7c03080bf095a48c418c83a7074a09840bf820280070e7c03080bf078a48c40ca8121016e004c18c843302b601040388017000613fc28085030122122424384ab00a6008c1ce80c901420e942aa80a9011208d475582a103b2059409d40a1873e) (q (ReplayFast.packedGroup 6 0x328a064c0390845031e6218028818b00e485c40c38242411a05fc0391d1d02f605e80288177116c01440b5824202d205cc0030ca502de00186348167036401440b180721422056c00314e102a6001812104fd029e2278028814b000c32c40a380720b5a050c0291bbe39fc06c8e2c8057048401c900b0055027604180030132280c0e580288133097c00181128127000c501408d8a2a11f2041c433000629c421989f714ee01f67ee802880f7000c5018a0702362822013c02703ad01de011886301260f7202ac03905ee0032014c19500ee015412f802880ab0154001812107c6258203bc12112cd015609080548053048401440719ed20bf46e6406b82fa0f62020c4330081017e12f8d76804308f40104059835a020a00cc4ab0031015e1f5819a80a30c4c070404f800604c2025c23d1401010600181b0807f00e428086b502fd00e6219812100060bec01f8041063200e4502894b13ee282450186e920be113c3b988ad0e4e4b5a020c03f00060bec4fb8a0914063ed41a48911014e27ca01fc121007e01040678319000600e417d804b013243843f088ab013901360b082128097012c7ee803e8097048401f8041109d00fe09082fb0082033c293861d0302000c01f8955039e07e44cd403f82420bec02080030cb2034451d803f15710106020804b06ce29da025c12106320104001803909ee259c53b80bd21f60e5c8fa87e1157e0d244558129036a029c55084c915790106090804112aa012c40f8c8903c9012e0908041000625841ba92e880833f740018a7100960abc020404b86ea43ec7df881f2556000c55b40418082048418c803908fe0dd43a681710006149c87d832104121f8c4d984eb151d01060908319000600e454d80bd0642394410483bf156900fe1539072806304844fd8a6901c62562015d0350a1100a6427894a804f0b240b0800c803b0c1465f401b91e61f24488400d8242003400d801d02ce00b403080b92106128c013837b0062088a013cf6b051a3dca00ec00d233e0ad4030824b054e05ac0b3803f0826420c00e833f03c21234000801b05ca128c0ea8d491d323c9c04f80fd1ef900760068061007e420c209919f056a092c153816b02ce000400d802703de128c00e8d49013e3df2013c001094635247818e99013e01640ae401d80360b5417284a303aa3c9c00e8f02801b0034007c11f0056003c7c382fd1bbd003e148828d1bb50036013800f06fa00a4000800c8053319c1488d68801f009c090801b0082129405c8319097e42cc19f861700fa01ec0148fe1001e40b46d9804b1bbe36fc168857b0e360142025c2911e2638b479b85830442041a014c041094a050c01440419bda0a447d04029a05a00a41488f3701f23e7a014cddf1bd602346df4027804e0ef400181210036128c05c8115097e013c399819e804f000c090801b004e00a402080431d323c0c026843300720dec02581a4809b006c08a84bf00971cac02c8f7c8053009c007903a804f000c090858b21221074199802700e204540d2837b0495009e448848d0b160ccc848841d0242000400d8713004e3524027824b06f61cac0968f7d03d207d41538f271e06017c40280ca804f42442c583331122107420991630b86000c21d81210002450c8a791210632099c240837310ce04b4380817723be347c44082c512c218ec4dc864f12d1006e6758ce700363b8c001802705ba00a4774804b1dae16c481d80712242003c18c819320ba2242025c01b1dc6009c16e804b058e36c2025c02903fe3ba2014c01b1dc6009c16e82a505223b5c6d8806107d9009e0138db100363b8c1fa8056804f01ac03b80271d5e07c40b6402780963ba400d8ee300d6028c03b8433004e1b940b682ed1d1600a476b804d0b3e015c6748ce50afe25b400f87210f5e202477a8eb51d7e0cf424f90c080ef012c774801b1dc601ac0518ed710663bd4390807712da3aba03bc04b1dd2006c771806b014620cc77a8ed710f2012c774801b1dc60cfc246886d206e082c0f88ec880af012c77482a505223b5c1b88db08097006c77180030242012c23b40279dae0484013404b80360fcc77140279dee12fc25080388037000c00d81210351006e00d8027052e3b5a013c027003610ec015d0392242003c1ab8890804f006c1468ee88037086421d80a105ee0bec052802b003636c41f68ed7085a392c0768fc512ba128477b842b1de2009c02b8844804f16d4001902e8037101c05083a305ee0bec052802b1dd213e410c843b00d602fc8928ebf0096006c7018429004e1efc3d787b30cb6210c45d820f0c86197c4158ef080371684035912700363bbc745857b0cce0dac736402b887602a477880771b6200ac05f407787da3b5c03b80d7194502a62178e4b1c7e093c11d8ebf015236c41f6842b1dad02a6774843b00d6037c5d680bf1c06006c74540a587d63b5c052816f01420fac76b81210432092c2508ef7000617b43f840a588563bc203bc42d1c9500ae06e80771c95006e0518db11dc60a3c0b48ec9014a3afc00d81df05ee3abc07388331c963bd406e8047005502960b48ec90242000c6d88ee303520a3c05084271dde15ec33380b312c23bdc06e82471c95028e6d883e90521028618c82f6813f3a3c2c98509092e1faa04dcdd90942371a047c08f03da4ab42aa40958432) (ReplayFast.packedGroup 6 0x1950866000c4fb80030002001c0048369000a024c032871d0639001e001800906d2207c7dc8ed101250016001843313ee0024002800b001a00243ba88a9100e0004001800d07160c7c18e82f3001204e4034891113e627d400380d113e100361b480088017000c0ed8003103e3ee43ba8a088013000c50440058c7e0272001c005014e05f4005800900fa000c71f80a5032e28ea005c00500fa10cc53b400981da0792002c17d086602b407680990411000e05e817d1c7e029402e82c91ced00060ca809d0002000c05e879c80072814000c021001a000439d872f0006001405780090bda455c0474009897e0dbc1f5819e800b020c04e8021001a00043978005070600bc00482430bda4482004c083013a0e0c010800d00021cec39a872f000a05840ad85ed005e005c04d81f503d2034c02c82c700e23cec4498f1c800b17b419c4003800217b400680010e5e00840418383013a0ce4001806102c203ac121802e8007020c04e8021001a000439d872f0e6a01cc022833901ee0e0c430858b031609ac06992c3068608bc02c802f00ae293c04d8053069a182405991f515c500060068021013a000c0008005005a004a002c02d06360b040eb827d000a00243a180191df212540b6400989fe45841318028800b09f419c80390192036c1ff8063071a005405988cd0b6e02e2001c00d0582008407b808307060024095816302c2056c1fc8067000600bc008800b07460e94007814f000a03e4011824d224a04f40868041030606bc353801b04be0d2c0dc881f10423efc7dc889921320ab404689fc800b00140848182801f043c007400b87060b040b1816102b60044001802f07f204ac00e8081021e002c1dd8b6f03110076160816302c2056c008800307f2019c07b813d004605ec00e84ff0a02003c06c804d0e8500761fc8067070600bc095803b001703dc00e800a8023000c1fc806701ee00441d5803d074e0eb41e8856b0b7610140708041018e03c4062400f839a122c34d80408017003c03d83670015003e1c18030801742647df881f07160d241a68a4e80070fe403380f7015e12b491884b70082164c0bf802b001e000c2b886bd0776004401e8405018e02fa001c59302fe003c04486a7029606bc09582e3003e0eac01e80430dc240f41a5800300d6138429d92830015007e130807f012d003e1d380f904c1002600682c1004203dc0418383013a0c6c045816d07f20acc004800f015e03bc1e2823301120e8c1d2801f01220b8c05480cd07fe0bbc0738f050c06010412a8034801f0c6c1fc80bb056605b407b8383001e0e8c1d28025004e1b8415891250305009e1d283a30e86040c388809105c60ffc07380d704e23a940544025870600bc01386bf00a21d0c1a586e50df610840d780251411009e2b6927107a1009629a88f300d604bc532400f870620cc3a186e500e9002604183830042022c04e8009001d007e1d2809100ee025420c80e2801f00bc11983f9078a03bc057831b056605b407b800f030608fc2cb80ab05c601fc00d805f05de4644019877b04aa454a00dc0ff0151003e0ef800f009e13b2007c24f04a22334406821710961ee400f8049008e391a004c0830042022c006831b07f2127c0b680f7070644940c1800500120104173918b00de3bfc12f8227070100261c186e5001e017c004801b084247d4504400f800a0e0c0db82ab069602a404281b90842207c7df80df14110036010800f001a028c01285e1066607f4159402581460864074831b05662dbc3a3400f8042058c0b0800f004a17b4051821901d20db425b8744804b028c10c80e9001e00941b687450b7644da012c5ed001d0086041809d004a0b2416e838300aa0584013831b0bc6056c00082b50876107c20e8413006e012c01087410b5e035421b9153042202a2010c413083a0c6c06c833f0bb2178c010803e80970b240bd9103019d00fe05f80dd05c632448a940378b8618ec740831b0bc6000402a80cb019e00dc3a08029010e02940dc825f069500de058810f0b5a12bc0e680d5076217fc8228023028e0392013c31b0592009c77c8744804b0b2401b802501960fd41f9831b25aa24bc02d8355226a1d4c2fe81831196010c06c80c3019d009601b83f30592020c1c1809d00da0094017831b0e8a1b941c1803f069602d421080f51c5a38cc3308e36807f097c0258e3f00123a1474186611cfd0096041806d006e0c6c1fa83f307d20b2415a809d0e8e1d1402d859307420524257803f116e00ac1308025007a028416880f30cc215ec44a8f7880db00dc1fa83f307d20b2415a858f018201b401f831b0e8e1d140d9805b0bf20524257802b019e02c2036c2c9063600dc1fa83f30e8e1d14804805b00f20e0c03680a90462060a036c74704be060c46580b70dae35da01cc0390dcd018e0908062805300e404f4003800604840364009801200a207cc0390405025e01c809681ef00e40c340f5824209b2079d26d005103be01c824881db0c8401440e980720c5a02ec00300b9039e01c810a81cb000c41e40e380722392070c12124d5037e120802880cb019401440dd807203ca06dc0390849036601c849681af00e414440d5807209ba068d1690051033e8ef8028819b04840e340cb8242)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31824 : (runProg 6 (evenMask 217) (s31824,get4 s31824 0) p31824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h76 h78 h80 h84 h88 h98 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3534,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1039 84),(R (R Z5068 u14 14) u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1906 109),Z5757,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2726 113),Z6924,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3830,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1254,(R (R Z5153 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z6078,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2878,Z7165,Z2878,Z2878⟩⟩,⟨⟨Z406,Z4326,Z406,Z406⟩,⟨(R u76 Z1442 76),Z5278,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2323 109),Z6392,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3035,Z7537,Z3035,Z3035⟩⟩,⟨⟨(R Z748 u16 16),Z4809,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1604 u127 127),Z5555,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2527 49),Z6696,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3303,Z7803,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R Z5100 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1966,(R Z5813 u127 127),Z1966,Z1966⟩,⟨Z2772,Z7011,Z2772,Z2772⟩⟩,⟨⟨(R Z268 u14 14),Z3879,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1337,(R (R (R Z5177 u14 14) u78 78) u127 127),Z1337,Z1337⟩,⟨(R u44 Z2197 44),Z6136,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2934 113),Z7278,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z495,Z4462,Z495,Z495⟩,⟨(R u29 Z1474 29),(R Z5309 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),(R Z6448 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u44 Z3066 44),Z7600,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4828,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5615,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6745,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3324,(R Z7842 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3688,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1165,(R (R Z5117 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u39 Z2033 39),Z5942,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2796,Z7055,Z2796,Z2796⟩⟩,⟨⟨Z314,(R (R Z4122 u14 14) u78 78),Z314,Z314⟩,⟨Z1362,Z5208,Z1362,Z1362⟩,⟨(R Z2240 u108 108),Z6220,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2978,Z7344,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z543 76),Z4602,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1497 93),Z5466,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6584,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3101 u108 108),(R Z7704 u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z934,Z4856,Z934,Z934⟩,⟨Z1789,(R Z5662 u127 127),Z1789,Z1789⟩,⟨Z2626,Z6831,Z2626,Z2626⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1229 88),(R (R Z5135 u14 14) u78 78),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2049,Z6016,Z2049,Z2049⟩,⟨Z2841,Z7120,Z2841,Z2841⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4163 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1407,(R Z5234 u127 127),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6284,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2997,Z7375,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4764 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1553,Z5521,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6656,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3198,Z7770,Z3198,Z3198⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4888 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u44 Z1835 44),Z5719,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2668,Z6874,Z2668,Z2668⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3542,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5072 u14 14) u78 78) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R Z5778 u127 127),Z1940,Z1940⟩,⟨Z2748,Z6955,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z185 76),Z3849,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1286 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6088,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2884 88),Z7180,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4378,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5283,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2328 109),Z6408,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3047 u127 127),Z7542,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u80 Z758 80),Z4813,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5585 u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6708 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3307,Z7809,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1125 88),(R (R Z5104 u14 14) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1974,Z5844,Z1974,Z1974⟩,⟨Z2778,(R Z7015 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z283,Z3884,Z283,Z283⟩,⟨Z1349,(R (R Z5181 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2209,Z6150,Z2209,Z2209⟩,⟨Z2958,Z7311,Z2958,Z2958⟩⟩,⟨⟨(R Z510 u78 78),Z4514,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1485 93),Z5421,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z6504,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3079,Z7606,Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4835,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1752 98),Z5623,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2590 49),(R Z6763 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3337,(R Z7848 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3729,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1172 u24 24),(R (R Z5122 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2037 39),Z5960,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u39 Z2803 39),Z7066,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z343,(R (R Z4134 u14 14) u78 78),Z343,Z343⟩,⟨Z1370,Z5218,Z1370,Z1370⟩,⟨(R u44 Z2245 44),Z6240,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2984,(R Z7352 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z547 76),Z4711,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1501 29),(R Z5472 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2470 80),(R Z6598 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3105,(R Z7711 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z957 u20 20),Z4862,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5671 u127 127),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2650 u20 20),Z6850,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z5139 u14 14) u78 78),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2068,(R Z6028 u64 64),Z2068,Z2068⟩,⟨(R (R Z2862 u24 24) u64 64),Z7137,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4171 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1411,Z5245,Z1411,Z1411⟩,⟨(R u45 Z2303 45),(R Z6291 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3005,(R Z7387 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4772,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5531 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),(R Z6670 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3206,Z7774,Z3206,Z3206⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4901,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u98 Z1845 98),(R Z5724 u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u84 Z2672 84),(R Z6880 u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1950 u34 34),(R Z5788 u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2756,Z6984,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1304,(R (R Z5162 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u44 Z2152 44),(R Z6100 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2893,Z7240,Z2893,Z2893⟩⟩,⟨⟨Z455,Z4422,Z455,Z455⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5296,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2332 45),Z6420,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3051 u127 127),Z7554,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4817,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5599,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2555 113),Z6722,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3312 u127 127),(R Z7816 u64 64),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1134 88),(R (R Z5109 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u39 Z1996 39),Z5853,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2782,Z7029,Z2782,Z2782⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z3979 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1353,(R (R Z5185 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2232,Z6172,Z2232,Z2232⟩,⟨Z2965,Z7323,Z2965,Z2965⟩⟩,⟨⟨(R Z533 u12 12),Z4539,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),Z5433,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6520,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3085,Z7610,Z3085,Z3085⟩⟩,⟨⟨(R Z905 u20 20),Z4842,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u98 Z1756 98),(R Z5637 u127 127),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2604 113),(R Z6778 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1181 88),(R (R (R Z5126 u14 14) u78 78) u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2041,Z5988,Z2041,Z2041⟩,⟨Z2820,Z7096,Z2820,Z2820⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4143 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1383,Z5223,Z1383,Z1383⟩,⟨(R u44 Z2253 44),Z6257,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2988,Z7366,Z2988,Z2988⟩⟩,⟨⟨Z554,(R (R Z4755 u14 14) u78 78),Z554,Z554⟩,⟨(R u29 Z1507 29),Z5490,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2481 80),Z6610,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7722 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z967 84),Z4869,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5702,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2654 u20 20),Z6857,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3418⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3800,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R (R Z5144 u14 14) u78 78),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z2075,Z6040,Z2075,Z2075⟩,⟨Z2867,Z7143,Z2867,Z2867⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R (R Z4179 u14 14) u78 78),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1417,Z5259,Z1417,Z1417⟩,⟨(R u109 Z2315 109),Z6366,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3012,(R Z7394 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4781,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z5538,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6678,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3229,Z7785,Z3229,Z3229⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z5059 u14 14) u78 78),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1854,(R Z5737 u127 127),Z1854,Z1854⟩,⟨Z2681,Z6895,Z2681,Z2681⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R (R Z5096 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u98 Z1957 98),Z5803,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2768,Z7001,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,(R (R Z5173 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u98 Z2180 98),Z6118,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u113 Z2921 113),(R Z7264 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4450,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1458 76),(R Z5302 u127 127),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2356 109),Z6436,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3056,Z7580,Z3056,Z3056⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4824,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u80 Z1651 80),Z5611,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2575,Z6734,Z2575,Z2575⟩,⟨Z3317,Z7837,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3679,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,(R (R Z5113 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u39 Z2002 39),Z5874,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2786,(R Z7035 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z300,Z4006,Z300,Z300⟩,⟨Z1357,(R (R (R Z5189 u14 14) u78 78) u127 127),Z1357,Z1357⟩,⟨(R Z2236 u108 108),Z6200,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2972,Z7328,Z2972,Z2972⟩⟩,⟨⟨(R Z537 u12 12),Z4574,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1493 93),Z5451,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6532 u64 64),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3093,Z7625,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z923 84),(R Z4848 u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5650,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2614 113),(R Z6805 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,(R (R Z5131 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2045,Z6006,Z2045,Z2045⟩,⟨(R (R Z2837 u103 103) u127 127),Z7102,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z354,(R (R Z4151 u14 14) u78 78),Z354,Z354⟩,⟨Z1396,Z5230,Z1396,Z1396⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6272,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2993,Z7371,Z2993,Z2993⟩⟩,⟨⟨Z564,(R (R Z4759 u14 14) u78 78),Z564,Z564⟩,⟨(R u93 Z1531 93),Z5503,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),Z6624,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3181 u64 64),(R Z7729 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z979,(R Z4875 u127 127),Z979,Z979⟩,⟨Z1825,Z5710,Z1825,Z1825⟩,⟨(R u84 Z2663 84),Z6861,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3823,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R Z5148 u14 14) u78 78),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R Z2080 u103 103),Z6060,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u88 Z2873 88),Z7149,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u80 Z394 80),(R (R (R Z4187 u14 14) u78 78) u127 127),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5266,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2319 109),Z6380,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3028,Z7493,Z3028,Z3028⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4800,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5545,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6683,Z2522,Z2522⟩,⟨(R Z3235 u64 64),(R Z7793 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z5063 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1869 u108 108),Z5747,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2713 113),Z6901,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1044 29),(R (R Z5069 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),Z5758,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,(R Z6931 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3843,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u29 Z1255 29),(R (R Z5154 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z6080,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u88 Z2879 88),(R Z7166 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u1 Z408 1),Z4362,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1443,Z5279,Z1443,Z1443⟩,⟨(R u109 Z2324 109),Z6396,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3041,(R Z7538 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z750,Z4810,Z750,Z750⟩,⟨Z1606,Z5569,Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R Z6700 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3304,Z7804,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3617,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1117 u24 24),(R (R (R Z5101 u14 14) u78 78) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u98 Z1967 98),(R Z5815 u127 127),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2774,Z7012,Z2774,Z2774⟩⟩,⟨⟨(R Z269 u14 14),Z3880,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1341,(R (R Z5178 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u44 Z2198 44),Z6138,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2939 113),(R Z7282 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4474,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1475 29),Z5310,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2363 109),Z6500,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3067,Z7601,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4829,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1749 98),(R Z5616 u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2586 49),(R Z6747 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3326,Z7843,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3691,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1166,(R (R Z5118 u14 14) u78 78),Z1166,Z1166⟩,⟨(R u39 Z2034 39),Z5954,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u39 Z2797 39),Z7057,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4123 u14 14) u78 78),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1365,Z5213,Z1365,Z1365⟩,⟨Z2241,Z6224,Z2241,Z2241⟩,⟨Z2979,Z7345,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z544 76),Z4605,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1498 93),Z5468,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6588,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨(R Z3102 u108 108),Z7706,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z936,(R Z4858 u127 127),Z936,Z936⟩,⟨Z1799,Z5668,Z1799,Z1799⟩,⟨Z2628,Z6837,Z2628,Z2628⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1231 88),(R (R Z5136 u14 14) u78 78),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2050,Z6020,Z2050,Z2050⟩,⟨Z2843,Z7125,Z2843,Z2843⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4166 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1408,Z5238,Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6288,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2998,(R Z7376 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4765 u14 14) u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1554 29),Z5522,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z6660,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3199,Z7771,Z3199,Z3199⟩⟩,⟨⟨(R u84 Z1019 84),Z4898,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u44 Z1836 44),Z5721,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u84 Z2669 84),Z6875,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1076 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u34 34),(R Z5782 u127 127),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2749,Z6956,Z2749,Z2749⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3854,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1287 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u97 97),Z6092,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u88 Z2885 88),(R Z7187 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u65 Z441 65),Z4402,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1448 84),(R Z5284 u127 127),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2329,Z6414,Z2329,Z2329⟩,⟨(R Z3048 u127 127),Z7543,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u80 Z759 80),Z4814,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5588,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6712 u64 64),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3308,Z7810,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R (R Z5105 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u39 Z1983 39),Z5845,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2779,Z7024,Z2779,Z2779⟩⟩,⟨⟨Z289,Z3885,Z289,Z289⟩,⟨Z1350,(R (R (R Z5182 u14 14) u78 78) u127 127),Z1350,Z1350⟩,⟨Z2229,Z6164,Z2229,Z2229⟩,⟨Z2959,Z7312,Z2959,Z2959⟩⟩,⟨⟨Z512,Z4515,Z512,Z512⟩,⟨(R u93 Z1486 93),Z5422,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6512,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3080,Z7607,Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4836,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1753 98),(R Z5624 u127 127),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2591 49),Z6766,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3339,(R Z7852 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3732,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1173 u24 24),(R (R Z5123 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z2038 39),Z5968,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u39 Z2807 39),(R Z7067 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z347,(R (R Z4135 u14 14) u78 78),Z347,Z347⟩,⟨Z1375,Z5219,Z1375,Z1375⟩,⟨(R u44 Z2247 44),Z6242,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2985,Z7362,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4751 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1502 29),Z5475,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2471 80),(R Z6600 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7719,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z958 u20 20),Z4864,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5676,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2651 u20 20),Z6851,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3412⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨(R u88 Z1236 88),(R (R Z5141 u14 14) u78 78),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2069,Z6030,Z2069,Z2069⟩,⟨(R (R Z2864 u24 24) u64 64),Z7139,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z383,(R (R Z4174 u14 14) u78 78),Z383,Z383⟩,⟨Z1412,Z5256,Z1412,Z1412⟩,⟨(R u45 Z2312 45),(R Z6292 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3006,Z7389,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4773,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1564 29),Z5532,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),(R Z6672 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3207,(R Z7775 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4902 u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u98 Z1847 98),Z5734,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u84 Z2673 84),(R Z6882 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1088 93),(R (R Z5092 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u98 Z1951 98),Z5798,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2757,Z6986,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R (R Z5163 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u98 Z2170 98),Z6104,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u49 Z2895 49),Z7246,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4426,Z459,Z459⟩,⟨(R u84 Z1454 84),(R Z5297 u127 127),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2334 45),Z6428,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3052,(R Z7556 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4819,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5601,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6723,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨(R Z3313 u127 127),(R Z7817 u64 64),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1136 88),(R (R Z5110 u14 14) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u39 Z1998 39),(R Z5861 u127 127),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2783,(R Z7030 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z296,Z3982,Z296,Z296⟩,⟨Z1354,(R (R (R Z5186 u14 14) u78 78) u127 127),Z1354,Z1354⟩,⟨Z2233,Z6180,Z2233,Z2233⟩,⟨Z2968,Z7324,Z2968,Z2968⟩⟩,⟨⟨(R Z534 u12 12),(R Z4550 u127 127),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),Z5441,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6524,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3087,(R Z7611 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R Z906 u20 20),Z4843,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5644,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2605 113),Z6798,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1182 88),(R (R Z5127 u14 14) u78 78),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2042,Z5996,Z2042,Z2042⟩,⟨(R (R Z2834 u103 103) u127 127),Z7098,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4146 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1386,Z5224,Z1386,Z1386⟩,⟨(R u44 Z2254 44),Z6260,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2989,Z7367,Z2989,Z2989⟩⟩,⟨⟨Z555,(R (R Z4756 u14 14) u78 78),Z555,Z555⟩,⟨(R u29 Z1509 29),Z5492,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2482 u108 108),Z6612,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7725,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z969 84),Z4872,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1818,(R Z5704 u127 127),Z1818,Z1818⟩,⟨Z2659,Z6858,Z2659,Z2659⟩,Z3422⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3811,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5145 u14 14) u78 78),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2076,Z6046,Z2076,Z2076⟩,⟨(R u88 Z2870 88),(R Z7144 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4182 u14 14) u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1420,Z5261,Z1420,Z1420⟩,⟨(R u109 Z2316 109),Z6368,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3016,Z7395,Z3016,Z3016⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4782,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1568 29),Z5539,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),Z6680,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3232 u64 64),(R Z7786 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z5060 u14 14) u78 78),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u98 Z1856 98),Z5739,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2682 49),Z6897,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,(R (R Z5097 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u98 Z1961 98),(R Z5806 u127 127),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2769,Z7003,Z2769,Z2769⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨Z1322,(R (R Z5174 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u98 Z2182 98),Z6120,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u113 Z2927 113),Z7266,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4455,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z5306 u127 127),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2357 109),Z6440,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u44 Z3060 44),(R Z7587 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4825 u127 127),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5612,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2576 49),Z6737,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3318,(R Z7839 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,(R (R (R Z5114 u14 14) u78 78) u127 127),Z1148,Z1148⟩,⟨Z2030,Z5910,Z2030,Z2030⟩,⟨Z2787,Z7042,Z2787,Z2787⟩⟩,⟨⟨Z308,Z4009,Z308,Z308⟩,⟨Z1358,(R (R Z5190 u14 14) u78 78),Z1358,Z1358⟩,⟨(R Z2237 u108 108),Z6204,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2973,Z7329,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z539 76),Z4582,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1494 93),Z5454,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),Z6572,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3096,Z7697,Z3096,Z3096⟩⟩,⟨⟨(R u84 Z924 84),Z4849,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5652 u127 127),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2615 113),Z6809,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1194,(R (R Z5132 u14 14) u78 78),Z1194,Z1194⟩,⟨Z2046,Z6008,Z2046,Z2046⟩,⟨(R (R Z2838 u103 103) u127 127),Z7103,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z357,(R (R Z4154 u14 14) u78 78),Z357,Z357⟩,⟨Z1401,Z5231,Z1401,Z1401⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6274,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2994,Z7372,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4761 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1533 93),(R Z5505 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),(R Z6626 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3182 u64 64),Z7730,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z980,Z4885,Z980,Z980⟩,⟨(R u44 Z1826 44),Z5714,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u84 Z2664 84),(R Z6862 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3826,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z5150 u14 14) u78 78),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R Z2081 u103 103),Z6066,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u88 Z2875 88),Z7150,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u88 Z395 88),Z4198,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5271,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2320 109),Z6382,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3029,Z7514,Z3029,Z3029⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4801,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5546,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6684,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3237,Z7794,Z3237,Z3237⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5064 u14 14) u78 78),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1871,Z5750,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6909,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3538,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1051 29),(R (R Z5070 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5776,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2734,Z6951,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z182 76),Z3845,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1267 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2116 109),Z6082,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u88 Z2881 88),(R Z7169 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z429,Z4370,Z429,Z429⟩,⟨(R u76 Z1445 76),Z5281,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2325 109),(R Z6398 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3045,Z7540,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z755 80),Z4811,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5574,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2531 49),Z6704,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3305,Z7805,Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z35,Z3618,Z35,Z35⟩,⟨(R Z1119 u24 24),(R (R Z5102 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u98 Z1968 98),(R Z5816 u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2775,Z7013,Z2775,Z2775⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨Z1342,(R (R Z5179 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u44 Z2199 44),Z6140,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2942,Z7285,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z500 76),Z4494,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1483 29),(R Z5311 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2381 u78 78),Z6501,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u44 Z3068 44),Z7603,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4831,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1750 98),Z5618,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2588 49),Z6756,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3328,Z7844,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3725,Z88,Z88⟩,⟨Z1167,(R (R Z5120 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u39 Z2035 39),Z5956,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2801 39),Z7059,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z321,(R (R Z4130 u14 14) u78 78),Z321,Z321⟩,⟨Z1368,Z5215,Z1368,Z1368⟩,⟨(R u44 Z2243 44),Z6228,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2982,Z7347,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z545 76),Z4606,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1499 93),Z5469,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6592,Z2435,Z2435⟩,⟨(R Z3103 u108 108),Z7709,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z953,Z4859,Z953,Z953⟩,⟨Z1800,Z5669,Z1800,Z1800⟩,⟨Z2639,(R Z6838 u64 64),Z2639,Z2639⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R (R Z5137 u14 14) u78 78) u127 127),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2056,Z6024,Z2056,Z2056⟩,⟨Z2846,Z7126,Z2846,Z2846⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4167 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1409,Z5240,Z1409,Z1409⟩,⟨(R u45 Z2300 45),(R Z6289 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,Z7383,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4766 u14 14) u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1555 29),Z5526,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6664,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3200,Z7772,Z3200,Z3200⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4899,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1837,Z5722,Z1837,Z1837⟩,⟨(R u84 Z2670 84),Z6876,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1947 u34 34),(R Z5785 u127 127),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2750,(R Z6958 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z194,Z3855,Z194,Z194⟩,⟨(R u93 Z1292 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z6096,Z2136,Z2136⟩,⟨(R u88 Z2886 88),Z7207,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4407,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1449 76),Z5294,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2330 45),Z6416,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3049,Z7544,Z3049,Z3049⟩⟩,⟨⟨Z768,Z4815,Z768,Z768⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5595,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),Z6714,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3310,Z7812,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1132 88),(R (R Z5106 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u39 Z1984 39),(R Z5849 u127 127),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2780,(R Z7026 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z292,Z3886,Z292,Z292⟩,⟨Z1351,(R (R Z5183 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2230,(R Z6166 u64 64),Z2230,Z2230⟩,⟨Z2962,Z7318,Z2962,Z2962⟩⟩,⟨⟨Z524,Z4526,Z524,Z524⟩,⟨(R u93 Z1487 93),Z5424,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),Z6514,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3082,Z7608,Z3082,Z3082⟩⟩,⟨⟨Z883,(R Z4837 u127 127),Z883,Z883⟩,⟨(R u98 Z1754 98),Z5633,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2602 113),Z6770,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1177 88),(R (R Z5124 u14 14) u78 78),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u39 Z2039 39),Z5976,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2809,Z7086,Z2809,Z2809⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4138 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1378,Z5220,Z1378,Z1378⟩,⟨(R u44 Z2248 44),Z6244,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2986,Z7364,Z2986,Z2986⟩⟩,⟨⟨Z550,(R (R Z4753 u14 14) u78 78),Z550,Z550⟩,⟨(R u29 Z1504 29),Z5478,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2476 80),Z6606,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7720,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z959 u20 20),Z4865,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5695,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2652 u20 20),Z6854,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3413⟩⟩,⟨⟨⟨Z148,Z3797,Z148,Z148⟩,⟨(R u88 Z1237 88),(R (R Z5142 u14 14) u78 78),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2070,Z6034,Z2070,Z2070⟩,⟨(R (R Z2865 u24 24) u64 64),Z7140,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4175 u14 14) u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1413,(R Z5257 u127 127),Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6352,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3009,Z7390,Z3009,Z3009⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4774,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1565 29),Z5535,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z6674,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3208,Z7783,Z3208,Z3208⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4903 u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u98 Z1848 98),Z5735,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u84 Z2674 84),(R Z6883 u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,(R (R Z5093 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1953,(R Z5801 u127 127),Z1953,Z1953⟩,⟨Z2762,Z6989,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,(R (R (R Z5164 u14 14) u78 78) u127 127),Z1315,Z1315⟩,⟨(R u98 Z2171 98),Z6108,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u49 Z2901 49),(R Z7247 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4429,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u76 Z1455 76),Z5299,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2335 45),Z6430,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3054,Z7559,Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4822,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5605,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2557 113),Z6725,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3314 u127 127),Z7834,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1137 88),(R (R Z5111 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u39 Z1999 39),Z5866,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2784,Z7031,Z2784,Z2784⟩⟩,⟨⟨(R Z297 u78 78),Z3990,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1355,(R (R Z5187 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2234,Z6184,Z2234,Z2234⟩,⟨Z2969,Z7326,Z2969,Z2969⟩⟩,⟨⟨(R Z535 u12 12),Z4554,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1491 93),Z5447,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6528,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3089,Z7618,Z3089,Z3089⟩⟩,⟨⟨(R Z907 u20 20),Z4845,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5645,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2612 113),Z6801,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1183 88),(R (R Z5128 u14 14) u78 78),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2043,Z5998,Z2043,Z2043⟩,⟨(R Z2835 u127 127),Z7099,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4147 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1394,Z5228,Z1394,Z1394⟩,⟨(R u44 Z2259 44),Z6262,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2990,Z7368,Z2990,Z2990⟩⟩,⟨⟨Z557,(R (R Z4757 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1527 93),(R Z5493 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z6614,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3158,(R Z7726 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z970 84),Z4873,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u44 Z1823 44),Z5705,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u84 Z2661 84),Z6859,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3427⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3813,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1242 88),(R (R Z5146 u14 14) u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z2078 u103 103),Z6052,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2871,Z7146,Z2871,Z2871⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4183 u14 14) u78 78),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1426,Z5262,Z1426,Z1426⟩,⟨(R u109 Z2317 109),Z6370,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,(R Z7396 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4783 u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1569 29),(R Z5541 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z6681,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3233 u64 64),Z7789,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5061 u14 14) u78 78),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u98 Z1857 98),Z5741,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u49 Z2694 49),Z6898,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,(R (R Z5098 u14 14) u78 78),Z1112,Z1112⟩,⟨(R u98 Z1962 98),Z5811,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2770,(R Z7008 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,⟨Z1323,(R (R Z5175 u14 14) u78 78),Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z6127,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2928 113),Z7269,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4458,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1468 29),Z5307,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z6444,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3061,Z7597,Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4826,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5613,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z6740,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3319,Z7840,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3682,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1160,(R (R Z5115 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u39 Z2031 39),Z5935,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2791,Z7044,Z2791,Z2791⟩⟩,⟨⟨(R u39 Z309 39),Z4030,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1359,(R (R (R Z5191 u14 14) u78 78) u127 127),Z1359,Z1359⟩,⟨(R Z2238 u108 108),Z6212,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2975,Z7330,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z541 76),Z4583,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1495 93),Z5457,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6580,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3099 u108 108),Z7699,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z926,Z4850,Z926,Z926⟩,⟨Z1765,Z5653,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6813,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R (R Z5133 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2047,Z6010,Z2047,Z2047⟩,⟨(R (R Z2839 u103 103) u127 127),Z7105,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z360,(R (R Z4155 u14 14) u78 78),Z360,Z360⟩,⟨Z1404,Z5232,Z1404,Z1404⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6276,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2995,Z7373,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4762 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1535 93),Z5506,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),(R Z6628 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3195,(R Z7731 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z988,Z4886,Z988,Z988⟩,⟨(R u44 Z1827 44),(R Z5716 u127 127),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2665,Z6869,Z2665,Z2665⟩,Z3463⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3827,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R Z5151 u14 14) u78 78),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z2082,Z6068,Z2082,Z2082⟩,⟨(R u88 Z2876 88),(R Z7151 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u80 Z397 80),Z4202,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5275,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2321 109),Z6384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3033,(R Z7521 u64 64),Z3033,Z3033⟩⟩,⟨⟨Z724,Z4804,Z724,Z724⟩,⟨(R u93 Z1591 93),Z5547,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R Z6688 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3301,(R Z7795 u64 64),Z3301,Z3301⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5066 u14 14) u78 78),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5751 u127 127),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2719 113),Z6911,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3540,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u29 Z1057 29),(R (R Z5071 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨Z2743,Z6953,Z2743,Z2743⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3847,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u93 Z1281 93),(R (R (R Z5156 u14 14) u78 78) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6084,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2882 88),Z7170,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4374,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1446,Z5282,Z1446,Z1446⟩,⟨(R u109 Z2326 109),(R Z6400 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3046 u127 127),Z7541,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4812 u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5581,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6706 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3306,(R Z7807 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1122 88),(R (R Z5103 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u98 Z1969 98),(R Z5842 u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2777,Z7014,Z2777,Z2777⟩⟩,⟨⟨(R Z272 u14 14),Z3883,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1343,(R (R Z5180 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2205,Z6148,Z2205,Z2205⟩,⟨Z2946,(R Z7291 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z501 76),Z4499,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1484 93),(R Z5312 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z6503,Z2382,Z2382⟩,⟨(R u44 Z3072 44),(R Z7604 u64 64),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4834,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z1751 98),Z5621,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2589 49),Z6759,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3335,Z7846,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1169 u24 24),(R (R Z5121 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z2036 39),Z5958,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2802,Z7060,Z2802,Z2802⟩⟩,⟨⟨Z340,(R (R Z4131 u14 14) u78 78),Z340,Z340⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨(R u44 Z2244 44),(R Z6232 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2983,Z7351,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z546 76),(R Z4706 u127 127),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1500,Z5471,Z1500,Z1500⟩,⟨(R (R Z2459 u16 16) u64 64),Z6596,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3104 u108 108),Z7710,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z954,Z4861,Z954,Z954⟩,⟨Z1811,Z5670,Z1811,Z1811⟩,⟨Z2649,Z6848,Z2649,Z2649⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),(R (R Z5138 u14 14) u78 78),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z2067,(R Z6026 u64 64),Z2067,Z2067⟩,⟨Z2852,(R Z7127 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4170 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1410,Z5244,Z1410,Z1410⟩,⟨(R u45 Z2301 45),(R Z6290 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3003,Z7386,Z3003,Z3003⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R Z4767 u14 14) u78 78) u127 127),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1556 29),Z5529,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z6668,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3205,Z7773,Z3205,Z3205⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z4900 u127 127),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u44 Z1838 44),Z5723,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2671,(R Z6877 u64 64),Z2671,Z2671⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,(R Z5787 u127 127),Z1948,Z1948⟩,⟨Z2754,(R Z6970 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z195 1),Z3857,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2140 44),(R Z6098 u64 64),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2887,Z7219,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z447 65),(R Z4418 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1451 76),Z5295,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2331 45),Z6418,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3050 u127 127),(R Z7545 u64 64),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z776,Z4816,Z776,Z776⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5598,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6720,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨(R Z3311 u127 127),(R Z7814 u64 64),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1133 88),(R (R Z5108 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u39 Z1987 39),(R Z5851 u127 127),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2781,Z7028,Z2781,Z2781⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z3978 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1352,(R (R Z5184 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2231,(R Z6168 u64 64),Z2231,Z2231⟩,⟨Z2964,(R Z7319 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z531,Z4534,Z531,Z531⟩,⟨(R u93 Z1488 93),Z5432,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z6516,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3083,Z7609,Z3083,Z3083⟩⟩,⟨⟨(R Z904 u20 20),Z4839,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u98 Z1755 98),Z5635,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2603 113),Z6774,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1180 88),(R (R Z5125 u14 14) u78 78),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u39 Z2040 39),Z5980,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2817,Z7087,Z2817,Z2817⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4142 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1380,(R Z5221 u127 127),Z1380,Z1380⟩,⟨(R u44 Z2250 44),Z6252,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2987,Z7365,Z2987,Z2987⟩⟩,⟨⟨Z551,(R (R Z4754 u14 14) u78 78),Z551,Z551⟩,⟨(R u29 Z1505 29),Z5479,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2477 80),Z6608,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7721,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4867 u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1815 u97 97),(R Z5697 u127 127),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2653 u20 20),(R Z6855 u64 64),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3417⟩⟩,⟨⟨⟨Z154,Z3799,Z154,Z154⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5143 u14 14) u78 78),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2073,Z6036,Z2073,Z2073⟩,⟨(R (R Z2866 u24 24) u64 64),Z7141,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4178 u14 14) u78 78),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1414,Z5258,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6360,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3011,(R Z7391 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z618,Z4777,Z618,Z618⟩,⟨(R u29 Z1566 29),Z5536,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z6676,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3209,Z7784,Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z5058 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1850,Z5736,Z1850,Z1850⟩,⟨Z2675,Z6890,Z2675,Z2675⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R (R Z5095 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u98 Z1956 98),Z5802,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2763,(R Z6991 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,(R (R Z5172 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u98 Z2179 98),Z6116,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u49 Z2908 49),Z7257,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4430,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u84 Z1457 84),Z5301,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2337 45),Z6432,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u44 Z3055 44),Z7579,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 Z813 80),Z4823,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u88 Z1650 88),Z5606,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6730 u64 64),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨(R Z3315 u127 127),Z7835,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3677,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1138,(R (R Z5112 u14 14) u78 78),Z1138,Z1138⟩,⟨(R u39 Z2001 39),(R Z5870 u127 127),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2785,(R Z7033 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z299 u78 78),Z3998,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1356,(R (R Z5188 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2235,Z6192,Z2235,Z2235⟩,⟨Z2970,Z7327,Z2970,Z2970⟩⟩,⟨⟨(R Z536 u12 12),Z4570,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),Z5450,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6530 u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3091,(R Z7622 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u84 Z920 84),Z4846,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5649 u127 127),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2613 113),Z6803,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1184 88),(R (R Z5129 u14 14) u78 78),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2044,Z6000,Z2044,Z2044⟩,⟨(R Z2836 u103 103),Z7101,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z353,(R (R Z4150 u14 14) u78 78),Z353,Z353⟩,⟨Z1395,Z5229,Z1395,Z1395⟩,⟨(R u44 Z2263 44),Z6264,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2991,(R Z7369 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z558,(R (R Z4758 u14 14) u78 78),Z558,Z558⟩,⟨(R u93 Z1530 93),(R Z5498 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),Z6616,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3180 u64 64),Z7727,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z971 84),Z4874,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1824,(R Z5706 u127 127),Z1824,Z1824⟩,⟨Z2662,Z6860,Z2662,Z2662⟩,Z3430⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3818,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 Z1243 88),(R (R (R Z5147 u14 14) u78 78) u127 127),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R Z2079 u103 103),Z6058,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2872,Z7148,Z2872,Z2872⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),(R (R (R Z4186 u14 14) u78 78) u127 127),(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5265,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2318 109),Z6372,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3023,(R Z7397 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4799,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),Z5542,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6682,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨(R Z3234 u64 64),(R Z7790 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z5062 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u98 Z1860 98),(R Z5742 u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2708 113),(R Z6900 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,(R (R Z5099 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u98 Z1963 98),Z5812,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2771,Z7010,Z2771,Z2771⟩⟩,⟨⟨Z263,Z3878,Z263,Z263⟩,⟨Z1327,(R (R Z5176 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R Z7271 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4459,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1470 29),Z5308,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),(R Z6446 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u44 Z3062 44),Z7599,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4827,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5614,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6743,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3320,(R Z7841 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,(R (R Z5116 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u39 Z2032 39),Z5938,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2795 39),Z7045,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4046 u127 127),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1360,(R (R (R Z5192 u14 14) u78 78) u127 127),Z1360,Z1360⟩,⟨(R Z2239 u108 108),Z6214,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2976,(R Z7331 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z542 76),(R Z4587 u127 127),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1496 93),Z5458,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6582,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3100,Z7703,Z3100,Z3100⟩⟩,⟨⟨Z927,Z4855,Z927,Z927⟩,⟨(R u39 Z1770 39),Z5659,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2617 113),(R Z6817 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5134 u14 14) u78 78),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2048,Z6012,Z2048,Z2048⟩,⟨Z2840,Z7119,Z2840,Z2840⟩⟩,⟨⟨Z366,(R (R Z4162 u14 14) u78 78),Z366,Z366⟩,⟨Z1406,Z5233,Z1406,Z1406⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6280,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2996,Z7374,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4763 u14 14) u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1552 u78 78),(R Z5507 u127 127),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2502 49),Z6654,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3197,(R Z7732 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4887,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1828,Z5718,Z1828,Z1828⟩,⟨(R u84 Z2667 84),(R Z6873 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3464⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3829,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u88 Z1251 88),(R (R Z5152 u14 14) u78 78),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u45 Z2084 45),Z6070,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2877,(R Z7162 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z4314,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨(R u84 Z1441 84),(R Z5276 u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2322 109),Z6388,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3034,Z7531,Z3034,Z3034⟩⟩,⟨⟨(R Z747 u16 16),Z4806,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5550 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z6692,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3302,(R Z7796 u64 64),Z3302,Z3302⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5067 u14 14) u78 78),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u109 Z1905 109),Z5754,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z6915,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31824 ok31824)
